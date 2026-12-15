#!/usr/bin/env python3
"""
break_ps1_signature.py - rewrite PowerShell (.ps1) scripts so their on-disk
signature changes while preserving runtime behaviour.

What it does (each step can be toggled with a flag):

  1. Function names      : every user-defined function/filter is renamed to a
                           random identifier. All call sites in the file are
                           updated, including `& 'Name'`, `function:Name`
                           provider paths, and Get-Command/Get-Help/Remove-Item
                           string arguments that reference the function.
  2. Parameter names     : function (and script) `param(...)` blocks are
                           renamed together with every `-Param` switch at call
                           sites of that function and every variable
                           reference. `$PSBoundParameters['Param']` keys are
                           updated as well.
  3. Variable names      : local/script/global variables are renamed globally
                           (all occurrences in the file, including ${braced}
                           forms, splatting `@Name`, and interpolation inside
                           "...$Name..." strings). Variables that are referenced
                           in an unreachable way (env/using drives, $() inside a
                           double-quoted string) are left untouched.
  4. Output / strings    : string literals are re-encoded as expressions that
                           evaluate to the identical string at runtime
                           (base64 / hex char codes), so stdout text is
                           byte-for-byte unchanged but the signature changes.
  5. Comments            : comments are replaced with random junk.
  6. Whitespace          : runs of spaces/tabs are re-randomized (newlines and
                           token separation are preserved).

Correctness strategy
--------------------
The tool is a conservative, token-based rewriter. It only rewrites token
extents that it can provably identify, and it skips anything ambiguous
(scope-qualified env/using variables, strings inside $() interpolation,
string keys of non-parameter hashtables, member/property access, ...). The
result is re-tokenized and structurally validated before being written; use
--validate to additionally run a full PowerShell parser check when `pwsh` or
`powershell` is available.

Requires: Python 3.8+  (no third-party modules)
"""

import argparse
import base64
import hashlib
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
from collections import namedtuple

Token = namedtuple("Token", "kind text start end")

_rng = secrets.SystemRandom()


def _pick(seq):
    return _rng.choice(seq)

K_WS = "WS"
K_NL = "NL"
K_COM = "COMMENT"
K_STR = "STRING"      # single-quoted string literal
K_DSTR = "DSTRING"    # double-quoted string literal
K_HS = "HERE_S"       # @' ... '@
K_HD = "HERE_D"       # @" ... "@
K_VAR = "VAR"         # $name / ${name} / $drive:name
K_WORD = "WORD"       # bareword / command / identifier (may contain - and .)
K_NUM = "NUM"
K_OP = "OP"

AUTOMATIC_VARS = {
    "args", "input", "true", "false", "null", "this", "_", "host", "home",
    "pid", "pwd", "pshome", "psversiontable", "myinvocation", "error",
    "lastexitcode", "matches", "switch", "ofs", "nestedpromptlevel",
    "stacktrace", "executioncontext", "shellid", "psboundparameters",
    "pscommandpath", "psscriptroot", "psdefaultparametervalues",
    "formatenumerationlimit", "maximumerrorcount", "maximumhistorycount",
    "profile", "pssessionoption", "psedition", "iscoreclr", "iswindows",
    "ismacos", "islinux", "psitem", "?", "$", "^",
    "debugpreference", "erroractionpreference", "errorview", "executionpolicy",
    "informationpreference", "progresspreference", "prompt", "psmodulepath",
    "psprovider", "pssessionapplicationname", "pssessionconfigurationname",
    "pswindowspowershellversion", "warningpreference", "whatifpreference",
    "confirmpreference", "outputencoding", "maximumvariablecount",
    "maximumaliascount", "maximumfunctioncount", "maximumdepth",
    "verbosepreference", "consolefilename", "pwsh", "psmodulepath",
    "pssenderinfo", "psculture", "psuiculture",
}

KEYWORDS = {
    "if", "else", "elseif", "for", "foreach", "while", "do", "until", "switch",
    "try", "catch", "finally", "throw", "trap", "break", "continue", "return",
    "exit", "function", "filter", "param", "begin", "process", "end",
    "dynamicparam", "data", "class", "enum", "using", "namespace", "from", "in",
    "var", "static", "new", "define", "do", "until",
}

OPERATORS = {
    "eq", "ne", "gt", "ge", "lt", "le", "like", "notlike", "match",
    "notmatch", "replace", "contains", "notcontains", "in", "notin", "is",
    "isnot", "as", "and", "or", "xor", "not", "band", "bor", "bxor", "shl",
    "shr", "join", "split", "f", "ceq", "cne", "cgt", "cge", "clt", "cle",
    "clike", "cnotlike", "cmatch", "cnotmatch", "creplace", "ccontains",
    "cnotcontains", "cin", "cnotin", "cis", "cisnot",
}

ALLOWED_DRIVES = {
    "global", "script", "local", "private", "variable", "function",
}

FUNCTION_ARG_CMDS = {"get-command", "get-help", "remove-item", "get-module",
                     "remove-module"}

BOUNDARY_OPS = {";", "{", "(", "|", "&", "&&", "||", ")"}
BOUNDARY_OPS_WORD = BOUNDARY_OPS | {"=", ","}


class LexError(Exception):
    pass


# ---------------------------------------------------------------------------
# Lexer
# ---------------------------------------------------------------------------

def _scan_sq(src, i):
    """Return index just after a single-quoted string starting at i, or None."""
    j = i + 1
    n = len(src)
    while j < n:
        if src[j] == "'":
            if j + 1 < n and src[j + 1] == "'":
                j += 2
                continue
            return j + 1
        j += 1
    return None


def _skip_balanced(src, i, op, cl):
    """From an opening bracket at index i, return index just after the
    matching close, skipping nested strings, comments and brackets."""
    depth = 1
    j = i + 1
    n = len(src)
    while j < n:
        c = src[j]
        if c == op:
            depth += 1
        elif c == cl:
            depth -= 1
            if depth == 0:
                return j + 1
        elif c == "`":
            j += 2
            continue
        elif c == "'":
            end = _scan_sq(src, j)
            if end is None:
                return None
            j = end
            continue
        elif c == '"':
            end = _scan_dq(src, j)
            if end is None:
                return None
            j = end
            continue
        elif src.startswith("<#", j):
            k = src.find("#>", j + 2)
            if k == -1:
                return None
            j = k + 2
            continue
        elif c == "#":
            while j < n and src[j] != "\n":
                j += 1
            continue
        j += 1
    return None


def _scan_dq(src, i):
    """Return index just after the double-quoted string starting at i."""
    j = i + 1
    n = len(src)
    while j < n:
        c = src[j]
        if c == "`":
            j += 2
            continue
        if c == "$":
            if j + 1 < n and src[j + 1] == "(":
                end = _skip_balanced(src, j + 1, "(", ")")
                if end is None:
                    return None
                j = end
                continue
            if j + 1 < n and src[j + 1] == "{":
                end = _skip_balanced(src, j + 1, "{", "}")
                if end is None:
                    return None
                j = end
                continue
            if j + 1 < n and (src[j + 1].isalpha() or src[j + 1] == "_"):
                j += 2
                while j < n and (src[j].isalnum() or src[j] == "_"):
                    j += 1
                if j < n and src[j] == ":" and j + 1 < n and (
                        src[j + 1].isalpha() or src[j + 1] == "_"):
                    j += 2
                    while j < n and (src[j].isalnum() or src[j] == "_"):
                        j += 1
                continue
            j += 1
            continue
        if c == '"':
            if j + 1 < n and src[j + 1] == '"':
                j += 2
                continue
            return j + 1
        j += 1
    return None


def _find_here_end(src, content_start, quote):
    """Find the end of a here-string whose content starts at content_start.
    quote is "'" or '"'."""
    n = len(src)
    term = quote + "@"
    j = content_start
    while j < n:
        nl = src.find("\n", j)
        if nl == -1:
            return None
        line = src[j:nl]
        lstripped = line.lstrip(" \t")
        if lstripped.startswith(term):
            lead = len(line) - len(lstripped)
            return j + lead + 2
        j = nl + 1
    return None


def tokenize(src):
    tokens = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if c in " \t\r\f\v":
            j = i
            while j < n and src[j] in " \t\r\f\v":
                j += 1
            tokens.append(Token(K_WS, src[i:j], i, j))
            i = j
            continue
        if c == "\n":
            tokens.append(Token(K_NL, "\n", i, i + 1))
            i += 1
            continue
        if src.startswith("<#", i):
            j = src.find("#>", i + 2)
            if j == -1:
                raise LexError("unterminated block comment at %d" % i)
            j += 2
            tokens.append(Token(K_COM, src[i:j], i, j))
            i = j
            continue
        if c == "#":
            j = i + 1
            while j < n and src[j] != "\n":
                j += 1
            tokens.append(Token(K_COM, src[i:j], i, j))
            i = j
            continue
        if src.startswith("@'", i) or src.startswith('@"', i):
            k = i + 2
            if k < n and src[k] in "\r\n":
                content_start = k
                if src[k] == "\r" and k + 1 < n and src[k + 1] == "\n":
                    content_start = k + 2
                else:
                    content_start = k + 1
                quote = src[i + 1]
                end = _find_here_end(src, content_start, quote)
                if end is None:
                    raise LexError("unterminated here-string at %d" % i)
                kind = K_HS if quote == "'" else K_HD
                tokens.append(Token(kind, src[i:end], i, end))
                i = end
                continue
        if c == "'":
            end = _scan_sq(src, i)
            if end is None:
                raise LexError("unterminated single-quoted string at %d" % i)
            tokens.append(Token(K_STR, src[i:end], i, end))
            i = end
            continue
        if c == '"':
            end = _scan_dq(src, i)
            if end is None:
                raise LexError("unterminated double-quoted string at %d" % i)
            tokens.append(Token(K_DSTR, src[i:end], i, end))
            i = end
            continue
        if c == "$":
            m = re.match(r"\$([A-Za-z_][A-Za-z0-9_]*)", src[i:])
            if m:
                j = i + m.end()
                if j < n and src[j] == ":" and j + 1 < n:
                    m2 = re.match(r"[A-Za-z_][A-Za-z0-9_]*", src[j + 1:])
                    if m2:
                        j = j + 1 + m2.end()
                tokens.append(Token(K_VAR, src[i:j], i, j))
                i = j
                continue
            if src.startswith("${", i):
                j = i + 2
                depth = 1
                while j < n and depth:
                    if src[j] == "{":
                        depth += 1
                    elif src[j] == "}":
                        depth -= 1
                    j += 1
                if depth:
                    raise LexError("unterminated ${ at %d" % i)
                tokens.append(Token(K_VAR, src[i:j], i, j))
                i = j
                continue
            if src.startswith("$(", i) or src.startswith("$@(", i):
                tokens.append(Token(K_OP, "$", i, i + 1))
                i += 1
                continue
            if i + 1 < n and (src[i + 1] in "?$^" or src[i + 1].isdigit()):
                tokens.append(Token(K_VAR, src[i:i + 2], i, i + 2))
                i += 2
                continue
            tokens.append(Token(K_OP, "$", i, i + 1))
            i += 1
            continue
        if c.isdigit():
            m = re.match(r"0[xX][0-9a-fA-F]+", src[i:])
            if not m:
                m = re.match(
                    r"[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?", src[i:])
            j = i + m.end()
            tokens.append(Token(K_NUM, src[i:j], i, j))
            i = j
            continue
        if c == "." and i + 1 < n and src[i + 1].isdigit():
            m = re.match(r"\.[0-9]+(?:[eE][+-]?[0-9]+)?", src[i:])
            j = i + m.end()
            tokens.append(Token(K_NUM, src[i:j], i, j))
            i = j
            continue
        if c.isalpha() or c == "_":
            j = i + 1
            while j < n:
                ch = src[j]
                prev = src[j - 1]
                if ch.isalnum() or ch == "_":
                    j += 1
                elif ch == "-" and j + 1 < n and src[j + 1].isalnum() and (
                        prev.isalnum() or prev == "_"):
                    j += 1
                elif ch == "." and j + 1 < n and src[j + 1].isalnum() and (
                        prev.isalnum() or prev == "_"):
                    j += 1
                else:
                    break
            tokens.append(Token(K_WORD, src[i:j], i, j))
            i = j
            continue
        three = src[i:i + 3]
        if three == "??=":
            tokens.append(Token(K_OP, three, i, i + 3))
            i += 3
            continue
        two = src[i:i + 2]
        if two in ("::", "..", "&&", "||", "??", "?.", "->", "+=", "-=",
                   "*=", "/=", "%=", "++", "--"):
            tokens.append(Token(K_OP, two, i, i + 2))
            i += 2
            continue
        tokens.append(Token(K_OP, c, i, i + 1))
        i += 1
    return tokens


def emit(tokens):
    return "".join(t.text for t in tokens)


# ---------------------------------------------------------------------------
# String value decoding
# ---------------------------------------------------------------------------

_BACKTICK = {
    "n": "\n", "t": "\t", "r": "\r", "a": "\a", "b": "\b", "f": "\f",
    "v": "\v", "0": "\0", "'": "'", '"': '"', "$": "$", "`": "`",
}


def decode_dq_inner(inner):
    """Decode backtick escapes in the inner text of a double-quoted string."""
    out = []
    i, n = 0, len(inner)
    while i < n:
        c = inner[i]
        if c == "`":
            if i + 1 >= n:
                out.append("`")
                i += 1
                continue
            nxt = inner[i + 1]
            if nxt in _BACKTICK:
                out.append(_BACKTICK[nxt])
                i += 2
            elif nxt == "u" and i + 2 < n and inner[i + 2] == "{":
                k = inner.find("}", i + 3)
                if k != -1:
                    try:
                        out.append(chr(int(inner[i + 3:k], 16)))
                        i = k + 1
                    except ValueError:
                        out.append(inner[i:i + 2])
                        i += 2
                else:
                    out.append("`u")
                    i += 2
            else:
                out.append(nxt)
                i += 2
        elif c == '"' and i + 1 < n and inner[i + 1] == '"':
            out.append('"')
            i += 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


def string_value(tok):
    """Return the runtime value of a string token, or None if it can't be
    represented simply (interpolated double-quoted / here-doc)."""
    text = tok.text
    if tok.kind == K_STR:
        inner = text[1:-1]
        return inner.replace("''", "'")
    if tok.kind == K_DSTR:
        inner = text[1:-1]
        if "$" in inner or "`" in inner:
            if _has_interp(inner):
                return None
        return decode_dq_inner(inner)
    return None


def _has_interp(inner):
    """True if the double-quoted inner text contains $ variable/subexpression
    interpolation (i.e. something we must not re-encode)."""
    i, n = 0, len(inner)
    while i < n:
        c = inner[i]
        if c == "`":
            i += 2
            continue
        if c == "$":
            if i + 1 < n and (inner[i + 1].isalpha() or inner[i + 1] == "_"
                              or inner[i + 1] == "{" or inner[i + 1] == "("
                              or inner[i + 1] in "?$^"):
                return True
        i += 1
    return False


# ---------------------------------------------------------------------------
# String re-encoding
# ---------------------------------------------------------------------------

def enc_base64(value):
    b = base64.b64encode(value.encode("utf-8", "surrogatepass")).decode()
    return ("[System.Text.Encoding]::UTF8.GetString("
            "[System.Convert]::FromBase64String('%s'))" % b)


def enc_hex(value):
    codes = ",".join(hex(ord(ch)) for ch in value)
    return "(-join [char[]](%s))" % codes


def pick_encoder(value, mode):
    if mode == "hex":
        return enc_hex(value)
    if mode == "base64":
        return enc_base64(value)
    if len(value) > 40:
        return enc_base64(value)
    return _pick([enc_hex, enc_base64])(value)


# ---------------------------------------------------------------------------
# Renaming of interpolation inside double-quoted strings / here-docs
# ---------------------------------------------------------------------------

def _skip_balanced_text(text, i, op, cl):
    return _skip_balanced(text, i, op, cl)


def rewrite_dq_inner(inner, varmap):
    """Rewrite $var / ${var} / $drive:var references in the inner text of a
    double-quoted string using varmap (lowercase name -> new name). $()/$@()
    subexpressions are copied untouched."""
    out = []
    i, n = 0, len(inner)
    while i < n:
        c = inner[i]
        if c == "`":
            if i + 1 < n:
                out.append(inner[i:i + 2])
                i += 2
            else:
                out.append(c)
                i += 1
            continue
        if c == "$":
            if i + 1 < n and inner[i + 1] == "(":
                end = _skip_balanced_text(inner, i + 1, "(", ")")
                if end is None:
                    out.append(inner[i:])
                    i = n
                else:
                    out.append(inner[i:end])
                    i = end
                continue
            m = re.match(r"\$\{([^}]*)\}", inner[i:])
            if m:
                name = m.group(1)
                if name.lower() in varmap:
                    out.append("${%s}" % varmap[name.lower()])
                else:
                    out.append(m.group(0))
                i += m.end()
                continue
            m = re.match(r"\$([A-Za-z_][A-Za-z0-9_]*)(?::([A-Za-z_][A-Za-z0-9_]*))?",
                         inner[i:])
            if m:
                drive, name = m.group(1), m.group(2)
                if name:
                    key = name.lower()
                    if drive.lower() in ALLOWED_DRIVES and key in varmap:
                        out.append("$%s:%s" % (drive, varmap[key]))
                    else:
                        out.append(m.group(0))
                elif drive.lower() in varmap:
                    out.append("$%s" % varmap[drive.lower()])
                else:
                    out.append(m.group(0))
                i += m.end()
                continue
            out.append("$")
            i += 1
            continue
        out.append(c)
        i += 1
    return "".join(out)


def subexpr_names(inner):
    """Collect variable names and command names referenced inside $()/$@()
    subexpressions in the inner text of a double-quoted string. Used to refuse
    renaming anything that we can't safely reach."""
    found = {"vars": set(), "words": set(), "strings": set()}
    i, n = 0, len(inner)
    while i < n:
        c = inner[i]
        if c == "`":
            i += 2
            continue
        if c == "$" and i + 1 < n and inner[i + 1] == "(":
            end = _skip_balanced_text(inner, i + 1, "(", ")")
            if end is None:
                break
            sub = inner[i + 2:end - 1]
            try:
                sub_toks = tokenize(sub)
            except LexError:
                sub_toks = []
            for t in sub_toks:
                if t.kind == K_VAR:
                    name = var_name(t)
                    if name:
                        found["vars"].add(name.lower())
                elif t.kind == K_WORD and t.text.lower() not in KEYWORDS:
                    found["words"].add(t.text.lower())
                elif t.kind in (K_STR, K_DSTR):
                    v = string_value(t)
                    if v:
                        found["strings"].add(v.lower())
            i = end
            continue
        i += 1
    return found


def var_name(tok):
    """Return the bare variable name of a VAR token (no drive, no $), or None."""
    if tok.kind != K_VAR:
        return None
    text = tok.text
    if text.startswith("${"):
        inner = text[2:-1]
        return inner if re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", inner) else None
    name = text[1:]
    if ":" in name:
        name = name.split(":", 1)[1]
    if name in ("?", "$", "^"):
        return name
    return name


def var_drive(tok):
    """Return the drive of a VAR token or None for bare variables."""
    if tok.kind != K_VAR or tok.text.startswith("${"):
        return None
    name = tok.text[1:]
    if ":" in name:
        return name.split(":", 1)[0].lower()
    return None


def var_is_braced(tok):
    return tok.kind == K_VAR and tok.text.startswith("${")


# ---------------------------------------------------------------------------
# Helpers over token list
# ---------------------------------------------------------------------------

def prev_nonspace(toks, idx):
    j = idx - 1
    while j >= 0 and toks[j].kind in (K_WS, K_COM):
        j -= 1
    return j if j >= 0 else None


def next_nonspace(toks, idx):
    j = idx + 1
    while j < len(toks) and toks[j].kind in (K_WS, K_COM):
        j += 1
    return j if j < len(toks) else None


def find_matching(toks, open_idx):
    """Given the index of an opening bracket token, return the index of its
    matching close token."""
    opener = toks[open_idx].text
    closer = {"(": ")", "[": "]", "{": "}"}[opener]
    depth = 0
    for j in range(open_idx, len(toks)):
        t = toks[j]
        if t.kind == K_OP:
            if t.text == opener:
                depth += 1
            elif t.text == closer:
                depth -= 1
                if depth == 0:
                    return j
    return None


def struct_ok(src):
    """Re-tokenize and check bracket balance."""
    toks = tokenize(src)
    stack = []
    pairs = {")": "(", "]": "[", "}": "{"}
    for t in toks:
        if t.kind == K_OP:
            if t.text in "([{":
                stack.append(t.text)
            elif t.text in ")]}":
                if not stack or stack[-1] != pairs[t.text]:
                    return False
                stack.pop()
    return not stack


# ---------------------------------------------------------------------------
# Name generation
# ---------------------------------------------------------------------------

def gen_name(used):
    alphabet = "abcdefghjkmnpqrstuvwxyz23456789"
    while True:
        name = "x" + "".join(_pick(alphabet) for _ in range(8))
        if name not in used:
            return name


# ---------------------------------------------------------------------------
# Main transform
# ---------------------------------------------------------------------------

def transform(src, opts):
    """Apply all enabled transforms. Returns (new_src, report)."""
    report = {
        "functions": 0, "params": 0, "vars": 0, "strings": 0,
        "comments": 0, "whitespace": 0, "splats": 0, "skipped": [],
    }
    toks = tokenize(src)
    n = len(toks)
    if not toks:
        return src, report

    # --- context: depths, hashtable tracking, raw (--%) regions -------------
    paren_depth = [0] * n
    bracket_depth = [0] * n
    ht_depth = [0] * n
    block_depth = [0] * n
    stack_pb = []
    stack_ht = []
    bd = 0
    htd = 0
    for idx, t in enumerate(toks):
        paren_depth[idx] = len(stack_pb)
        bracket_depth[idx] = bd
        ht_depth[idx] = htd
        block_depth[idx] = sum(1 for x in stack_ht if not x)
        if t.kind == K_OP:
            if t.text in "([":
                stack_pb.append(t.text)
                if t.text == "[":
                    bd += 1
            elif t.text in ")]":
                if stack_pb:
                    opened = stack_pb.pop()
                    if opened == "[":
                        bd -= 1
            elif t.text == "{":
                pv = prev_nonspace(toks, idx)
                is_ht = (pv is not None and toks[pv].kind == K_OP
                         and toks[pv].text == "@")
                stack_ht.append(is_ht)
                if is_ht:
                    htd += 1
            elif t.text == "}":
                if stack_ht:
                    if stack_ht.pop():
                        htd -= 1

    raw_regions = []
    for idx, t in enumerate(toks):
        if (t.kind == K_OP and t.text == "--" and
                next_nonspace(toks, idx) is not None and
                toks[next_nonspace(toks, idx)].kind == K_OP and
                toks[next_nonspace(toks, idx)].text == "%"):
            end = idx
            while end < n and toks[end].kind != K_NL:
                end += 1
            raw_regions.append((t.start, toks[end].start if end < n else len(src)))

    def in_raw(pos):
        return any(a <= pos < b for a, b in raw_regions)

    def is_command_position(idx):
        prev = prev_nonspace(toks, idx)
        if prev is None:
            return paren_depth[idx] == 0 and ht_depth[idx] == 0
        if toks[prev].kind == K_NL:
            return paren_depth[idx] == 0 and ht_depth[idx] == 0
        if toks[prev].kind == K_OP and toks[prev].text in BOUNDARY_OPS:
            return paren_depth[idx] == 0 and ht_depth[idx] == 0
        return False

    def is_word_command_position(idx):
        prev = prev_nonspace(toks, idx)
        if prev is None:
            return True
        if toks[prev].kind == K_NL:
            return paren_depth[idx] == 0 and ht_depth[idx] == 0
        if toks[prev].kind == K_OP and toks[prev].text in BOUNDARY_OPS_WORD:
            return paren_depth[idx] == 0 and ht_depth[idx] == 0
        return False

    def is_ht_key(idx):
        nxt = next_nonspace(toks, idx)
        if nxt is None or not (toks[nxt].kind == K_OP and toks[nxt].text == "="):
            return False
        prev = prev_nonspace(toks, idx)
        if prev is None:
            return False
        if toks[prev].kind == K_NL:
            return ht_depth[idx] > 0
        if toks[prev].kind == K_OP and toks[prev].text in ("{", ",", ";"):
            return True
        return False

    # ------------------------------------------------------------------
    # 1. function definitions
    # ------------------------------------------------------------------
    functions = []  # dicts: lower, old, def_idx, open_idx, close_idx, params
    for idx, t in enumerate(toks):
        if t.kind == K_WORD and t.text.lower() in ("function", "filter"):
            nxt = next_nonspace(toks, idx)
            if nxt is None or toks[nxt].kind != K_WORD:
                continue
            name_idx = nxt
            after = next_nonspace(toks, name_idx)
            if after is None or toks[after].kind != K_OP:
                continue
            sig_open = sig_close = None
            if toks[after].text == "(":
                sig_open = after
                sig_close = find_matching(toks, after)
                if sig_close is None:
                    continue
                body_open = next_nonspace(toks, sig_close)
            else:
                body_open = after
            if body_open is None or toks[body_open].kind != K_OP or \
                    toks[body_open].text != "{":
                continue
            body_close = find_matching(toks, body_open)
            if body_close is None:
                continue
            name = toks[name_idx].text
            if not re.match(r"^[A-Za-z_][A-Za-z0-9_\-.]*$", name):
                continue
            functions.append({
                "lower": name.lower(),
                "old": name,
                "name_idx": name_idx,
                "sig_open": sig_open,
                "sig_close": sig_close,
                "open_idx": body_open,
                "close_idx": body_close,
                "params": [],
            })

    # script-level param block
    script_params = []
    for idx, t in enumerate(toks):
        if (t.kind == K_WORD and t.text.lower() == "param" and
                paren_depth[idx] == 0 and block_depth[idx] == 0):
            nxt = next_nonspace(toks, idx)
            if nxt is not None and toks[nxt].kind == K_OP and toks[nxt].text == "(":
                close = find_matching(toks, nxt)
                if close is not None:
                    script_params = (nxt, close)
                    break

    def param_names(open_idx, close_idx):
        names = []
        for j in range(open_idx + 1, close_idx):
            t = toks[j]
            if t.kind == K_VAR and paren_depth[j] == 1:
                name = var_name(t)
                if name:
                    names.append(name.lower())
        return names

    if script_params:
        sp = param_names(script_params[0], script_params[1])
    script_param_names = set(sp) if script_params else set()

    for fn in functions:
        names = []
        if fn["sig_open"] is not None:
            names.extend(param_names(fn["sig_open"], fn["sig_close"]))
        names.extend(param_names(fn["open_idx"] + 1,
                                   find_matching(toks, fn["open_idx"]) or
                                   fn["close_idx"]))
        fn["params"] = names

    # all words in file for collision-avoidance
    used = set()
    for t in toks:
        if t.kind == K_WORD:
            used.add(t.text.lower())
    used |= KEYWORDS | AUTOMATIC_VARS

    # ------------------------------------------------------------------
    # 2. choose renames
    # ------------------------------------------------------------------
    fn_map = {}  # lower old -> new
    for fn in functions:
        if not opts.functions:
            break
        if fn["lower"] in fn_map:
            continue
        if fn["lower"] in KEYWORDS:
            continue
        new = gen_name(used)
        used.add(new)
        fn_map[fn["lower"]] = new
        report["functions"] += 1

    # hashtable keys: a param whose name is used as a hashtable key anywhere
    # may be passed via splatting (`@hash`), which we cannot track safely.
    ht_keys = set()
    for idx, t in enumerate(toks):
        if t.kind == K_WORD:
            v = t.text.lower()
        elif t.kind in (K_STR, K_DSTR):
            v = string_value(t)
            v = v.lower() if v else None
        else:
            continue
        if not v or v in KEYWORDS:
            continue
        if not re.match(r"^[a-z_][a-z0-9_]*$", v):
            continue
        nxt = next_nonspace(toks, idx)
        if nxt is not None and toks[nxt].kind == K_OP and \
                toks[nxt].text == "=":
            ht_keys.add(v)

    param_map = {}  # lower old -> new
    all_param_names = []
    for fn in functions:
        all_param_names.extend(fn["params"])
    if script_params:
        all_param_names.extend(sp)
    for p in all_param_names:
        if p in AUTOMATIC_VARS or p in KEYWORDS or p in OPERATORS:
            continue
        if p in param_map:
            continue
        if p in fn_map:
            continue
        if p in script_param_names and not opts.rename_script_params:
            report["skipped"].append(
                "param '%s' (script-level param; external interface)" % p)
            continue
        if p in ht_keys and not opts.allow_splat_rename:
            report["skipped"].append(
                "param '%s' (also a hashtable key; splatting not tracked)" % p)
            continue
        if not opts.params:
            break
        new = gen_name(used)
        used.add(new)
        param_map[p] = new
        report["params"] += 1

    # variable candidates: every VAR token with a clean name
    var_occ = {}  # lower name -> list of tok idx
    for idx, t in enumerate(toks):
        if t.kind != K_VAR:
            continue
        name = var_name(t)
        if not name:
            continue
        key = name.lower()
        if key in AUTOMATIC_VARS or key in KEYWORDS:
            continue
        var_occ.setdefault(key, []).append(idx)

    # subexpression-in-string scan (blockers)
    blocked = set()
    for t in toks:
        if t.kind in (K_DSTR, K_HD):
            inner = t.text[1:-1] if t.kind == K_DSTR else t.text[2:-2]
            found = subexpr_names(inner)
            blocked |= found["vars"]
            blocked |= found["words"]
            blocked |= found["strings"]

    var_map = {}  # lower old -> new
    all_params = set(all_param_names) | script_param_names
    for key, occs in var_occ.items():
        if not opts.vars:
            break
        if key in param_map or key in fn_map:
            continue
        if key in all_params:
            continue
        if key in script_param_names and not opts.rename_script_params:
            continue
        if key in blocked:
            report["skipped"].append("var '%s' (used in $() interpolation)" % key)
            continue
        bad = False
        for o in occs:
            if in_raw(toks[o].start):
                bad = True
                break
            drv = var_drive(toks[o])
            if drv is not None and drv not in ALLOWED_DRIVES:
                bad = True
                report["skipped"].append(
                    "var '%s' (qualified with %s:)" % (key, drv))
                break
        if bad:
            continue
        new = gen_name(used)
        used.add(new)
        var_map[key] = new
        report["vars"] += 1

    rename_map = {}
    rename_map.update(param_map)
    rename_map.update(var_map)

    # ------------------------------------------------------------------
    # 3. gather edits
    # ------------------------------------------------------------------
    edits = {}  # token idx -> (new_text, priority)

    def set_edit(idx, new_text, priority=5):
        if idx not in edits or priority >= edits[idx][1]:
            edits[idx] = (new_text, priority)

    # --- function definition names + call sites --------------------------
    fn_call_sites = {}  # fn lower -> list of token idx (words/strings)

    for fn in functions:
        new = fn_map.get(fn["lower"])
        sites = []
        for idx, t in enumerate(toks):
            if t.kind == K_WORD:
                if t.text.lower() == fn["lower"]:
                    if idx == fn["name_idx"]:
                        continue
                    if in_raw(t.start):
                        continue
                    if is_word_command_position(idx):
                        sites.append(idx)
                    elif _is_fn_ref_arg(toks, idx):
                        sites.append(idx)
                elif t.text.lower() == "function":
                    nxt = next_nonspace(toks, idx)
                    if nxt is not None and toks[nxt].kind == K_OP and \
                            toks[nxt].text == ":":
                        nn = next_nonspace(toks, nxt)
                        if nn is not None and toks[nn].kind == K_WORD and \
                                toks[nn].text.lower() == fn["lower"]:
                            sites.append(nn)
            elif t.kind in (K_STR, K_DSTR):
                v = string_value(t)
                if v is None:
                    continue
                prev = prev_nonspace(toks, idx)
                # 1. invoked via 'Name' / "Name" in command position
                if v.lower() == fn["lower"] and is_command_position(idx):
                    sites.append(idx)
                    continue
                # 2. function:Name provider path string
                if v.lower() == "function:" + fn["lower"]:
                    sites.append(idx)
                    continue
                # 3. referenced by name in Get-Command / Get-Help / Remove-Item
                if prev is not None and toks[prev].kind == K_WORD and \
                        toks[prev].text.lower() in FUNCTION_ARG_CMDS and \
                        v.lower() == fn["lower"]:
                    sites.append(idx)
                    continue
                if _is_fn_ref_arg(toks, idx) and v.lower() == fn["lower"]:
                    sites.append(idx)
        fn_call_sites[fn["lower"]] = sites
        if new is None:
            continue
        set_edit(fn["name_idx"], new, priority=9)
        for s in sites:
            if toks[s].kind == K_WORD:
                set_edit(s, new, priority=9)
            else:
                set_edit(s, _requote(new, toks[s]), priority=9)

    # --- param renames: declarations, refs, call-site switches ------------
    for fn in functions:
        low = fn["lower"]
        if low in fn_map:
            fn_name_tok = fn["name_idx"]
            body_start = fn["open_idx"]
            body_end = fn["close_idx"]
        else:
            fn_name_tok = None
            body_start = fn["open_idx"]
            body_end = fn["close_idx"]
        for p in fn["params"]:
            if p not in param_map:
                continue
            new = param_map[p]
            # declarations + refs within function body
            for idx in range(body_start, body_end + 1):
                t = toks[idx]
                if t.kind == K_VAR and var_name(t) is not None and \
                        var_name(t).lower() == p:
                    if in_raw(t.start):
                        continue
                    set_edit(idx, "$" + new if not var_is_braced(t)
                             else "${%s}" % new, priority=8)
            # $PSBoundParameters['p'] / .ContainsKey('p') / etc.
            for idx in range(body_start, body_end + 1):
                if toks[idx].kind not in (K_STR, K_DSTR):
                    continue
                v = string_value(toks[idx])
                if v is None or v.lower() != p:
                    continue
                if _is_boundparam_key(toks, idx):
                    set_edit(idx, _requote(new, toks[idx]), priority=8)
            # call-site switches -Name
            if low in fn_map and p not in OPERATORS:
                for cs in fn_call_sites.get(low, []):
                    end = _arg_region_end(toks, cs)
                    if end is None:
                        continue
                    for j in range(cs + 1, end):
                        if toks[j].kind == K_OP and toks[j].text == "-":
                            w = next_nonspace(toks, j)
                            if w is not None and w < end and \
                                    toks[w].kind == K_WORD and \
                                    toks[w].text.lower() == p:
                                edits[(j, w)] = ("-%s" % new, 8)

    # --- variable renames -------------------------------------------------
    for idx, t in enumerate(toks):
        if t.kind == K_VAR:
            name = var_name(t)
            if not name:
                continue
            key = name.lower()
            if key not in rename_map:
                continue
            if in_raw(t.start):
                continue
            new = rename_map[key]
            if var_is_braced(t):
                set_edit(idx, "${%s}" % new, priority=8)
            else:
                drv = var_drive(t)
                if drv:
                    set_edit(idx, "$%s:%s" % (drv, new), priority=8)
                else:
                    set_edit(idx, "$" + new, priority=8)
        elif t.kind == K_OP and t.text == "@":
            nxt = next_nonspace(toks, idx)
            if nxt is None:
                continue
            nt = toks[nxt]
            key = None
            if nt.kind == K_WORD and re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", nt.text):
                key = nt.text.lower()
            elif nt.kind == K_STR:
                v = string_value(nt)
                if v is not None and re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", v):
                    key = v.lower()
            if key and key in rename_map:
                set_edit(nxt, rename_map[key], priority=8)
                report["splats"] += 1

    # --- string re-encoding inside interpolation --------------------------
    for idx, t in enumerate(toks):
        if t.kind == K_DSTR:
            inner = t.text[1:-1]
            rewritten = rewrite_dq_inner(inner, rename_map)
            if rewritten != inner:
                set_edit(idx, '"%s"' % rewritten, priority=8)
        elif t.kind == K_HD:
            inner = t.text[2:-2]
            rewritten = rewrite_dq_inner(inner, rename_map)
            if rewritten != inner:
                set_edit(idx, t.text[:2] + rewritten + t.text[-2:], priority=8)

    # --- string obfuscation -----------------------------------------------
    if opts.strings:
        for idx, t in enumerate(toks):
            if t.kind not in (K_STR, K_DSTR):
                continue
            if idx in edits:
                continue
            if in_raw(t.start):
                continue
            prev = prev_nonspace(toks, idx)
            if prev is not None and toks[prev].kind == K_OP and \
                    toks[prev].text in (".", "::", "?."):
                continue  # member access
            if is_ht_key(idx):
                continue
            if bracket_depth[idx] > 0:
                continue  # inside [ ... ] -> attribute/type arguments must be
                # constant, and indexers need no change
            if is_command_position(idx):
                continue  # bare string statement / command name
            v = string_value(t)
            if v is None:
                continue
            if len(v) < opts.min_string_len:
                continue
            # do not touch validate-set attribute names that are also common
            enc = pick_encoder(v, opts.string_mode)
            set_edit(idx, "(%s)" % enc, priority=2)
            report["strings"] += 1

    # --- comments ----------------------------------------------------------
    if opts.comments == "replace" or opts.comments == "strip":
        first = True
        for idx, t in enumerate(toks):
            if t.kind != K_COM:
                continue
            if first and re.match(r"^\s*#!", t.text):
                first = False
                continue
            if re.match(r"^\s*#requires", t.text, re.IGNORECASE):
                continue
            if opts.comments == "strip":
                set_edit(idx, " ", priority=1)
            else:
                repl = _fake_comment(t.text)
                if not t.text.startswith("<#") and t.text.endswith("\r"):
                    repl += "\r"
                set_edit(idx, repl, priority=3)
                report["comments"] += 1
            first = False

    # --- whitespace --------------------------------------------------------
    if opts.whitespace:
        for idx, t in enumerate(toks):
            if t.kind != K_WS:
                continue
            if "\r" in t.text:
                continue  # CRLF line ending: keep the \r
            if in_raw(t.start):
                continue
            nsp = _pick((1, 1, 1, 2, 2, 3))
            set_edit(idx, " " * nsp, priority=1)
            report["whitespace"] += 1

    # ------------------------------------------------------------------
    # 4. apply edits
    # ------------------------------------------------------------------
    if not edits:
        return src, report

    sub_edits = []
    for key, (new_text, prio) in edits.items():
        if isinstance(key, tuple):
            a, b = key
            sub_edits.append((toks[a].start, toks[b].end, new_text, prio))
        else:
            sub_edits.append((toks[key].start, toks[key].end, new_text, prio))

    sub_edits.sort(key=lambda e: e[0])
    merged = []
    for st, en, tx, pr in sub_edits:
        if merged and st < merged[-1][1]:
            last = merged[-1]
            if pr > last[3]:
                merged[-1] = (last[0], max(last[1], en), tx, pr)
            continue
        merged.append((st, en, tx, pr))

    out = src
    for st, en, tx, _pr in reversed(merged):
        out = out[:st] + tx + out[en:]

    return out, report


def _arg_region_end(toks, start):
    """Return the token index marking the end of a command's argument region
    (exclusive), or None if the region runs to end of file."""
    depth = 0
    j = start + 1
    n = len(toks)
    while j < n:
        t = toks[j]
        if t.kind == K_OP:
            if t.text in "([{":
                depth += 1
            elif t.text in ")]}":
                if depth > 0:
                    depth -= 1
                    j += 1
                    continue
                else:
                    return j
            elif depth == 0 and t.text in (";", "|", "&&", "||", "{", "}"):
                return j
        elif t.kind == K_NL and depth == 0:
            return j
        j += 1
    return n


def _is_fn_ref_arg(toks, idx):
    """True if the WORD token at idx is the *name argument* of a command like
    Get-Command / Get-Help / Remove-Item (positional or after -Name)."""
    prev = prev_nonspace(toks, idx)
    if prev is None:
        return False
    if toks[prev].kind == K_WORD and \
            toks[prev].text.lower() in FUNCTION_ARG_CMDS:
        return True
    if toks[prev].kind == K_WORD and toks[prev].text.lower() == "name":
        dash = prev_nonspace(toks, prev)
        if dash is not None and toks[dash].kind == K_OP and \
                toks[dash].text == "-":
            cmd = prev_nonspace(toks, dash)
            if cmd is not None and toks[cmd].kind == K_WORD and \
                    toks[cmd].text.lower() in FUNCTION_ARG_CMDS:
                return True
    return False


def _is_boundparam_key(toks, idx):
    """True if the string token at idx is a key access into $PSBoundParameters
    or $MyInvocation.BoundParameters (indexer or .ContainsKey/.Contains/.Remove
    method call)."""
    prv = prev_nonspace(toks, idx)
    if prv is None:
        return False
    if toks[prv].kind == K_OP and toks[prv].text == "[":
        base = prev_nonspace(toks, prv)
        if base is not None and toks[base].kind == K_VAR and \
                var_name(toks[base]) is not None and \
                var_name(toks[base]).lower() == "psboundparameters":
            return True
        if base is not None and toks[base].kind == K_OP and \
                toks[base].text == ".":
            bb = prev_nonspace(toks, base)
            if bb is not None and toks[bb].kind == K_VAR and \
                    var_name(toks[bb]) is not None and \
                    var_name(toks[bb]).lower() == "myinvocation":
                w = prev_nonspace(toks, bb)
                if w is not None and toks[w].kind == K_WORD and \
                        toks[w].text.lower() == "boundparameters":
                    return True
        return False
    if toks[prv].kind == K_OP and toks[prv].text == "(":
        meth = prev_nonspace(toks, prv)
        if meth is None or toks[meth].kind != K_WORD or \
                toks[meth].text.lower() not in ("containskey", "contains",
                                                "remove"):
            return False
        dot = prev_nonspace(toks, meth)
        if dot is None or toks[dot].kind != K_OP or toks[dot].text != ".":
            return False
        recv = prev_nonspace(toks, dot)
        if recv is None or toks[recv].kind != K_VAR:
            return False
        rname = var_name(toks[recv])
        if rname is not None and rname.lower() == "psboundparameters":
            return True
        if rname is not None and rname.lower() == "myinvocation":
            dot2 = prev_nonspace(toks, recv)
            if dot2 is not None and toks[dot2].kind == K_OP and \
                    toks[dot2].text == ".":
                bp = prev_nonspace(toks, dot2)
                if bp is not None and toks[bp].kind == K_WORD and \
                        toks[bp].text.lower() == "boundparameters":
                    return True
    return False


def _requote(name, tok):
    if tok.kind == K_DSTR:
        return '"%s"' % name
    return "'%s'" % name


def _fake_comment(text):
    words = " ".join(
        "".join(_pick("abcdefghijklmnopqrstuvwxyz")
                for _ in range(_pick(range(4, 9))))
        for _ in range(_pick(range(2, 5))))
    if text.startswith("<#"):
        return "<# %s #>" % words
    return "# %s" % words


# ---------------------------------------------------------------------------
# IO / CLI
# ---------------------------------------------------------------------------

def sha256(data):
    return hashlib.sha256(data).hexdigest()


def read_script(path):
    with open(path, "rb") as f:
        raw = f.read()
    bom = b""
    if raw.startswith(b"\xef\xbb\xbf"):
        bom = b"\xef\xbb\xbf"
        raw = raw[3:]
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        text = raw.decode("latin-1")
    return text, bom


def write_script(path, text, bom):
    with open(path, "wb") as f:
        if bom:
            f.write(bom)
        f.write(text.encode("utf-8"))


def pwsh_validate(path):
    exe = shutil.which("pwsh") or shutil.which("powershell")
    if not exe:
        return None
    code = (
        "$e=$null;"
        "[void][System.Management.Automation.Language.Parser]::ParseFile("
        "'%s',[ref]$null,[ref]$e);"
        "if($e){$e | ForEach-Object{$_.Message}}else{'OK'}" % path.replace("'", "''")
    )
    try:
        r = subprocess.run([exe, "-NoProfile", "-Command", code],
                           capture_output=True, text=True, timeout=60)
        out = (r.stdout or "").strip()
        return "OK" if out == "OK" else out
    except Exception as exc:
        return "pwsh error: %s" % exc


def process_file(in_path, out_path, opts):
    text, bom = read_script(in_path)
    new_text, report = transform(text, opts)
    ok = struct_ok(new_text)
    if not ok:
        raise RuntimeError(
            "structural validation failed on output; refusing to write "
            "(input may be malformed or a transformer bug)")
    write_script(out_path, new_text, bom)
    return report, ok


def main(argv=None):
    ap = argparse.ArgumentParser(
        prog="break_ps1_signature.py",
        description="Rewrite .ps1 scripts so on-disk signatures change while "
                    "runtime behaviour stays identical.",
        epilog=(
            "Notes:\n"
            "  * String/output text is preserved byte-for-byte at runtime; the "
            "  *generating code* is what changes, so stdout is the same but the "
            "  file signature differs.\n"
            "  * Renaming is conservative. Things it cannot safely reach are left "
            "  alone (env:/using: vars, names used inside $() in strings, member "
            "  access, string keys of ordinary hashtables).\n"
            "  * --validate runs the real PowerShell parser on the result when "
            "  pwsh/powershell is on PATH."),
    )
    ap.add_argument("path", nargs="+", help="input .ps1 file(s) or directories")
    ap.add_argument("-o", "--out", help="output file (single input) or directory")
    ap.add_argument("-r", "--recursive", action="store_true",
                    help="recurse into directories")
    ap.add_argument("-i", "--in-place", action="store_true",
                    help="overwrite input files (keeps a .bak)")
    ap.add_argument("--seed", type=int, default=None,
                    help="random seed for reproducible output")
    ap.add_argument("--no-functions", action="store_true",
                    help="do not rename function names")
    ap.add_argument("--no-params", action="store_true",
                    help="do not rename parameter names")
    ap.add_argument("--no-vars", action="store_true",
                    help="do not rename variable names")
    ap.add_argument("--no-strings", action="store_true",
                    help="do not re-encode string literals")
    ap.add_argument("--no-whitespace", action="store_true",
                    help="do not randomize whitespace")
    ap.add_argument("--comments", choices=["replace", "strip", "keep"],
                    default="replace",
                    help="how to treat comments (default: replace)")
    ap.add_argument("--string-mode", choices=["mixed", "base64", "hex"],
                    default="mixed")
    ap.add_argument("--min-string-len", type=int, default=2,
                    help="minimum string length to re-encode (default 2)")
    ap.add_argument("--allow-splat-rename", action="store_true",
                    help="rename params even when their name is also a "
                         "hashtable key (risky with splatting)")
    ap.add_argument("--rename-script-params", action="store_true",
                    help="also rename script-level param(...) names (breaks "
                         "external invocations like .\\s.ps1 -Name x)")
    ap.add_argument("--check", action="store_true",
                    help="only tokenize/validate and report, write nothing")
    ap.add_argument("--validate", action="store_true",
                    help="run the real PowerShell parser on outputs when pwsh "
                         "is available")
    ap.add_argument("-q", "--quiet", action="store_true")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args(argv)

    if args.seed is not None:
        import random as _random
        global _rng
        _rng = _random.Random(args.seed)

    opts = argparse.Namespace(
        functions=not args.no_functions,
        params=not args.no_params,
        vars=not args.no_vars,
        strings=not args.no_strings,
        whitespace=not args.no_whitespace,
        comments=args.comments,
        string_mode=args.string_mode,
        min_string_len=args.min_string_len,
        allow_splat_rename=args.allow_splat_rename,
        rename_script_params=args.rename_script_params,
    )

    files = []
    for p in args.path:
        if os.path.isdir(p):
            if args.recursive:
                for root, _dirs, fs in os.walk(p):
                    for f in sorted(fs):
                        if f.lower().endswith(".ps1"):
                            files.append(os.path.join(root, f))
            else:
                for f in sorted(os.listdir(p)):
                    if f.lower().endswith(".ps1"):
                        files.append(os.path.join(p, f))
        else:
            files.append(p)

    if not files:
        print("no .ps1 files found", file=sys.stderr)
        return 2

    if args.out and os.path.isfile(args.out) and len(files) > 1:
        print("--out must be a directory when processing multiple files",
              file=sys.stderr)
        return 2

    exit_code = 0
    for f in files:
        try:
            if args.check:
                text, _bom = read_script(f)
                _new, report = transform(text, opts)
                ok = struct_ok(_new)
                if not ok:
                    print("[FAIL] %s -> structural check failed" % f)
                    exit_code = 1
                else:
                    print("[OK]   %s -> structurally valid" % f)
                    _summarize(f, report, verbose=args.verbose)
                continue

            if args.in_place:
                bak = f + ".bak"
                shutil.copy2(f, bak)
                out_path = f
            elif args.out:
                if os.path.isdir(args.out):
                    out_path = os.path.join(args.out, os.path.basename(f))
                else:
                    if len(files) > 1 or args.out.endswith(os.sep) or \
                            os.path.isdir(args.out):
                        os.makedirs(args.out, exist_ok=True)
                        out_path = os.path.join(args.out, os.path.basename(f))
                    else:
                        parent = os.path.dirname(os.path.abspath(args.out))
                        os.makedirs(parent, exist_ok=True)
                        out_path = args.out
            else:
                base, ext = os.path.splitext(f)
                out_path = base + ".obf" + ext

            report, ok = process_file(f, out_path, opts)
            in_hash = sha256(open(f, "rb").read())
            out_hash = sha256(open(out_path, "rb").read())
            in_size = os.path.getsize(f)
            out_size = os.path.getsize(out_path)

            if args.validate:
                vres = pwsh_validate(out_path)
                if vres == "OK":
                    ok = True
                    if not args.quiet:
                        print("  pwsh parse: OK")
                elif vres is None:
                    if args.verbose:
                        print("  pwsh parse: skipped (no pwsh)")
                else:
                    print("  pwsh parse: FAILED", file=sys.stderr)
                    print(vres, file=sys.stderr)
                    exit_code = 1

            if not args.quiet:
                print("%s -> %s" % (f, out_path))
                print("  sha256 %s -> %s  (%d -> %d bytes)" % (
                    in_hash[:16], out_hash[:16], in_size, out_size))
                _summarize(f, report, verbose=args.verbose)
                if report["skipped"] and args.verbose:
                    for s in report["skipped"]:
                        print("    skip: %s" % s)
        except Exception as exc:
            print("[ERROR] %s: %s" % (f, exc), file=sys.stderr)
            exit_code = 1
    return exit_code


def _summarize(path, report, verbose=False):
    if verbose or report["functions"] or report["params"] or report["vars"] \
            or report["strings"] or report["comments"]:
        print("  renamed: %d function(s), %d parameter(s), %d variable(s), "
              "%d splat(s) | re-encoded: %d string(s) | comments: %d | "
              "whitespace: %d" % (
                  report["functions"], report["params"], report["vars"],
                  report["splats"], report["strings"], report["comments"],
                  report["whitespace"]))


if __name__ == "__main__":
    sys.exit(main())
