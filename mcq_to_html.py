#!/usr/bin/env python3
"""
mcq_to_html.py — Convert a plain-text MCQ file into an offline, interactive
single-file HTML quiz app.

USAGE:
    python3 mcq_to_html.py input.txt output.html \
        --book-title "ZOOLOGY 102" \
        --book-sub "Revision Quiz"

REQUIREMENTS:
- Python 3 only.

EXPECTED TEXT FORMAT (per question):

    1. Question text here?
    A. Option one
    B. Option two
    C. Option three
    D. Option four
    E. Option five (optional)
    F. Option six (optional)
    Answer: B
    Explanation: Optional one-line reason the answer is correct.

- Question numbers may be plain ("1.") or prefixed ("Q1.").
- Answer lines may say "Answer:" or "Ans:" (case doesn't matter).
- An optional "Explanation:" (or "Expl:") line right after the answer is
  shown to the user after they answer that question in the HTML quiz.
  Leave it out entirely for questions that don't need one.
- A plain line while options are being listed (before the Answer line)
  is treated as a wrapped continuation of the previous option, so long
  options pasted across two lines stay intact.
- Any other standalone non-empty line is treated as a HEADER (section title
  or subtitle). Every header line always starts a brand-new "Part"/topic in
  the table of contents, regardless of whether question numbering resets to
  1 or keeps incrementing across the whole file.

NOTES ON THIS VERSION:
- The department name is fixed to "Department of Nursing" everywhere and
  is no longer a command-line option.
- For every question, the options are shuffled into a random new
  order (independently per question). This happens once when the
  HTML is generated, AND again in the browser on every page load/refresh,
  so the correct answer doesn't sit in the same slot for repeat visits
  either.
- The visual theme follows a Bugatti-style design system: pure black
  canvas, white uppercase letterspaced display headlines, serif body
  copy, monospace button/caption labels, transparent pill CTAs with a
  white outline, square corners except on buttons, and no light mode.
  No external fonts or assets are loaded (system font stacks only),
  so the quiz is fully offline.
- Optional: the HTML quiz can be gated behind a single password via
  --password (see PASSWORD PROTECTION section below).

HOW TO USE THIS SCRIPT (PLAIN ENGLISH, WITH A WORKED EXAMPLE)
--------------------------------------------------------------------------------
Step 1 — Never seen this before? Run this first to see a real example:

    python3 mcq_to_html.py --example

    This creates a file called example_input.txt in the current folder, showing
    exactly what your questions file should look like, and prints the exact
    commands to turn it into a quiz.

Step 2 — Put YOUR OWN questions in a .txt file, one question per block, like
         this (this is the ONLY format the script understands):

    1. What pumps blood?
    A. Heart
    B. Lung
    C. Kidney
    D. Liver
    E. Spleen
    Answer: A

    2. Which organ filters blood?
    A. Liver
    B. Kidney
    C. Heart
    D. Spleen
    E. Lung
    Answer: B

    Rules:
    - Each question starts with a number and a period, e.g. "1." or "Q1."
    - Options labeled A. to F. (4-option questions, A to D, still work;
      E and F are optional). A long option may wrap onto the next line.
    - The line "Answer: X" (or "Ans: X") tells the script which option is
      correct — X must be A to F ("Answer: (B)" also works).
    - You can add a plain title line above a group of questions (e.g.
      "TOPIC 1: CELLS") to organize them into named sections. This is
      optional.

Step 3 — Run the script, giving it your input file and a name for the output:

    python3 mcq_to_html.py myquestions.txt quiz.html --book-title "My Quiz"

    This makes the interactive tap-to-answer quiz as a single .html file
    (the output filename is forced to end in .html if it doesn't already).
    --book-title and --book-sub are just the title/subtitle shown at the top —
    change them to whatever you want, they don't affect parsing at all.

Step 4 — Open the .html file in a browser to check it, then share it (e.g.
         via Netlify Drop) so other people can open the link and answer the
         questions.

That's it — every time you have a new set of questions, save them into a new
.txt file (same format) and repeat Step 3 with a new file name.
--------------------------------------------------------------------------------

PASSWORD PROTECTION (HTML quiz only)
--------------------------------------------------------------------------------
There are two ways to gate the HTML quiz behind a lock screen:

1. One shared password for everyone:

    python3 mcq_to_html.py myquestions.txt quiz.html --password "cohort2026"

2. A personal password per person (e.g. registration numbers) that anyone
   can reuse as many times as they like — put one reg number per line in a
   .txt file and pass it with --password-file:

    python3 mcq_to_html.py myquestions.txt quiz.html --password-file regnos.txt

   Any reg number in that file unlocks the quiz, and there's no limit on
   how many times each one can be used.

IMPORTANT — please read before relying on either option:

These are a client-side, single static HTML file with no server behind
them, which means they're a deterrent, not real security:
- The script never stores the plaintext passwords/reg numbers in the file
  — it embeds SHA-256 hashes instead — but anyone who views the page
  source, or is determined enough, can still extract the questions/answers
  directly from the embedded quiz data, regardless of the lock screen.
- There's no rate-limiting, no way to tell which person unlocked it, and
  no way to revoke a reg number once someone has the file.
- Use these to keep casual/accidental visitors out (e.g. a link shared in
  a group chat), not to protect genuinely sensitive or high-stakes content.
--------------------------------------------------------------------------------

"""

import argparse
import base64
import hashlib
import html
import json
import mimetypes
import os
import random
import re
import sys
from pathlib import Path


# ----------------------------------------------------------------------------
# 0. FIXED IDENTITY (not user-configurable)
# ----------------------------------------------------------------------------

DEPARTMENT_NAME = "Department of Nursing"


# ----------------------------------------------------------------------------
# 1. PARSING
# ----------------------------------------------------------------------------

Q_START = re.compile(r'^(Q?\d+)\.\s+(.*)')
OPT_RE = re.compile(r'^([A-F])[.)]\s*(.*)')
ANS_RE = re.compile(r'^(?:Answer|Ans):\s*(.*)', re.IGNORECASE)
EXPL_RE = re.compile(r'^(?:Explanation|Expl):\s*(.*)', re.IGNORECASE)
IMG_RE = re.compile(r'^(?:Image|Img):\s*(.*)', re.IGNORECASE)
# Purely decorative divider lines (====, ----, ****, etc.) carry no title
# text and are dropped rather than being folded into a Part's title/subtitle.
DIVIDER_RE = re.compile(r'^([=\-*_#~])\1{3,}$')


def starts_question(lines, i):
    """True if an "A." option follows line i before any other numbered,
    Answer or blank line, so it is a real question and not a numbered step."""
    for line in (l.strip() for l in lines[i + 1:]):
        if not line or Q_START.match(line) or ANS_RE.match(line):
            return False
        if re.match(r'^A[.)]', line):
            return True
    return False


def _answer_letter(raw):
    """The A-F letter in an Answer value, so '(B)', 'B.' and 'b' all work."""
    raw = raw or ''
    m = (re.search(r'\(\s*([A-Fa-f])\s*\)', raw)
         or re.search(r'\b([A-Fa-f])\b', raw)
         or re.match(r'\s*([A-Fa-f])', raw))
    return m.group(1).upper() if m else ''


def parse_blocks(text):
    # Strip a UTF-8 BOM so it can't hide the first header/question.
    text = text.lstrip('\ufeff')
    lines = [l.rstrip('\n') for l in text.splitlines()]
    blocks = []
    cur_q = None
    i, n = 0, len(lines)

    def flush():
        nonlocal cur_q
        if cur_q is not None:
            cur_q.pop('_stage', None)
            blocks.append(cur_q)
            cur_q = None

    while i < n:
        line = lines[i].strip()

        if line == '' or DIVIDER_RE.match(line):
            if cur_q is not None and cur_q.get('_stage') in ('q', 'expl'):
                cur_q['_stage'] = 'opt'
            i += 1
            continue

        m_ans = ANS_RE.match(line)
        m_expl = EXPL_RE.match(line)
        m_img = IMG_RE.match(line)
        m_opt = OPT_RE.match(line)
        m_q = Q_START.match(line)

        if m_ans:
            if cur_q is not None:
                cur_q['answer'] = _answer_letter(m_ans.group(1)) or m_ans.group(1).strip()
                cur_q['_stage'] = 'ans'
            i += 1
            continue

        if m_img:
            if cur_q is not None:
                cur_q['image'] = m_img.group(1).strip()
            i += 1
            continue

        if m_expl:
            if cur_q is not None:
                cur_q['explanation'] = m_expl.group(1).strip()
                cur_q['_stage'] = 'expl'
            i += 1
            continue

        if m_opt and cur_q is not None and cur_q.get('_stage') in ('q', 'opt'):
            letter, opt_text = m_opt.groups()
            cur_q['options'][letter] = opt_text.strip()
            cur_q['_stage'] = 'opt'
            i += 1
            continue

        # A plain line after options have started but before the Answer
        # line is a wrapped continuation of the most recent option
        # (common when MCQs are pasted from a PDF/Word doc). Without
        # this it was misread as a header, the remaining options became
        # headers too, and the whole question was dropped.
        if (cur_q is not None and cur_q.get('_stage') == 'opt'
                and cur_q['options'] and not m_q):
            last = next(reversed(cur_q['options']))
            cur_q['options'][last] = (cur_q['options'][last] + ' ' + line).strip()
            i += 1
            continue

        # While still inside the current question's explanation, a numbered
        # line (e.g. "1. Identify the exponent...") is a continuation of
        # that explanation's own step list, NOT the start of a new question
        # — even though it happens to match the same "digit + period" shape
        # as a real question start. An explanation only ends at a blank
        # line (handled above, which flips _stage to 'opt'), so this check
        # must win over the m_q check below for as long as _stage is still
        # 'expl'. Without this, every numbered explanation step gets
        # misread as a new question, which then swallows the following
        # step as if it were that bogus question's own body/options —
        # cascading into dropped real questions further down the file.
        if (cur_q is not None and cur_q.get('_stage') == 'expl'
                and not (m_q and starts_question(lines, i))):
            cur_q['explanation'] = (cur_q['explanation'] or '') + '\n' + line
            i += 1
            continue

        if m_q:
            flush()
            num, qtext = m_q.groups()
            cur_q = {'type': 'question', 'number': num, 'text': qtext.strip(),
                     'options': {}, 'answer': None, 'explanation': None,
                     'image': None, '_stage': 'q'}
            i += 1
            continue

        if cur_q is not None and cur_q.get('_stage') == 'q':
            cur_q['text'] += ' ' + line
            i += 1
            continue

        flush()
        blocks.append({'type': 'header', 'text': line})
        i += 1

    flush()

    # Drop incomplete/broken questions (missing answer or <4 options) so the
    # output never shows a truncated/broken question. Warn about anything
    # dropped, and about an answer letter that doesn't match any option on
    # that question, so problems in the source .txt don't fail silently.
    clean = []
    for b in blocks:
        if b['type'] != 'question':
            clean.append(b)
            continue
        label = f"Q{b['number']}" if b.get('number') else f"\"{b['text'][:40]}...\""
        if not b['answer']:
            print(f"  [!] Warning: {label} has no Answer: line — dropped.")
            continue
        if not set('ABCD') <= set(b['options']):
            print(f"  [!] Warning: {label} has only {len(b['options'])} option(s) (need A to D, E/F optional) — dropped.")
            continue
        ans_letter = _answer_letter(b['answer'])
        if ans_letter not in b['options']:
            print(f"  [!] Warning: {label} answer '{b['answer']}' doesn't match any of its options "
                  f"({', '.join(sorted(b['options']))}) — dropped.")
            continue
        clean.append(b)

    return clean


def qnum_value(number_str):
    m = re.search(r'\d+', number_str)
    return int(m.group()) if m else None


def group_into_parts(blocks):
    """Group header/question blocks into Parts: every header line (section
    title) starts a brand-new Part/topic, regardless of question numbering."""
    parts = []
    cur_part = None
    pending_headers = []

    def start_part(title_lines):
        nonlocal cur_part
        # The header line immediately preceding the questions (i.e. the last
        # one) is the most specific and becomes the title; any earlier lines
        # (document banners, series labels, etc.) become the subtitle.
        title = title_lines[-1]
        subtitle = ' '.join(title_lines[:-1]) if len(title_lines) > 1 else None
        cur_part = {'title': title, 'subtitle': subtitle, 'items': []}
        parts.append(cur_part)

    i = 0
    while i < len(blocks):
        b = blocks[i]
        if b['type'] == 'header':
            pending_headers.append(b['text'])
            i += 1
            continue
        # b is a question
        if pending_headers:
            start_part(pending_headers)
            pending_headers = []
        if cur_part is None:
            start_part(['MCQ Compendium'])
        cur_part['items'].append(b)
        i += 1

    # Any trailing headers with no following question: attach as a final
    # subsection note (rare edge case).
    if pending_headers and cur_part is not None:
        cur_part['items'].append({'type': 'subsection', 'text': ' — '.join(pending_headers)})

    return parts


# ----------------------------------------------------------------------------
# 1b. RANDOMIZE OPTION ORDER
# ----------------------------------------------------------------------------

# Matches "option A" / "Option B" / "choice C" (any letter A-D) so mentions of
# a specific option inside an explanation can be kept in sync with wherever
# that option's text ends up after shuffling. Case of "option"/"choice" is
# preserved; only the letter is swapped.
OPTION_MENTION_RE = re.compile(r'\b([Oo]ption|[Cc]hoice)\s+([A-F])\b')


def remap_option_mentions(text, letter_map):
    """Rewrite "option A"/"choice B"-style references in `text` using
    `letter_map` (old letter -> new letter), so explanations stay correct
    after the options they refer to have been shuffled to new letters."""
    if not text:
        return text

    def _sub(m):
        word, letter = m.group(1), m.group(2).upper()
        return f"{word} {letter_map.get(letter, letter)}"

    return OPTION_MENTION_RE.sub(_sub, text)


LETTER_REF_RE = re.compile(r'\b[A-F]\s*(?:and|&|or)\s*[A-F]\b')
ABOVE_RE = re.compile(r'\b(?:all|none) of the above\b', re.IGNORECASE)


def randomize_question_options(q):
    """Shuffle a question's A/B/C/D option text into a new random order,
    update the recorded answer letter to match wherever the originally-correct
    text ends up, and rewrite any "option X" mentions inside the explanation
    so they still point at the right option after the shuffle. Mutates and
    returns q."""
    letters = ['A', 'B', 'C', 'D', 'E', 'F']
    orig_answer_letter = _answer_letter(q['answer'])
    correct_text = q['options'].get(orig_answer_letter)

    # Pair each original letter with its text so we can track exactly where
    # every option (not just the correct one) ends up after shuffling.
    pairs = [(l, q['options'][l]) for l in letters if l in q['options']]
    # "Both A and C" style options only make sense in the original order;
    # "All/None of the above" must stay last.
    if not any(LETTER_REF_RE.search(t) for _, t in pairs):
        random.shuffle(pairs)
        pairs.sort(key=lambda p: bool(ABOVE_RE.search(p[1])))

    new_options = {}
    letter_map = {}
    new_answer_letter = None
    for new_letter, (orig_letter, text) in zip(letters, pairs):
        new_options[new_letter] = text
        letter_map[orig_letter] = new_letter
        # Match by identity/position of the correct text. If two options have
        # identical text, this simply picks the first match, which still
        # yields a correct answer.
        if new_answer_letter is None and text == correct_text:
            new_answer_letter = new_letter

    q['options'] = new_options
    q['answer'] = new_answer_letter or orig_answer_letter
    q['explanation'] = remap_option_mentions(q.get('explanation'), letter_map)
    return q


def randomize_all(parts):
    for part in parts:
        for item in part['items']:
            if item['type'] == 'question':
                randomize_question_options(item)
    return parts


# ----------------------------------------------------------------------------
# 2. (removed — this build previously generated a printable PDF booklet here;
#    only the interactive HTML quiz below is kept)
# ----------------------------------------------------------------------------


def esc(s):
    return html.escape(s, quote=False)


def resolve_image_data_uri(raw_path, search_dirs, label):
    """Turn a user-written "Image: some.png" path into an embedded base64
    data URI. Tries the path as given, then relative to each of
    `search_dirs` (e.g. the input .txt's own folder, then the current
    working directory) — so images can sit next to the script OR next to
    the source .txt, matching however the user has their files organized.
    Returns None (and prints a warning) if the file can't be found/read."""
    candidates = [Path(raw_path)]
    if not Path(raw_path).is_absolute():
        candidates += [Path(d) / raw_path for d in search_dirs]
    found = next((p for p in candidates if p.is_file()), None)
    if found is None:
        print(f"  [!] Warning: {label} references image \"{raw_path}\" but that "
              f"file wasn't found — question shown without the image.")
        return None
    mime, _ = mimetypes.guess_type(str(found))
    if not mime or not mime.startswith("image/"):
        print(f"  [!] Warning: {label} image \"{raw_path}\" isn't a recognized "
              f"image type — question shown without the image.")
        return None
    try:
        raw_bytes = found.read_bytes()
    except OSError as e:
        print(f"  [!] Warning: {label} image \"{raw_path}\" couldn't be read ({e}) "
              f"— question shown without the image.")
        return None
    b64 = base64.b64encode(raw_bytes).decode("ascii")
    return f"data:{mime};base64,{b64}"


# ----------------------------------------------------------------------------
# 3. INTERACTIVE HTML QUIZ (single self-contained offline file)
# ----------------------------------------------------------------------------

def build_quiz_html(parts, book_title, book_sub, footer_text, passwords=None):
    """Build a single-file, offline-capable, mobile-friendly interactive quiz.

    No external fonts/CDNs are referenced so it works with no internet
    connection on any device/browser.

    If `passwords` is given (a list of strings — e.g. individual reg numbers,
    or a single shared password), the quiz is wrapped behind a client-side
    lock screen and any one of them will unlock it. Only SHA-256 hashes are
    embedded in the file, never the plaintext values — but see the PASSWORD
    PROTECTION note in the module docstring: this is a soft deterrent, not
    real security, since the whole file (including the quiz data) still
    ships to the browser regardless.

    Explanations shown to the user come only from the manual "Explanation:"
    line under each question in the input .txt file (see EXPECTED TEXT
    FORMAT in the module docstring)."""

    dept = DEPARTMENT_NAME
    total_q = sum(1 for p in parts for it in p['items'] if it['type'] == 'question')

    # Build a nested topics payload (one entry per Part) consumed by the
    # client-side JS. Each topic carries its own ordered items (questions +
    # subsection dividers) with LOCAL question numbering. Keeping data +
    # rendering in JS makes the table-of-contents / topic view instant with
    # no re-fetching, and lets us track per-topic answered progress by
    # mutating each question's "picked" field in place.
    topics_data = []
    for part in parts:
        q_local = 0
        items_out = []
        for item in part['items']:
            if item['type'] == 'subsection':
                items_out.append({"type": "subsection", "text": item["text"]})
                continue
            q_local += 1
            items_out.append({
                "type": "question",
                "n": q_local,
                "text": item['text'],
                "options": [{"letter": l, "text": item['options'][l]}
                            for l in ['A', 'B', 'C', 'D', 'E'] if l in item['options']],
                "answer": item['answer'],
                "explanation": item.get('explanation'),
                "image": item.get('image'),
                "picked": None,
            })
        topics_data.append({
            "title": part['title'],
            "subtitle": part.get('subtitle'),
            "qcount": q_local,
            "items": items_out,
        })

    # FIX 2: escape "</" so an accidental "</script>" inside question text can
    # never terminate the <script> block early. In JS, "<\/" === "</", so the
    # JSON parses identically.
    data_json = json.dumps(topics_data, ensure_ascii=False).replace("</", "<\\/")

    clean_passwords = [p.strip() for p in (passwords or []) if p and p.strip()]
    password_hashes = sorted({hashlib.sha256(p.encode("utf-8")).hexdigest() for p in clean_passwords})
    has_lock = bool(password_hashes)
    quiz_id = re.sub(r'[^a-z0-9]+', '-', book_title.strip().lower()).strip('-') or "quiz"

    css = '''
/* Bugatti-style design system: pure black canvas, white uppercase
   letterspaced display type, serif body copy, monospace buttons/captions,
   transparent pill CTAs with a white outline, square corners everywhere
   except buttons, no shadows, no gradients, no light mode. The only
   non-monochrome tones are the ice-blue link color and the semantic
   green/red colors used for correct/incorrect answer feedback. */
:root{
  --canvas:#000000; --soft:#0d0d0d; --card:#141414; --elevated:#1f1f1f;
  --hairline:#262626; --hairline-strong:#3a3a3a;
  --ink:#ffffff; --body:#cccccc; --body-strong:#e6e6e6;
  --muted:#999999; --muted-soft:#666666;
  --link:#c3d9f3; --success:#5fa657; --warning:#d4a017; --danger:#ff453a;
  --font-display:"Bugatti Display","Saira Condensed",-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif;
  --font-text:"Bugatti Text Regular","Cormorant Garamond","EB Garamond",Garamond,"Times New Roman",serif;
  --font-mono:"Bugatti Monospace","JetBrains Mono","IBM Plex Mono",ui-monospace,"SF Mono","Cascadia Mono",monospace;
}
*{box-sizing:border-box;}
html,body{margin:0;padding:0;}
body{
  font-family:var(--font-text);font-size:16px;font-weight:400;line-height:1.5;
  background:var(--canvas);color:var(--body);
  -webkit-tap-highlight-color:transparent;-webkit-font-smoothing:antialiased;
}
button{font-family:var(--font-mono);font-weight:400;}
button:active{opacity:.65;}
button:focus-visible,input:focus-visible{outline:1px solid var(--link);outline-offset:3px;}
b,strong{font-weight:400;}

/* --- Header: wordmark + display headline on black --- */
header{background:var(--canvas);color:var(--ink);text-align:center;padding:96px 24px 72px;}
header.site-header-collapsed{display:none;}
.dept{
  font-family:var(--font-display);font-size:14px;line-height:1;
  letter-spacing:6px;text-transform:uppercase;color:var(--ink);
}
h1{
  font-family:var(--font-display);font-size:64px;font-weight:400;line-height:1.1;
  letter-spacing:4px;text-transform:uppercase;color:var(--ink);
  margin:40px auto 24px;max-width:1000px;
}
.sub{font-size:20px;line-height:1.5;color:var(--body-strong);max-width:640px;margin:0 auto;}
.meta{
  font-family:var(--font-mono);font-size:11px;line-height:1.4;letter-spacing:2px;
  text-transform:uppercase;color:var(--muted);margin-top:40px;
}

/* No light mode in this system: the theme toggle is removed.
   Mode switch stays as a circular outline icon button. */
.theme-toggle{display:none;}
.mode-switch-btn{
  position:fixed;top:16px;right:16px;z-index:1100;width:40px;height:40px;
  border-radius:9999px;border:1px solid var(--ink);background:transparent;
  color:var(--ink);cursor:pointer;display:flex;align-items:center;justify-content:center;
  font-size:15px;
}
.mode-switch-btn.hidden{display:none;}
.sound-toggle{
  position:fixed;bottom:16px;right:16px;z-index:1100;width:40px;height:40px;
  border-radius:9999px;border:1px solid var(--hairline-strong);background:var(--canvas);
  color:var(--ink);cursor:pointer;display:flex;align-items:center;justify-content:center;
  font-size:15px;
}

main{max-width:980px;margin:0 auto;padding:72px 24px 96px;}
.app-view.hidden,#topic-view.hidden,#toc-view.hidden{display:none;}
.view-heading{
  font-family:var(--font-display);font-size:48px;font-weight:400;line-height:1.15;
  letter-spacing:3px;text-transform:uppercase;color:var(--ink);margin:0 0 16px;
}
.view-sub{font-size:16px;color:var(--body);margin-bottom:40px;}
#mode-select-view .view-heading,#mode-select-view .view-sub,
#exam-results-view .view-heading{text-align:center;}
.back-row{margin-bottom:28px;padding-right:56px;}
.back-btn{
  background:none;border:none;cursor:pointer;padding:12px 0;min-height:44px;
  font-family:var(--font-mono);font-size:12px;letter-spacing:2px;
  text-transform:uppercase;color:var(--link);
}

/* --- Buttons: transparent pills, white outline, monospace --- */
.mode-card-btn,.setup-start-btn,.results-btn.primary,.confirm-btn.confirm,
#lock-submit,.exam-submit-btn,.results-btn.secondary,.confirm-btn.cancel,
.exam-nav-btn,.exam-mark-btn{
  border:1px solid var(--ink);border-radius:9999px;background:transparent;color:var(--ink);
  font-family:var(--font-mono);font-size:14px;line-height:1;letter-spacing:2.5px;
  text-transform:uppercase;padding:14px 32px;min-height:44px;cursor:pointer;
}
.exam-nav-btn:disabled{border-color:var(--hairline-strong);color:var(--muted-soft);cursor:default;}
.setup-start-btn:disabled{opacity:.4;cursor:default;}

/* --- Mode selection --- */
.mode-grid{display:grid;grid-template-columns:1fr 1fr;gap:40px;}
.mode-card{
  background:var(--card);border:1px solid var(--hairline);border-radius:0;
  padding:32px;display:flex;flex-direction:column;align-items:flex-start;gap:14px;
}
.mode-card-icon{display:none;}
.mode-card-title{
  font-family:var(--font-display);font-size:24px;line-height:1.3;letter-spacing:1.5px;
  text-transform:uppercase;color:var(--ink);
}
.mode-card-desc{font-size:16px;color:var(--body);flex:1;}
.mode-card-btn{margin-top:16px;}

/* --- Table of contents: listing rows with hairlines --- */
.toc-list{display:flex;flex-direction:column;}
.toc-card{
  display:flex;align-items:center;gap:24px;text-align:left;width:100%;
  background:transparent;border:none;border-bottom:1px solid var(--hairline);
  border-radius:0;padding:24px 0;cursor:pointer;color:inherit;
}
.toc-card:first-child{border-top:1px solid var(--hairline);}
.toc-num{
  flex-shrink:0;min-width:44px;font-family:var(--font-mono);font-size:12px;
  letter-spacing:2px;color:var(--muted);
}
.toc-card.done .toc-num{color:var(--ink);}
.toc-body{flex:1 1 auto;min-width:0;}
.toc-title{
  font-family:var(--font-display);font-size:20px;line-height:1.3;letter-spacing:1px;
  text-transform:uppercase;color:var(--ink);
}
.toc-subtitle{font-size:14px;color:var(--muted);margin-top:4px;}
.toc-progress-row{display:flex;align-items:center;gap:16px;margin-top:16px;}
.toc-bar{flex:1;height:1px;background:var(--hairline);}
.toc-bar-fill{height:100%;background:var(--ink);transition:width .25s ease;}
.toc-count{
  flex-shrink:0;font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--muted);white-space:nowrap;
}
.toc-chevron{flex-shrink:0;color:var(--ink);font-size:20px;line-height:1;}

/* --- Topic / read mode --- */
.topic-title{
  font-family:var(--font-display);font-size:32px;line-height:1.2;letter-spacing:2px;
  text-transform:uppercase;color:var(--ink);
}
.topic-subtitle{font-size:16px;color:var(--body);margin-top:8px;}
.topic-meta{
  font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--muted);margin:16px 0 28px;
}
.part-label,.subsection-title{
  font-family:var(--font-display);font-size:20px;line-height:1.3;letter-spacing:1px;
  text-transform:uppercase;color:var(--ink);margin:64px 0 24px;
}
.part-label:first-child{margin-top:8px;}
.search-wrap{position:relative;margin-bottom:36px;margin-right:56px;}
#search{
  width:100%;height:44px;padding:12px 0 12px 32px;border-radius:0;
  border:none;border-bottom:1px solid var(--hairline-strong);
  background:transparent;color:var(--ink);
  font-family:var(--font-text);font-size:16px;outline:none;
}
#search::placeholder{color:var(--muted);}
#search:focus{border-bottom:1px solid var(--ink);outline:none;}
.search-icon{position:absolute;left:0;top:50%;transform:translateY(-50%);color:var(--muted);font-size:13px;}

.card,.exam-q-card,.review-item,.exam-nav-panel,.exam-info-card{
  background:var(--card);border:1px solid var(--hairline);border-radius:0;padding:32px;
}
.card{margin-bottom:24px;}
.card.hidden{display:none;}
.q-row{display:flex;gap:14px;align-items:flex-start;}
.q-num{
  flex-shrink:0;min-width:24px;padding-top:4px;font-family:var(--font-mono);
  font-size:12px;letter-spacing:2px;color:var(--muted);
}
.q-text{font-size:18px;line-height:1.45;color:var(--body-strong);}
.exam-q-text{font-size:21px;line-height:1.45;color:var(--body-strong);margin-bottom:32px;}
.q-image,.exam-q-image,.review-q-image{
  display:block;max-width:100%;max-height:360px;width:auto;height:auto;
  border-radius:0;margin:0 0 32px;object-fit:contain;
}
.options{margin-top:24px;}
.opt,.exam-opt{
  display:flex;gap:12px;align-items:center;font-size:16px;color:var(--body);
  padding:13px 16px;border-radius:0;border:1px solid var(--hairline);
  background:transparent;margin-bottom:10px;cursor:pointer;min-height:50px;
  transition:border-color .15s ease,color .15s ease;
}
.opt .letter,.exam-opt .letter{
  font-family:var(--font-mono);font-size:12px;letter-spacing:2px;
  color:var(--muted);width:20px;flex-shrink:0;
}
.card.answered .opt{cursor:default;}
.opt.pick-correct,.opt.reveal-correct{border-color:var(--success);color:var(--ink);}
.opt.pick-correct .letter,.opt.reveal-correct .letter{color:var(--success);}
.opt.pick-wrong{border-color:var(--danger);color:var(--ink);}
.opt.pick-wrong .letter{color:var(--danger);}
.exam-opt.selected{border-color:var(--ink);color:var(--ink);}
.exam-opt.selected .letter{color:var(--ink);}
.feedback{
  font-family:var(--font-mono);font-size:11px;letter-spacing:2px;text-transform:uppercase;
  max-height:0;overflow:hidden;opacity:0;
  transition:max-height .3s ease,opacity .3s ease,margin-top .3s ease;
}
.feedback.show{max-height:40px;opacity:1;margin-top:18px;}
.feedback.correct{color:var(--success);}
.feedback.wrong{color:var(--danger);}
.explain{
  font-size:15px;line-height:1.6;color:var(--body);background:var(--soft);
  border-left:1px solid var(--hairline-strong);border-radius:0;
  padding:0 24px;max-height:0;overflow:hidden;opacity:0;
  transition:max-height .3s ease,opacity .3s ease,margin-top .3s ease,padding .3s ease;
}
.explain.show{max-height:480px;opacity:1;overflow-y:auto;margin-top:16px;padding:24px;}
.expl-line{display:block;margin-top:12px;}
.expl-line:first-child{margin-top:0;}
.expl-step{display:block;margin-left:1.4em;margin-top:12px;}
.no-results{text-align:center;color:var(--muted);padding:80px 16px;display:none;}

/* --- Exam setup --- */
.exam-info-card{text-align:center;margin-bottom:64px;padding:64px 40px;background:transparent;}
.exam-info-title,.exam_info-title{
  font-family:var(--font-display);font-size:32px;line-height:1.2;letter-spacing:2px;
  text-transform:uppercase;color:var(--ink);
}
.exam-info-sub,.exam_info-sub{
  font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--muted);margin-top:12px;
}
.exam-info-stats,.exam_info-stats{display:flex;justify-content:center;gap:64px;margin-top:48px;flex-wrap:wrap;}
.exam-info-stat,.exam_info-stat{
  font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--muted);
}
.exam-info-stat b,.exam_info-stat b{
  display:block;font-family:var(--font-display);font-size:48px;line-height:1.15;
  letter-spacing:3px;color:var(--ink);margin-bottom:8px;
}
.exam-info-note,.exam_info-note{font-size:15px;color:var(--body);margin:40px auto 0;max-width:560px;}
.setup-field{margin-bottom:48px;}
.setup-label{
  font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--ink);margin-bottom:8px;
}
.setup-help{font-size:14px;color:var(--muted);margin-bottom:8px;}
.setup-input{
  width:100%;height:44px;padding:12px 0;border-radius:0;
  border:none;border-bottom:1px solid var(--hairline-strong);
  background:transparent;color:var(--ink);
  font-family:var(--font-text);font-size:16px;outline:none;
}
.setup-input:focus{border-bottom:1px solid var(--ink);outline:none;}
.setup-error{color:var(--warning);font-size:14px;margin-top:8px;min-height:20px;display:none;}
.setup-error.show{display:block;}
.preset-row{display:flex;flex-wrap:wrap;gap:12px;margin-top:20px;}
.preset-pill{
  border:1px solid var(--hairline-strong);background:transparent;color:var(--body);
  border-radius:9999px;padding:12px 24px;min-height:44px;
  font-family:var(--font-mono);font-size:12px;letter-spacing:2px;cursor:pointer;
}
.preset-pill.active{border-color:var(--ink);color:var(--ink);}
.setup-start-btn{width:100%;}

/* --- Exam taking --- */
.exam-sticky{
  position:sticky;top:0;z-index:80;margin:-72px -24px 36px;padding:20px 24px 16px;
  padding-top:calc(20px + env(safe-area-inset-top));
  background:var(--canvas);border-bottom:1px solid var(--hairline);
}
.exam-header{display:flex;align-items:center;justify-content:space-between;gap:12px;flex-wrap:wrap;padding-right:56px;}
.exam-qcount{
  font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--ink);
}
.exam-marked-flag{color:var(--warning);}
.exam-timer{
  font-family:var(--font-mono);font-variant-numeric:tabular-nums;
  font-size:14px;letter-spacing:2px;color:var(--ink);
  border:1px solid var(--hairline-strong);border-radius:9999px;padding:10px 20px;
}
.exam-timer.warn{color:var(--warning);border-color:var(--warning);}
.exam-timer.danger{color:var(--warning);border-color:var(--warning);animation:exam-timer-pulse 1s ease-in-out infinite;}
@keyframes exam-timer-pulse{0%,100%{opacity:1;}50%{opacity:.5;}}
.exam-progress-row{display:flex;align-items:center;gap:16px;margin-top:16px;padding-right:56px;}
.exam-bar{flex:1;height:1px;background:var(--hairline);}
.exam-bar-fill{height:100%;background:var(--ink);transition:width .2s ease;}
.exam-answered-label{
  flex-shrink:0;font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--muted);white-space:nowrap;
}
.exam-q-card{margin-bottom:24px;padding:40px 32px;}
.exam-mark-btn{width:100%;margin-top:16px;border-color:var(--hairline-strong);color:var(--body);}
.exam-mark-btn.on{border-color:var(--warning);color:var(--warning);}
.exam-nav-row{display:flex;gap:16px;}
.exam-nav-btn{flex:1;}
.exam-submit-btn{width:100%;margin-top:32px;}
.exam-nav-panel{margin-top:32px;padding:32px;background:transparent;}
.exam-nav-title{
  font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--muted);margin-bottom:20px;
}
.exam-nav-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(44px,1fr));gap:8px;}
.exam-nav-cell{
  position:relative;aspect-ratio:1/1;min-height:44px;border:1px solid var(--hairline);
  border-radius:0;background:transparent;color:var(--muted);
  font-family:var(--font-mono);font-size:12px;letter-spacing:1px;cursor:pointer;
  display:flex;align-items:center;justify-content:center;
}
.exam-nav-cell.answered{border-color:var(--ink);color:var(--ink);}
.exam-nav-cell.marked{border-color:var(--warning);color:var(--warning);}
.exam-nav-cell.marked::after{content:"\1F6A9";position:absolute;top:-6px;right:-2px;font-size:10px;}
.exam-nav-cell.current{outline:1px solid var(--link);outline-offset:2px;color:var(--ink);}
.exam-nav-legend{
  display:flex;flex-wrap:wrap;gap:20px;margin-top:20px;
  font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--muted);
}
.exam-nav-legend span{display:flex;align-items:center;gap:8px;}
.legend-dot{width:10px;height:10px;border:1px solid var(--hairline-strong);display:inline-block;}
.legend-dot.answered{border-color:var(--ink);background:var(--ink);}
.legend-dot.unanswered{background:transparent;}
.legend-dot.marked{border-color:var(--warning);}
.legend-dot.current{border-color:var(--link);}

/* --- Results --- */
.results-auto-note{
  font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--warning);text-align:center;margin-bottom:32px;
}
.results-auto-note.hidden{display:none;}
.results-score-card{
  text-align:center;background:var(--card);border:1px solid var(--hairline);
  border-radius:0;padding:80px 40px;margin-bottom:40px;
}
.results-fraction{
  font-family:var(--font-display);font-size:64px;line-height:1.1;
  letter-spacing:4px;color:var(--ink);
}
.results-pct{
  font-family:var(--font-mono);font-size:14px;letter-spacing:2.5px;
  color:var(--muted);margin-top:16px;
}
.results-grade{
  display:inline-block;font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;padding:10px 24px;border-radius:9999px;
  border:1px solid var(--hairline-strong);margin-top:24px;color:var(--ink);
}
.results-grade.good{border-color:var(--success);color:var(--success);}
.results-grade.pass{border-color:var(--warning);color:var(--warning);}
.results-grade.fail{border-color:var(--danger);color:var(--danger);}
.results-breakdown{display:flex;justify-content:center;gap:64px;margin-top:56px;flex-wrap:wrap;}
.results-stat{
  font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--muted);
}
.results-stat b{
  display:block;font-family:var(--font-display);font-size:32px;line-height:1.2;
  letter-spacing:2px;color:var(--ink);margin-bottom:8px;
}
.results-stat.correct b{color:var(--success);}
.results-stat.incorrect b{color:var(--danger);}
.results-actions{display:flex;flex-direction:column;align-items:center;gap:16px;}
.results-btn{min-width:min(360px,100%);}

/* --- Review --- */
.review-item{margin-bottom:16px;padding:32px;background:transparent;}
.review-item.correct{border-left:1px solid var(--success);}
.review-item.incorrect{border-left:1px solid var(--danger);}
.review-item.unanswered{border-left:1px solid var(--hairline);}
.review-q-num{
  font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--muted);margin-bottom:12px;
}
.review-q-text{font-size:18px;line-height:1.5;color:var(--body-strong);margin-bottom:20px;}
.review-row{font-size:15px;margin-bottom:8px;color:var(--body);}
.review-row .label{color:var(--muted);margin-right:4px;}
.review-tag{
  font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;margin:16px 0;
}
.review-tag.correct{color:var(--success);}
.review-tag.incorrect{color:var(--danger);}
.review-tag.unanswered{color:var(--muted);}
.review-explain{font-size:15px;color:var(--body);margin-top:8px;}

/* --- Lock screen --- */
#lock-overlay{
  position:fixed;inset:0;z-index:1000;background:var(--canvas);
  display:flex;align-items:center;justify-content:center;padding:24px;
}
#lock-overlay.unlocked{display:none;}
.lock-card{
  background:var(--card);border:1px solid var(--hairline);border-radius:0;
  padding:64px 48px;max-width:440px;width:100%;text-align:center;
}
.lock-icon{display:none;}
.lock-dept{
  font-family:var(--font-display);font-size:14px;letter-spacing:6px;
  text-transform:uppercase;color:var(--ink);
}
.lock-title{
  font-family:var(--font-display);font-size:32px;line-height:1.2;letter-spacing:2px;
  text-transform:uppercase;color:var(--ink);margin:32px 0 16px;
}
.lock-sub{font-size:15px;color:var(--body);margin-bottom:40px;}
#lock-password{
  width:100%;height:44px;padding:12px 0;border-radius:0;text-align:center;
  border:none;border-bottom:1px solid var(--hairline-strong);
  background:transparent;color:var(--ink);
  font-family:var(--font-text);font-size:16px;outline:none;
}
#lock-password::placeholder{color:var(--muted);}
#lock-password:focus{border-bottom:1px solid var(--ink);outline:none;}
#lock-submit{width:100%;margin-top:32px;}
.lock-error{color:var(--warning);font-size:14px;margin-top:16px;min-height:20px;visibility:hidden;}
.lock-error.show{visibility:visible;}

/* --- Modals --- */
#confirm-overlay,#checklist-overlay{
  position:fixed;inset:0;z-index:1200;background:rgba(0,0,0,0.85);
  display:none;align-items:center;justify-content:center;padding:24px;
}
#confirm-overlay.open,#checklist-overlay.open{display:flex;}
.confirm-card,.checklist-card{
  background:var(--card);border:1px solid var(--hairline);border-radius:0;
  padding:40px;max-width:440px;width:100%;max-height:86vh;overflow-y:auto;
}
.confirm-msg{font-size:16px;color:var(--body);margin-bottom:32px;}
.confirm-actions,.checklist-actions{display:flex;gap:16px;}
.confirm-btn{flex:1;padding:14px 16px;}
.checklist-title{
  font-family:var(--font-display);font-size:20px;line-height:1.3;letter-spacing:1px;
  text-transform:uppercase;color:var(--ink);margin-bottom:24px;
}
.checklist-row{
  display:flex;justify-content:space-between;gap:16px;font-size:15px;color:var(--body);
  padding:16px 0;border-bottom:1px solid var(--hairline);
}
.checklist-row:last-of-type{border-bottom:none;}
.checklist-row .val{color:var(--ink);}
.checklist-row.warn .val{color:var(--warning);}
.checklist-row.marked .val{color:var(--warning);}
.checklist-warning{margin-top:20px;font-size:15px;color:var(--warning);display:none;}
.checklist-warning.show{display:block;}
.checklist-actions{margin-top:32px;}

footer{
  background:var(--canvas);border-top:1px solid var(--hairline);
  text-align:center;font-family:var(--font-mono);font-size:11px;letter-spacing:2px;
  text-transform:uppercase;color:var(--muted-soft);padding:64px 24px;
}

/* --- Responsive --- */
@media (max-width:1024px){
  .mode-grid{gap:24px;}
}
@media (max-width:768px){
  header{padding:56px 20px 44px;}
  h1{font-size:28px;letter-spacing:2px;margin:28px auto 16px;}
  .sub{font-size:16px;}
  .meta{margin-top:28px;}
  .view-heading{font-size:28px;letter-spacing:2px;}
  .view-sub{margin-bottom:32px;}
  .mode-grid{grid-template-columns:1fr;gap:16px;}
  .mode-card{padding:24px 20px;}
  .mode-card-title{font-size:20px;}
  main{padding:32px 12px 56px;}
  .exam-sticky{margin:-32px -12px 24px;padding-left:12px;padding-right:12px;}
  .card,.exam-q-card,.review-item{padding:18px 14px;}
  .card{margin-bottom:16px;}
  .q-row{display:block;}
  .q-num{display:block;min-width:0;padding-top:0;margin-bottom:8px;font-size:10px;}
  .q-text{font-size:14px;line-height:1.4;}
  .exam-q-text{font-size:15px;line-height:1.4;margin-bottom:20px;}
  .options{margin-top:18px;}
  .opt,.exam-opt{font-size:14px;padding:11px 12px;min-height:44px;margin-bottom:7px;gap:10px;}
  .topic-title{font-size:24px;letter-spacing:1.5px;}
  .toc-card{gap:16px;padding:18px 0;}
  .toc-title{font-size:17px;}
  .search-wrap{margin-bottom:28px;}
  .review-q-text{font-size:16px;}
  .exam-info-card{padding:40px 20px;margin-bottom:40px;}
  .results-score-card{padding:48px 20px;}
  .results-fraction{font-size:36px;letter-spacing:2px;}
  .results-breakdown{gap:28px;margin-top:40px;}
  .exam-info-stats,.exam_info-stats{gap:32px;}
  .lock-card{padding:40px 24px;}
}
@media (max-width:480px){
  .dept{letter-spacing:4px;}
  .exam-header,.exam-progress-row{padding-right:52px;}
  .confirm-card,.checklist-card{padding:32px 24px;}
  .confirm-actions,.checklist-actions{flex-direction:column;}
}
@media (prefers-reduced-motion:reduce){
  *{transition:none !important;animation:none !important;}
}

'''

    js = '''
// --- Theme (light / dark) ---------------------------------------------------
(function(){
  const THEME_KEY = "quizTheme";
  let saved = null;
  try { saved = localStorage.getItem(THEME_KEY); } catch(e) {}
  const initial = "dark";  // Bugatti system has no light mode
  document.documentElement.setAttribute("data-theme", initial);
  window.addEventListener("DOMContentLoaded", () => {
    const btn = document.getElementById("theme-toggle");
    if (!btn) return;
    let seenToggle = false;
    try { seenToggle = localStorage.getItem("themeToggleSeen") === "1"; } catch(e) {}
    if (!seenToggle) btn.classList.add("pulse");
    btn.addEventListener("click", () => {
      const current = document.documentElement.getAttribute("data-theme") === "light" ? "light" : "dark";
      const next = current === "light" ? "dark" : "light";
      document.documentElement.setAttribute("data-theme", next);
      try { localStorage.setItem(THEME_KEY, next); } catch(e) {}
      btn.classList.remove("pulse");
      try { localStorage.setItem("themeToggleSeen", "1"); } catch(e) {}
    });
  });
})();

const TOPICS = __DATA__;
const PASSWORD_HASHES = __PW_HASHES__;

// Re-shuffle every question's A/B/C/D option order fresh on each page
// load/refresh (in addition to the one-time shuffle already baked in at
// generation time), so the correct answer doesn't sit in the same slot on
// repeat visits. Letters are reassigned in order to the shuffled text, and
// the recorded answer letter is updated to match wherever the correct text
// ends up — mirrors randomize_question_options() in the Python build step.
function shuffleArray(arr){
  for (let i = arr.length - 1; i > 0; i--){
    const j = Math.floor(Math.random() * (i + 1));
    const tmp = arr[i]; arr[i] = arr[j]; arr[j] = tmp;
  }
  return arr;
}

// Matches "option A" / "Option B" / "choice C" so any such mention inside an
// explanation can be rewritten to point at the same option's new letter
// after reshuffling. Mirrors remap_option_mentions() in the Python build
// step, which does the same thing for the one-time shuffle at generation
// time; this handles the additional reshuffle that happens on every page
// load/refresh.
const OPTION_MENTION_RE = /\\b([Oo]ption|[Cc]hoice)\\s+([A-F])\\b/g;
const LETTER_REF_RE = /\\b[A-F]\\s*(?:and|&|or)\\s*[A-F]\\b/;
const ABOVE_RE = /\\b(?:all|none) of the above\\b/i;
function remapOptionMentions(text, letterMap){
  if (!text) return text;
  return text.replace(OPTION_MENTION_RE, (m, word, letter) => {
    const upper = letter.toUpperCase();
    return `${word} ${letterMap[upper] || upper}`;
  });
}

function reshuffleQuestionOptions(item){
  const letters = ["A", "B", "C", "D", "E"];
  const correctOpt = item.options.find(o => o.letter === item.answer);
  const correctText = correctOpt ? correctOpt.text : null;
  // Pair each current letter with its text so we know exactly where every
  // option (not just the correct one) ends up after shuffling.
  const pairs = item.options.map(o => ({ letter: o.letter, text: o.text }));
  if (!pairs.some(p => LETTER_REF_RE.test(p.text))){
    shuffleArray(pairs);
    pairs.sort((a, b) => ABOVE_RE.test(a.text) - ABOVE_RE.test(b.text));
  }
  const letterMap = {};
  const newOptions = pairs.map((pair, i) => {
    letterMap[pair.letter] = letters[i];
    return { letter: letters[i], text: pair.text };
  });
  const matched = newOptions.find(o => o.text === correctText);
  item.options = newOptions;
  item.answer = matched ? matched.letter : item.answer;
  item.explanation = remapOptionMentions(item.explanation, letterMap);
}

TOPICS.forEach(topic => {
  topic.items.forEach(item => {
    if (item.type === "question") reshuffleQuestionOptions(item);
  });
});

const tocView = document.getElementById("toc-view");
const tocList = document.getElementById("toc-list");
const topicView = document.getElementById("topic-view");

// --- Shared question pool (used by Exam Mode; Read Mode continues to use
// TOPICS/tocView/topicView directly and is untouched by any of this) --------
const ALL_QUESTIONS = [];
TOPICS.forEach(topic => {
  topic.items.forEach(item => {
    if (item.type === "question"){
      ALL_QUESTIONS.push({
        text: item.text,
        options: item.options.map(o => ({ letter: o.letter, text: o.text })),
        answer: item.answer,
        explanation: item.explanation || null,
        image: item.image || null,
      });
    }
  });
});
const TOTAL_QUESTIONS = ALL_QUESTIONS.length;

// --- Generic confirm modal --------------------------------------------------
function showConfirm(message, confirmLabel, onConfirm){
  const overlay = document.getElementById("confirm-overlay");
  const msgEl = document.getElementById("confirm-msg");
  const okBtn = document.getElementById("confirm-ok-btn");
  const cancelBtn = document.getElementById("confirm-cancel-btn");
  msgEl.textContent = message;
  okBtn.textContent = confirmLabel || "Confirm";
  overlay.classList.add("open");
  function cleanup(){
    overlay.classList.remove("open");
    okBtn.removeEventListener("click", onOk);
    cancelBtn.removeEventListener("click", onCancel);
  }
  function onOk(){ cleanup(); onConfirm(); }
  function onCancel(){ cleanup(); }
  okBtn.addEventListener("click", onOk);
  cancelBtn.addEventListener("click", onCancel);
}

// --- Top-level app view state machine --------------------------------------
const APP_VIEW_IDS = ["mode-select", "exam-setup", "exam", "exam-results", "exam-review"];
let APP_STATE = "mode-select";

function hideAllAppViews(){
  APP_VIEW_IDS.forEach(id => {
    const el = document.getElementById(id + "-view");
    if (el) el.classList.add("hidden");
  });
  tocView.classList.add("hidden");
  topicView.classList.add("hidden");
}

function showAppView(name){
  APP_STATE = name;
  hideAllAppViews();
  const switchBtn = document.getElementById("mode-switch-btn");
  if (switchBtn) switchBtn.classList.toggle("hidden", name === "mode-select" || name === "exam");
  const siteHeader = document.getElementById("site-header");
  if (siteHeader) siteHeader.classList.toggle("site-header-collapsed", name === "exam" || name === "exam-review" || name === "read");
  if (name === "read"){
    route();
  } else {
    const el = document.getElementById(name + "-view");
    if (el) el.classList.remove("hidden");
  }
  window.scrollTo(0, 0);
}

function initApp(){
  // If an exam was in progress when the page was refreshed, restore it.
  if (restoreExamState()) return;
  showAppView("mode-select");
}

document.getElementById("start-read-mode-btn").addEventListener("click", () => {
  const savedIdx = getSavedReadTopic();
  if (savedIdx !== null) location.hash = "topic-" + savedIdx;
  showAppView("read");
});
document.getElementById("start-exam-mode-btn").addEventListener("click", () => {
  renderExamSetup();
  showAppView("exam-setup");
});
document.getElementById("mode-switch-btn").addEventListener("click", () => {
  showAppView("mode-select");
});

// --- Exam Mode: setup --------------------------------------------------------
let examQuestions = [];
let examQuestionIds = [];
let examAnswers = [];
let examMarked = [];
let currentExamIndex = 0;
let examDeadline = 0;
let examMinutes = 0;
let examTimerId = null;
let examTimeAlertsFired = { warn: false, danger: false };
let examCountdownBeepedSecond = null;
let examSubmitted = false;

const EXAM_COUNT_PRESETS = [10, 20, 30, 50];
const EXAM_TIME_PRESETS = [10, 15, 20, 30, 45, 60];

// --- Exam Mode: state persistence (survives an accidental refresh) ----------
function examStateKey(){ return "examState:" + QUIZ_ID; }

function saveExamState(){
  if (examSubmitted || !examQuestions.length) return;
  try {
    // FIX 1: save the TEXT of the picked option, not its letter. Options are
    // reshuffled on every page load, so letters change between loads, but the
    // option text is stable and can be mapped back to the right letter on
    // restore. Storing letters (the old v1 format) silently corrupted answers
    // after a refresh.
    const answerTexts = examQuestions.map((q, i) => {
      const letter = examAnswers[i];
      if (letter === null) return null;
      const opt = q.options.find(o => o.letter === letter);
      return opt ? opt.text : null;
    });
    localStorage.setItem(examStateKey(), JSON.stringify({
      v: 2,
      ids: examQuestionIds,
      answers: answerTexts,
      marked: examMarked,
      index: currentExamIndex,
      deadline: examDeadline,
      minutes: examMinutes,
      started: true,
    }));
  } catch(e) {}
}

function clearExamState(){
  try { localStorage.removeItem(examStateKey()); } catch(e) {}
}

function restoreExamState(){
  let raw = null;
  try { raw = localStorage.getItem(examStateKey()); } catch(e) {}
  if (!raw) return false;
  let s = null;
  try { s = JSON.parse(raw); } catch(e) { clearExamState(); return false; }
  // FIX 1: v2 states save the picked option's TEXT. Older v1 states saved
  // letters, which are meaningless after the per-load reshuffle, so they are
  // discarded rather than restored incorrectly.
  if (!s || s.v !== 2 || !Array.isArray(s.ids) || !s.ids.length || !s.started){ clearExamState(); return false; }
  if (!s.ids.every(i => Number.isInteger(i) && i >= 0 && i < TOTAL_QUESTIONS)){ clearExamState(); return false; }
  examQuestionIds = s.ids;
  examQuestions = s.ids.map(i => ALL_QUESTIONS[i]);
  examAnswers = examQuestions.map((q, i) => {
    const savedText = Array.isArray(s.answers) ? s.answers[i] : null;
    if (typeof savedText !== "string") return null;
    const opt = q.options.find(o => o.text === savedText);
    return opt ? opt.letter : null;
  });
  examMarked = Array.isArray(s.marked) && s.marked.length === examQuestions.length
    ? s.marked.map(Boolean)
    : new Array(examQuestions.length).fill(false);
  currentExamIndex = Number.isInteger(s.index) && s.index >= 0 && s.index < examQuestions.length ? s.index : 0;
  examDeadline = Number(s.deadline) || 0;
  examMinutes = Number(s.minutes) || 0;
  examSubmitted = false;
  showAppView("exam");
  renderExamQuestion();
  // The timer continues from real elapsed time; if it already ran out while the
  // page was closed, the exam is submitted immediately on restore.
  if (examDeadline - Date.now() <= 0){
    finishExam(true);
  } else {
    startExamTimer();
  }
  return true;
}

function renderExamSetup(){
  const maxLabel = document.getElementById("exam-setup-max-label");
  const countHelp = document.getElementById("exam-count-help");
  const countInput = document.getElementById("exam-count-input");
  const countError = document.getElementById("exam-count-error");
  const timeInput = document.getElementById("exam-time-input");
  const timeError = document.getElementById("exam-time-error");
  const countPresetsEl = document.getElementById("exam-count-presets");
  const timePresetsEl = document.getElementById("exam-time-presets");
  maxLabel.textContent = `${TOTAL_QUESTIONS} question${TOTAL_QUESTIONS === 1 ? "" : "s"} available in the question bank.`;
  countHelp.textContent = `Choose between 1 and ${TOTAL_QUESTIONS}.`;
  countInput.max = String(TOTAL_QUESTIONS);
  countInput.min = "1";
  countInput.placeholder = String(Math.min(20, TOTAL_QUESTIONS));
  if (Number(countInput.value) > TOTAL_QUESTIONS){
    countInput.value = "";
  }
  countError.classList.remove("show");
  timeError.classList.remove("show");

  function syncInfo(){
    const c = parseInt(countInput.value, 10);
    const t = parseInt(timeInput.value, 10);
    document.getElementById("exam-info-count").textContent =
      Number.isFinite(c) && c > 0 ? String(Math.min(c, TOTAL_QUESTIONS)) : "—";
    document.getElementById("exam-info-time").textContent =
      Number.isFinite(t) && t > 0 ? t + " min" : "—";
  }

  countPresetsEl.innerHTML = "";
  EXAM_COUNT_PRESETS.filter(n => n <= TOTAL_QUESTIONS).forEach(n => {
    const pill = document.createElement("button");
    pill.type = "button";
    pill.className = "preset-pill";
    pill.textContent = String(n);
    pill.addEventListener("click", () => { countInput.value = String(n); countError.classList.remove("show"); syncInfo(); });
    countPresetsEl.appendChild(pill);
  });
  if (TOTAL_QUESTIONS > 0){
    const allPill = document.createElement("button");
    allPill.type = "button";
    allPill.className = "preset-pill";
    allPill.textContent = "All";
    allPill.addEventListener("click", () => { countInput.value = String(TOTAL_QUESTIONS); countError.classList.remove("show"); syncInfo(); });
    countPresetsEl.appendChild(allPill);
  }

  timePresetsEl.innerHTML = "";
  EXAM_TIME_PRESETS.forEach(mins => {
    const pill = document.createElement("button");
    pill.type = "button";
    pill.className = "preset-pill";
    pill.textContent = mins + " min";
    pill.addEventListener("click", () => { timeInput.value = String(mins); timeError.classList.remove("show"); syncInfo(); });
    timePresetsEl.appendChild(pill);
  });

  countInput.oninput = syncInfo;
  timeInput.oninput = syncInfo;
  syncInfo();
}

document.getElementById("exam-setup-back-btn").addEventListener("click", () => {
  showAppView("mode-select");
});

document.getElementById("start-exam-btn").addEventListener("click", () => {
  const countInput = document.getElementById("exam-count-input");
  const countError = document.getElementById("exam-count-error");
  const timeInput = document.getElementById("exam-time-input");
  const timeError = document.getElementById("exam-time-error");
  const requestedCount = parseInt(countInput.value, 10);
  const requestedMinutes = parseInt(timeInput.value, 10);
  let ok = true;
  if (TOTAL_QUESTIONS === 0 || !Number.isFinite(requestedCount) || requestedCount < 1){
    countError.textContent = "Please enter a valid number of questions.";
    countError.classList.add("show");
    ok = false;
  } else if (requestedCount > TOTAL_QUESTIONS){
    countError.textContent = `Only ${TOTAL_QUESTIONS} question${TOTAL_QUESTIONS === 1 ? "" : "s"} available. Please choose ${TOTAL_QUESTIONS} or fewer.`;
    countError.classList.add("show");
    ok = false;
  } else {
    countError.classList.remove("show");
  }
  if (!Number.isFinite(requestedMinutes) || requestedMinutes < 1){
    timeError.textContent = "Please enter a valid time limit (at least 1 minute).";
    timeError.classList.add("show");
    ok = false;
  } else {
    timeError.classList.remove("show");
  }
  if (!ok) return;
  const qLabel = requestedCount === 1 ? "question" : "questions";
  const mLabel = requestedMinutes === 1 ? "minute" : "minutes";
  showConfirm(
    `Start exam with ${requestedCount} ${qLabel} and a ${requestedMinutes}-${mLabel} time limit?`,
    "Start Exam",
    () => startExam(requestedCount, requestedMinutes)
  );
});

function shuffledIndices(n){
  const arr = Array.from({ length: n }, (_, i) => i);
  for (let i = arr.length - 1; i > 0; i--){
    const j = Math.floor(Math.random() * (i + 1));
    [arr[i], arr[j]] = [arr[j], arr[i]];
  }
  return arr;
}

function startExam(count, minutes){
  // Fresh random draw every time: unique questions, randomized order.
  const picks = shuffledIndices(TOTAL_QUESTIONS).slice(0, count);
  examQuestionIds = picks;
  examQuestions = picks.map(i => ALL_QUESTIONS[i]);
  examAnswers = new Array(examQuestions.length).fill(null);
  examMarked = new Array(examQuestions.length).fill(false);
  currentExamIndex = 0;
  examSubmitted = false;
  examMinutes = minutes;
  examDeadline = Date.now() + minutes * 60 * 1000;
  showAppView("exam");
  renderExamQuestion();
  startExamTimer();
  saveExamState();
}

// --- Exam Mode: taking the exam --------------------------------------------
function examCounts(){
  const total = examQuestions.length;
  const answered = examAnswers.filter(a => a !== null).length;
  const marked = examMarked.filter(Boolean).length;
  return { total, answered, unanswered: total - answered, marked };
}

function updateExamProgress(){
  const { total, answered } = examCounts();
  const markedNow = examMarked[currentExamIndex];
  document.getElementById("exam-qcount-label").innerHTML =
    `Question ${currentExamIndex + 1} of ${total}` +
    (markedNow ? ` <span class="exam-marked-flag">&#128681;</span>` : "");
  document.getElementById("exam-answered-label").textContent =
    `Answered: ${answered}/${total}`;
  const pct = total ? Math.round((answered / total) * 100) : 0;
  document.getElementById("exam-bar-fill").style.width = pct + "%";
}

function renderExamNavigator(){
  const grid = document.getElementById("exam-nav-grid");
  grid.innerHTML = "";
  examQuestions.forEach((_, i) => {
    const cell = document.createElement("button");
    cell.type = "button";
    cell.className = "exam-nav-cell"
      + (examAnswers[i] !== null ? " answered" : "")
      + (examMarked[i] ? " marked" : "")
      + (i === currentExamIndex ? " current" : "");
    cell.textContent = String(i + 1);
    cell.setAttribute("aria-label", `Go to question ${i + 1}`);
    cell.addEventListener("click", () => { goToExamQuestion(i); });
    grid.appendChild(cell);
  });
}

function goToExamQuestion(index){
  if (index < 0 || index >= examQuestions.length) return;
  currentExamIndex = index;
  renderExamQuestion();
  saveExamState();
  window.scrollTo(0, 0);
}

function renderExamQuestion(){
  const q = examQuestions[currentExamIndex];
  const qTextEl = document.getElementById("exam-q-text");
  qTextEl.innerHTML =
    (q.image ? `<img class="exam-q-image" src="${q.image}" alt="Question image">` : "") + formatText(q.text);

  const optsEl = document.getElementById("exam-options");
  optsEl.innerHTML = "";
  q.options.forEach(o => {
    const div = document.createElement("div");
    div.className = "exam-opt" + (examAnswers[currentExamIndex] === o.letter ? " selected" : "");
    div.dataset.letter = o.letter;
    div.innerHTML = `<span class="letter">${o.letter}.</span><span>${formatText(o.text)}</span>`;
    div.addEventListener("click", () => {
      examAnswers[currentExamIndex] = o.letter;
      renderExamQuestion();
      saveExamState();
    });
    optsEl.appendChild(div);
  });

  const markBtn = document.getElementById("exam-mark-btn");
  const isMarked = !!examMarked[currentExamIndex];
  markBtn.classList.toggle("on", isMarked);
  markBtn.innerHTML = isMarked ? "&#128681; Unmark Review" : "&#128681; Mark for Review";

  document.getElementById("exam-prev-btn").disabled = currentExamIndex === 0;
  document.getElementById("exam-next-btn").disabled = currentExamIndex === examQuestions.length - 1;

  updateExamProgress();
  renderExamNavigator();
}

document.getElementById("exam-mark-btn").addEventListener("click", () => {
  // Marking is purely a navigation aid — it never affects the score.
  examMarked[currentExamIndex] = !examMarked[currentExamIndex];
  renderExamQuestion();
  saveExamState();
});

document.getElementById("exam-prev-btn").addEventListener("click", () => {
  goToExamQuestion(currentExamIndex - 1);
});
document.getElementById("exam-next-btn").addEventListener("click", () => {
  goToExamQuestion(currentExamIndex + 1);
});

// --- Exam Mode: pre-submission checklist -------------------------------------
const checklistOverlay = document.getElementById("checklist-overlay");

document.getElementById("exam-submit-btn").addEventListener("click", () => {
  const { total, answered, unanswered, marked } = examCounts();
  document.getElementById("checklist-total").textContent = String(total);
  document.getElementById("checklist-answered").textContent = String(answered);
  document.getElementById("checklist-unanswered").textContent = String(unanswered);
  document.getElementById("checklist-marked").textContent = String(marked);
  document.getElementById("checklist-unanswered-row").classList.toggle("warn", unanswered > 0);
  const warn = document.getElementById("checklist-warning");
  if (unanswered > 0){
    warn.textContent = `You have ${unanswered} unanswered question${unanswered === 1 ? "" : "s"}.`;
    warn.classList.add("show");
  } else {
    warn.textContent = "";
    warn.classList.remove("show");
  }
  checklistOverlay.classList.add("open");
});

document.getElementById("checklist-cancel-btn").addEventListener("click", () => {
  checklistOverlay.classList.remove("open");
});
document.getElementById("checklist-submit-btn").addEventListener("click", () => {
  checklistOverlay.classList.remove("open");
  finishExam(false);
});

function formatClock(totalSeconds){
  const s = Math.max(0, totalSeconds);
  const m = Math.floor(s / 60);
  const sec = s % 60;
  return String(m).padStart(2, "0") + ":" + String(sec).padStart(2, "0");
}

let soundOn = true;
try { soundOn = localStorage.getItem("quizSound") !== "off"; } catch(e) {}

function playAnswerSound(isCorrect){
  if (!soundOn) return;
  try {
    const Ctx = window.AudioContext || window.webkitAudioContext;
    if (!Ctx) return;
    const ctx = new Ctx();
    // Correct: two rising notes. Incorrect: one low descending tone.
    const notes = isCorrect
      ? [{freq: 880, at: 0, dur: 0.12}, {freq: 1318.5, at: 0.09, dur: 0.18}]
      : [{freq: 220, at: 0, dur: 0.16}, {freq: 146.8, at: 0.13, dur: 0.22}];
    notes.forEach(n => {
      const osc = ctx.createOscillator();
      const gain = ctx.createGain();
      const start = ctx.currentTime + n.at;
      osc.type = isCorrect ? "sine" : "triangle";
      osc.frequency.value = n.freq;
      gain.gain.setValueAtTime(0.0001, start);
      gain.gain.exponentialRampToValueAtTime(0.12, start + 0.015);
      gain.gain.exponentialRampToValueAtTime(0.0001, start + n.dur);
      osc.connect(gain).connect(ctx.destination);
      osc.start(start);
      osc.stop(start + n.dur + 0.05);
    });
    setTimeout(() => { try { ctx.close(); } catch(e) {} }, 600);
  } catch(e) {}
}

(function initSoundToggle(){
  const btn = document.getElementById("sound-toggle");
  if (!btn) return;
  function paint(){
    btn.innerHTML = soundOn ? "&#128266;" : "&#128263;";
    btn.setAttribute("aria-pressed", soundOn ? "true" : "false");
  }
  paint();
  btn.addEventListener("click", () => {
    soundOn = !soundOn;
    try { localStorage.setItem("quizSound", soundOn ? "on" : "off"); } catch(e) {}
    paint();
    if (soundOn) playAnswerSound(true);
  });
})();

function playAlertBeep(){
  try {
    const Ctx = window.AudioContext || window.webkitAudioContext;
    if (!Ctx) return;
    const ctx = new Ctx();
    const osc = ctx.createOscillator();
    const gain = ctx.createGain();
    osc.type = "sine";
    osc.frequency.value = 880;
    gain.gain.setValueAtTime(0.0001, ctx.currentTime);
    gain.gain.exponentialRampToValueAtTime(0.18, ctx.currentTime + 0.01);
    gain.gain.exponentialRampToValueAtTime(0.0001, ctx.currentTime + 0.35);
    osc.connect(gain).connect(ctx.destination);
    osc.start();
    osc.stop(ctx.currentTime + 0.4);
    osc.onended = () => ctx.close();
  } catch(e) {}
}

function playCountdownBeep(secondsLeft){
  try {
    const Ctx = window.AudioContext || window.webkitAudioContext;
    if (!Ctx) return;
    const ctx = new Ctx();
    const osc = ctx.createOscillator();
    const gain = ctx.createGain();
    // Gets louder and higher-pitched the closer secondsLeft gets to 0.
    const progress = (15 - secondsLeft) / 15; // 0 at 15s left, 1 at 0s left
    const peakVolume = 0.35 + progress * 0.6; // 0.35 -> 0.95
    const freq = 700 + progress * 500;        // 700Hz -> 1200Hz
    osc.type = "square";
    osc.frequency.value = freq;
    gain.gain.setValueAtTime(0.0001, ctx.currentTime);
    gain.gain.exponentialRampToValueAtTime(peakVolume, ctx.currentTime + 0.02);
    gain.gain.exponentialRampToValueAtTime(0.0001, ctx.currentTime + 0.25);
    osc.connect(gain).connect(ctx.destination);
    osc.start();
    osc.stop(ctx.currentTime + 0.3);
    osc.onended = () => ctx.close();
  } catch(e) {}
}

function fireTimeAlert(){
  if (navigator.vibrate) { try { navigator.vibrate([120, 60, 120]); } catch(e) {} }
  playAlertBeep();
}

function startExamTimer(){
  const timerEl = document.getElementById("exam-timer");
  if (examTimerId) clearInterval(examTimerId);
  examTimeAlertsFired = { warn: false, danger: false };
  examCountdownBeepedSecond = null;

  function tick(){
    const remainingMs = examDeadline - Date.now();
    const remainingSeconds = Math.ceil(remainingMs / 1000);
    timerEl.innerHTML = "&#9201; " + formatClock(remainingSeconds);
    const isWarn = remainingSeconds <= 300 && remainingSeconds > 60;
    const isDanger = remainingSeconds <= 60 && remainingSeconds > 0;
    timerEl.classList.toggle("warn", isWarn);
    timerEl.classList.toggle("danger", remainingSeconds <= 60);
    if (isWarn && !examTimeAlertsFired.warn){
      examTimeAlertsFired.warn = true;
      fireTimeAlert();
    }
    if (isDanger && !examTimeAlertsFired.danger){
      examTimeAlertsFired.danger = true;
      fireTimeAlert();
    }
    if (remainingSeconds <= 15 && remainingSeconds >= 0 && examCountdownBeepedSecond !== remainingSeconds){
      examCountdownBeepedSecond = remainingSeconds;
      playCountdownBeep(remainingSeconds);
      if (navigator.vibrate) { try { navigator.vibrate(80); } catch(e) {} }
    }
    if (remainingMs <= 0){
      clearInterval(examTimerId);
      examTimerId = null;
      finishExam(true);
    }
  }

  tick();
  examTimerId = setInterval(tick, 1000);
}

function finishExam(autoSubmitted){
  if (examSubmitted) return;
  examSubmitted = true;
  if (examTimerId){ clearInterval(examTimerId); examTimerId = null; }
  checklistOverlay.classList.remove("open");
  clearExamState();
  renderExamResults();
  showAppView("exam-results");
  const note = document.getElementById("results-auto-note");
  if (note) note.classList.toggle("hidden", !autoSubmitted);
}

// Keep the saved snapshot current if the page is hidden or unloaded.
window.addEventListener("beforeunload", saveExamState);
document.addEventListener("visibilitychange", () => {
  if (document.visibilityState === "hidden") saveExamState();
});

// --- Exam Mode: results ------------------------------------------------------
function scoreExam(){
  let correct = 0, incorrect = 0, unanswered = 0;
  examQuestions.forEach((q, i) => {
    const a = examAnswers[i];
    if (a === null) unanswered++;
    else if (a === q.answer) correct++;
    else incorrect++;
  });
  return { correct, incorrect, unanswered, total: examQuestions.length };
}

// Score-percentage thresholds for the Good/Pass/Fail badge shown on the
// results screen. Easy to tweak if a different grading scale is wanted.
const GRADE_GOOD_MIN = 70;
const GRADE_PASS_MIN = 50;

function renderExamResults(){
  const { correct, incorrect, unanswered, total } = scoreExam();
  const pct = total ? Math.round((correct / total) * 100) : 0;
  document.getElementById("results-fraction").textContent = `${correct} / ${total}`;
  document.getElementById("results-pct").textContent = pct + "%";
  document.getElementById("results-correct").textContent = String(correct);
  document.getElementById("results-incorrect").textContent = String(incorrect);
  document.getElementById("results-unanswered").textContent = String(unanswered);
  const gradeEl = document.getElementById("results-grade");
  const grade = pct >= GRADE_GOOD_MIN ? "good" : pct >= GRADE_PASS_MIN ? "pass" : "fail";
  const gradeLabel = pct >= GRADE_GOOD_MIN ? "Excellent" : pct >= GRADE_PASS_MIN ? "Pass" : "Fail";
  gradeEl.className = "results-grade " + grade;
  gradeEl.textContent = gradeLabel + " \\u2014 " + pct + "%";
}

document.getElementById("review-answers-btn").addEventListener("click", () => {
  renderExamReview();
  showAppView("exam-review");
});
document.getElementById("take-another-exam-btn").addEventListener("click", () => {
  renderExamSetup();
  showAppView("exam-setup");
});
document.getElementById("results-back-to-mode-btn").addEventListener("click", () => {
  showAppView("mode-select");
});
document.getElementById("review-back-btn").addEventListener("click", () => {
  showAppView("exam-results");
});

// --- Exam Mode: review --------------------------------------------------------
function renderExamReview(){
  const list = document.getElementById("review-list");
  list.innerHTML = "";
  examQuestions.forEach((q, i) => {
    const userLetter = examAnswers[i];
    const isCorrect = userLetter !== null && userLetter === q.answer;
    const status = userLetter === null ? "unanswered" : (isCorrect ? "correct" : "incorrect");
    const userOpt = q.options.find(o => o.letter === userLetter);
    const correctOpt = q.options.find(o => o.letter === q.answer);
    const item = document.createElement("div");
    item.className = "review-item " + status;
    item.innerHTML = `
      <div class="review-q-num">Question ${i + 1}</div>
      <div class="review-q-text">
        ${q.image ? `<img class="review-q-image" src="${q.image}" alt="Question image">` : ""}
        ${formatText(q.text)}
      </div>
      <div class="review-row"><span class="label">Your answer:</span> ${
        // FIX 3: Guard against userOpt being undefined
        (userLetter && userOpt) ? escapeHtml(userLetter + ". ") + formatText(userOpt.text) : "Not answered"
      }</div>
      <div class="review-row"><span class="label">Correct answer:</span> ${escapeHtml(q.answer + ". ") + formatText(correctOpt ? correctOpt.text : "")}</div>
      <div class="review-tag ${status}">${status === "correct" ? "&#10003; Correct" : status === "incorrect" ? "&#10007; Incorrect" : "Not answered"}</div>
      ${q.explanation ? `<div class="review-explain">${formatExplanation(q.explanation)}</div>` : ""}
    `;
    list.appendChild(item);
  });
}

function escapeHtml(s){
  const div = document.createElement("div");
  div.textContent = s;
  return div.innerHTML;
}

function formatText(raw){
  return escapeHtml(raw == null ? "" : String(raw));
}

// One <div> per explanation line, HTML-escaped.
function formatExplanation(raw){
  if (!raw) return "";
  const lines = String(raw).split(/\\r?\\n/).map(l => l.trim()).filter(Boolean);
  return lines.map(l => '<div class="expl-line">' + escapeHtml(l) + '</div>').join("");
}

function topicProgress(topic){
  const qs = topic.items.filter(it => it.type === "question");
  const answered = qs.filter(q => q.picked !== null).length;
  return { answered, total: qs.length };
}

// --- Table of contents ----------------------------------------------------
function renderToc(){
  tocList.innerHTML = "";
  TOPICS.forEach((topic, idx) => {
    const { answered, total } = topicProgress(topic);
    const done = total > 0 && answered === total;
    const pct = total ? Math.round((answered / total) * 100) : 0;
    const card = document.createElement("button");
    card.type = "button";
    card.className = "toc-card" + (done ? " done" : "");
    card.innerHTML = `
      <div class="toc-num">${done ? "&#10003;" : String(idx + 1).padStart(2, "0")}</div>
      <div class="toc-body">
        <div class="toc-title">${escapeHtml(topic.title)}</div>
        ${topic.subtitle ? `<div class="toc-subtitle">${escapeHtml(topic.subtitle)}</div>` : ""}
        <div class="toc-progress-row">
          <div class="toc-bar"><div class="toc-bar-fill" style="width:${pct}%"></div></div>
          <div class="toc-count">${answered}/${total} answered</div>
        </div>
      </div>
      <div class="toc-chevron">&#8250;</div>
    `;
    card.addEventListener("click", () => { location.hash = "topic-" + idx; });
    tocList.appendChild(card);
  });
}

// --- Single-topic view ------------------------------------------------------
function renderTopic(idx){
  const topic = TOPICS[idx];
  if (!topic) { location.hash = ""; return; }
  const { answered, total } = topicProgress(topic);

  topicView.innerHTML = `
    <div class="back-row">
      <button type="button" class="back-btn" id="back-btn">&#8592; All topics</button>
    </div>
    <div class="topic-header">
      <div class="topic-title">${escapeHtml(topic.title)}</div>
      ${topic.subtitle ? `<div class="topic-subtitle">${escapeHtml(topic.subtitle)}</div>` : ""}
    </div>
    <div class="topic-meta" id="topic-meta">${total} questions &nbsp;&bull;&nbsp; ${answered}/${total} answered</div>
    <div class="search-wrap">
      <span class="search-icon">&#128269;</span>
      <input id="search" type="text" placeholder="Search within this topic…" autocomplete="off">
    </div>
    <div id="question-list"></div>
    <div id="no-results" class="no-results">No questions match your search.</div>
  `;

  document.getElementById("back-btn").addEventListener("click", () => { location.hash = ""; });

  const list = document.getElementById("question-list");
  const meta = document.getElementById("topic-meta");
  const searchInput = document.getElementById("search");
  const noResults = document.getElementById("no-results");

  function refreshMeta(){
    const p = topicProgress(topic);
    meta.textContent = `${p.total} questions \\u2022 ${p.answered}/${p.total} answered`;
  }

  topic.items.forEach(item => {
    if (item.type === "subsection"){
      const label = document.createElement("div");
      label.className = "subsection-title";
      label.textContent = item.text;
      list.appendChild(label);
      return;
    }
    const q = item;
    const card = document.createElement("div");
    card.className = "card" + (q.picked !== null ? " answered" : "");
    card.dataset.search = (q.text + " " + q.options.map(o=>o.text).join(" ")).toLowerCase();
    const optsHtml = q.options.map(o =>
      `<div class="opt" data-letter="${o.letter}"><span class="letter">${o.letter}.</span><span>${formatText(o.text)}</span></div>`
    ).join("");
    card.innerHTML = `
      <div class="q-row">
        <div class="q-num">${q.n}</div>
        <div class="q-text">
          ${q.image ? `<img class="q-image" src="${q.image}" alt="Question image">` : ""}
          ${formatText(q.text)}
        </div>
      </div>
      <div class="options">${optsHtml}</div>
      <div class="feedback"></div>
      <div class="explain"></div>
    `;

    const feedback = card.querySelector(".feedback");
    const explain = card.querySelector(".explain");

    function paintAnswered(){
      const picked = q.picked;
      const isCorrect = picked === q.answer;
      const pickedEl = card.querySelector(`.opt[data-letter="${picked}"]`);
      if (pickedEl) pickedEl.classList.add(isCorrect ? "pick-correct" : "pick-wrong");
      if (!isCorrect){
        const correctEl = card.querySelector(`.opt[data-letter="${q.answer}"]`);
        if (correctEl) correctEl.classList.add("reveal-correct");
      }
      feedback.textContent = isCorrect ? "Correct!" : `Incorrect — correct answer is ${q.answer}.`;
      feedback.classList.add("show", isCorrect ? "correct" : "wrong");
      if (q.explanation){
        explain.innerHTML = formatExplanation(q.explanation);
        explain.classList.add("show");
      }
    }

    if (q.picked !== null) paintAnswered();

    card.querySelectorAll(".opt").forEach(optEl => {
      optEl.addEventListener("click", () => {
        if (card.classList.contains("answered")) return;
        card.classList.add("answered");
        q.picked = optEl.dataset.letter;
        paintAnswered();
        playAnswerSound(q.picked === q.answer);
        refreshMeta();
      });
    });

    list.appendChild(card);
  });

  function applyFilter(){
    const term = searchInput.value.trim().toLowerCase();
    const cards = list.querySelectorAll(".card");
    const labels = list.querySelectorAll(".subsection-title");
    let anyVisible = false;
    cards.forEach(card => {
      const match = !term || card.dataset.search.includes(term);
      card.classList.toggle("hidden", !match);
      if (match) anyVisible = true;
    });
    labels.forEach(label => {
      let el = label.nextElementSibling;
      let show = false;
      while (el && !el.classList.contains("subsection-title")){
        if (el.classList.contains("card") && !el.classList.contains("hidden")){ show = true; break; }
        el = el.nextElementSibling;
      }
      label.style.display = show ? "" : "none";
    });
    noResults.style.display = anyVisible ? "none" : "block";
  }
  searchInput.addEventListener("input", applyFilter);
}

// --- View switching / routing ----------------------------------------------
function readStateKey(){ return "readState:" + QUIZ_ID; }
function saveReadTopic(idx){
  try { localStorage.setItem(readStateKey(), String(idx)); } catch(e) {}
}
function getSavedReadTopic(){
  let raw = null;
  try { raw = localStorage.getItem(readStateKey()); } catch(e) {}
  const idx = raw === null ? NaN : parseInt(raw, 10);
  return (Number.isInteger(idx) && TOPICS[idx]) ? idx : null;
}

function showToc(){
  renderToc();
  tocView.classList.remove("hidden");
  topicView.classList.add("hidden");
  window.scrollTo(0, 0);
}

function showTopic(idx){
  renderTopic(idx);
  tocView.classList.add("hidden");
  topicView.classList.remove("hidden");
  window.scrollTo(0, 0);
  saveReadTopic(idx);
}

function route(){
  if (APP_STATE !== "read") return;
  const hash = location.hash.replace(/^#/, "");
  const m = hash.match(/^topic-(\\d+)$/);
  if (m && TOPICS[Number(m[1])]) {
    showTopic(Number(m[1]));
  } else {
    showToc();
  }
}
window.addEventListener("hashchange", route);

// --- Lock screen handling -----------------------------------------------
const QUIZ_ID = "__QUIZ_ID__";

// Pure-JS SHA-256 fallback: Web Crypto's crypto.subtle only works in a
// "secure context" (https:// or localhost). Opening the generated HTML
// file directly (double-click, file://) is NOT a secure context in every
// browser, so crypto.subtle can be silently missing/undefined there —
// which made the password screen fail with no visible error. This
// fallback computes an identical SHA-256 hex digest without crypto.subtle,
// so the lock screen works no matter how the file is opened.
function sha256Sync(str){
  function rightRotate(v, a){ return (v>>>a) | (v<<(32-a)); }
  const maxWord = Math.pow(2, 32);
  let i, j, result = "";
  const words = [];
  const asciiBitLength = str.length * 8;
  let hash = [], k = [];
  let primeCounter = 0;
  const isComposite = {};
  for (let candidate = 2; primeCounter < 64; candidate++){
    if (!isComposite[candidate]){
      for (i = 0; i < 313; i += candidate) isComposite[i] = candidate;
      hash[primeCounter] = (Math.pow(candidate, 0.5) * maxWord) | 0;
      k[primeCounter++] = (Math.pow(candidate, 1/3) * maxWord) | 0;
    }
  }
  str += "\\x80";
  while (str.length % 64 - 56) str += "\\x00";
  for (i = 0; i < str.length; i++){
    j = str.charCodeAt(i);
    if (j >> 8) return "";
    words[i >> 2] |= j << ((3 - i) % 4) * 8;
  }
  words[words.length] = ((asciiBitLength / maxWord) | 0);
  words[words.length] = asciiBitLength;
  for (j = 0; j < words.length;){
    const w = words.slice(j, j += 16);
    const oldHash = hash;
    hash = hash.slice(0, 8);
    for (i = 0; i < 64; i++){
      const w15 = w[i - 15], w2 = w[i - 2];
      const a = hash[0], e = hash[4];
      const temp1 = hash[7]
        + (rightRotate(e, 6) ^ rightRotate(e, 11) ^ rightRotate(e, 25))
        + ((e & hash[5]) ^ ((~e) & hash[6]))
        + k[i]
        + (w[i] = (i < 16) ? w[i] : (
            w[i - 16]
            + (rightRotate(w15, 7) ^ rightRotate(w15, 18) ^ (w15 >>> 3))
            + w[i - 7]
            + (rightRotate(w2, 17) ^ rightRotate(w2, 19) ^ (w2 >>> 10))
          ) | 0);
      const temp2 = (rightRotate(a, 2) ^ rightRotate(a, 13) ^ rightRotate(a, 22))
        + ((a & hash[1]) ^ (a & hash[2]) ^ (hash[1] & hash[2]));
      hash = [(temp1 + temp2) | 0].concat(hash);
      hash[4] = (hash[4] + temp1) | 0;
    }
    for (i = 0; i < 8; i++) hash[i] = (hash[i] + oldHash[i]) | 0;
  }
  for (i = 0; i < 8; i++){
    for (j = 3; j + 1; j--){
      const b = (hash[i] >> (j * 8)) & 255;
      result += ((b < 16) ? "0" : "") + b.toString(16);
    }
  }
  return result;
}

async function sha256Hex(text){
  if (window.crypto && window.crypto.subtle && window.crypto.subtle.digest){
    try {
      const enc = new TextEncoder().encode(text);
      const buf = await crypto.subtle.digest("SHA-256", enc);
      return Array.from(new Uint8Array(buf)).map(b => b.toString(16).padStart(2, "0")).join("");
    } catch(e) {
      // Fall through to the pure-JS fallback below.
    }
  }
  const utf8Bytes = unescape(encodeURIComponent(text));
  return sha256Sync(utf8Bytes);
}

function initLock(){
  const overlay = document.getElementById("lock-overlay");
  const input = document.getElementById("lock-password");
  const submit = document.getElementById("lock-submit");
  const error = document.getElementById("lock-error");

  function showError(msg){
    error.textContent = msg;
    error.classList.add("show");
    input.value = "";
    input.focus();
  }

  function unlock(){
    overlay.classList.add("unlocked");
    try { sessionStorage.setItem("quizUnlocked:" + QUIZ_ID, "1"); } catch(e) {}
    initApp();
  }

  async function tryUnlockLocal(){
    try {
      const hash = await sha256Hex(input.value.trim());
      if (PASSWORD_HASHES.includes(hash)){
        unlock();
      } else {
        showError("Not recognized — try again.");
      }
    } catch(e){
      showError("Something went wrong checking the password — try again.");
    }
  }
  const tryUnlock = tryUnlockLocal;

  submit.addEventListener("click", tryUnlock);
  input.addEventListener("keydown", e => { if (e.key === "Enter") tryUnlock(); });

  let alreadyUnlocked = false;
  try { alreadyUnlocked = sessionStorage.getItem("quizUnlocked:" + QUIZ_ID) === "1"; } catch(e) {}
  if (alreadyUnlocked){
    overlay.classList.add("unlocked");
    initApp();
  } else {
    input.focus();
  }
}

if (PASSWORD_HASHES.length){
  initLock();
} else {
  initApp();
}

'''.replace("__DATA__", data_json).replace("__PW_HASHES__", json.dumps(password_hashes)) \
  .replace("__QUIZ_ID__", quiz_id)

    lock_html = ""
    if has_lock:
        multi_person = len(password_hashes) > 1
        lock_sub = ("Enter your registration number to access this quiz."
                    if multi_person else
                    "Enter the password to access this quiz.")
        lock_placeholder = "Reg. number" if multi_person else "Password"
        input_type = "text" if multi_person else "password"
        lock_html = f'''
<div id="lock-overlay">
  <div class="lock-card">
    <div class="lock-icon">&#128274;</div>
    <div class="lock-dept">{esc(dept)}</div>
    <div class="lock-title">{esc(book_title)}</div>
    <div class="lock-sub">{esc(lock_sub)}</div>
    <input id="lock-password" type="{input_type}" inputmode="text" placeholder="{esc(lock_placeholder)}" autocomplete="off">
    <button id="lock-submit" type="button">Unlock</button>
    <div id="lock-error" class="lock-error">Not recognized — try again.</div>
  </div>
</div>
'''

    return f'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(book_title)} — Revision Quiz</title>
<style>{css}</style>
</head>
<body>
<button id="theme-toggle" class="theme-toggle" type="button" aria-label="Toggle dark / light mode">
  <svg class="icon-sun" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round">
    <circle cx="12" cy="12" r="4.5"/>
    <path d="M12 2.5v2.4M12 19.1v2.4M4.6 4.6l1.7 1.7M17.7 17.7l1.7 1.7M2.5 12h2.4M19.1 12h2.4M4.6 19.4l1.7-1.7M17.7 6.3l1.7-1.7"/>
  </svg>
  <svg class="icon-moon" viewBox="0 0 24 24" fill="currentColor">
    <path d="M20.4 14.9c-1 .3-2 .5-3 .5-5 0-9-4-9-9 0-1 .2-2 .5-3-3.6 1-6.2 4.3-6.2 8.2 0 4.7 3.8 8.5 8.5 8.5 3.9 0 7.2-2.6 8.2-6.2z"/>
  </svg>
</button>
{lock_html}
<header id="site-header">
  <div class="dept">{esc(dept)}</div>
  <h1 id="site-h1">{esc(book_title)}</h1>
  <div class="sub">{esc(book_sub)}</div>
  <div class="meta">{total_q} questions &nbsp;&bull;&nbsp; {len(parts)} topics &nbsp;&bull;&nbsp; pick a topic to begin</div>
</header>
<button id="mode-switch-btn" class="mode-switch-btn hidden" type="button" aria-label="Switch mode">&#8644;</button>
<button id="sound-toggle" class="sound-toggle" type="button" aria-label="Toggle answer sounds" aria-pressed="true">&#128266;</button>
<main>
  <div id="mode-select-view" class="app-view hidden">
    <div class="view-heading">Choose a mode</div>
    <div class="view-sub">Pick how you'd like to use this quiz.</div>
    <div class="mode-grid">
      <div class="mode-card">
        <div class="mode-card-icon">&#128214;</div>
        <div class="mode-card-title">Read Mode</div>
        <div class="mode-card-desc">Study the questions, answers, and explanations at your own pace.</div>
        <button id="start-read-mode-btn" class="mode-card-btn" type="button">Start Read Mode</button>
      </div>
      <div class="mode-card">
        <div class="mode-card-icon">&#128221;</div>
        <div class="mode-card-title">Exam Mode</div>
        <div class="mode-card-desc">Test yourself without seeing the correct answers until you submit.</div>
        <button id="start-exam-mode-btn" class="mode-card-btn" type="button">Start Exam Mode</button>
      </div>
    </div>
  </div>

  <div id="exam-setup-view" class="app-view hidden">
    <div class="back-row"><button type="button" class="back-btn" id="exam-setup-back-btn">&#8592; Mode Selection</button></div>
    <div class="view-heading">Exam Information</div>
    <div class="view-sub" id="exam-setup-max-label"></div>
    <div class="exam-info-card">
      <div class="exam_info-title">{esc(book_title)}</div>
      <div class="exam_info-sub">Practice Examination</div>
      <div class="exam_info-stats">
        <div class="exam_info-stat"><b id="exam-info-count">0</b>Questions</div>
        <div class="exam_info-stat"><b id="exam-info-time">0 min</b>Time limit</div>
      </div>
      <div class="exam_info-note">
        Answers stay hidden until you submit. You can mark questions for review,
        jump between questions, and the countdown starts only when you press START EXAM.
      </div>
    </div>
    <div class="setup-field">
      <div class="setup-label">Number of questions</div>
      <div class="setup-help" id="exam-count-help"></div>
      <input id="exam-count-input" class="setup-input" type="number" min="1" step="1" inputmode="numeric" placeholder="e.g. 20">
      <div class="preset-row" id="exam-count-presets"></div>
      <div class="setup-error" id="exam-count-error"></div>
    </div>
    <div class="setup-field">
      <div class="setup-label">Time limit (minutes)</div>
      <div class="setup-help">Choose how long you'll have to complete the exam.</div>
      <input id="exam-time-input" class="setup-input" type="number" min="1" step="1" inputmode="numeric" placeholder="e.g. 20">
      <div class="preset-row" id="exam-time-presets"></div>
      <div class="setup-error" id="exam-time-error"></div>
    </div>
    <button id="start-exam-btn" class="setup-start-btn" type="button">START EXAM</button>
  </div>

  <div id="exam-view" class="app-view hidden">
    <div class="exam-sticky">
      <div class="exam-header">
        <div class="exam-qcount" id="exam-qcount-label">Question 1 of 1</div>
        <div class="exam-timer" id="exam-timer">&#9201; 00:00</div>
      </div>
      <div class="exam-progress-row">
        <div class="exam-bar"><div class="exam-bar-fill" id="exam-bar-fill" style="width:0%"></div></div>
        <div class="exam-answered-label" id="exam-answered-label">Answered: 0/0</div>
      </div>
    </div>
    <div class="exam-q-card">
      <div class="exam-q-text" id="exam-q-text"></div>
      <div id="exam-options"></div>
      <button id="exam-mark-btn" class="exam-mark-btn" type="button">&#128681; Mark for Review</button>
    </div>
    <div class="exam-nav-row">
      <button id="exam-prev-btn" class="exam-nav-btn" type="button">Previous</button>
      <button id="exam-next-btn" class="exam-nav-btn" type="button">Next</button>
    </div>
    <div class="exam-nav-panel">
      <div class="exam-nav-title">Question Navigator</div>
      <div class="exam-nav-grid" id="exam-nav-grid"></div>
      <div class="exam-nav-legend">
        <span><i class="legend-dot current"></i>Current</span>
        <span><i class="legend-dot answered"></i>Answered</span>
        <span><i class="legend-dot unanswered"></i>Unanswered</span>
        <span><i class="legend-dot marked"></i>Marked</span>
      </div>
    </div>
    <button id="exam-submit-btn" class="exam-submit-btn" type="button">SUBMIT EXAM</button>
  </div>

  <div id="exam-results-view" class="app-view hidden">
    <div class="view-heading">Exam Completed</div>
    <div class="results-auto-note hidden" id="results-auto-note">&#9201; Time expired &mdash; your exam was submitted automatically.</div>
    <div class="results-score-card">
      <div class="results-fraction" id="results-fraction">0 / 0</div>
      <div class="results-pct" id="results-pct">0%</div>
      <div class="results-grade" id="results-grade">Good</div>
      <div class="results-breakdown">
        <div class="results-stat correct"><b id="results-correct">0</b>Correct</div>
        <div class="results-stat incorrect"><b id="results-incorrect">0</b>Incorrect</div>
        <div class="results-stat"><b id="results-unanswered">0</b>Unanswered</div>
      </div>
    </div>
    <div class="results-actions">
      <button id="review-answers-btn" class="results-btn primary" type="button">Review Answers</button>
      <button id="take-another-exam-btn" class="results-btn secondary" type="button">Take Another Exam</button>
      <button id="results-back-to-mode-btn" class="results-btn secondary" type="button">Back to Mode Selection</button>
    </div>
  </div>

  <div id="exam-review-view" class="app-view hidden">
    <div class="back-row"><button type="button" class="back-btn" id="review-back-btn">&#8592; Back to Results</button></div>
    <div class="view-heading">Review Answers</div>
    <div id="review-list"></div>
  </div>

  <div id="toc-view" class="app-view hidden">
    <div class="view-heading">Choose a Topic</div>
    <div class="view-sub">Pick a topic to work through its questions at your own pace.</div>
    <div id="toc-list" class="toc-list"></div>
  </div>

  <div id="topic-view" class="hidden"></div>
</main>
<div id="confirm-overlay">
  <div class="confirm-card">
    <div class="confirm-msg" id="confirm-msg"></div>
    <div class="confirm-actions">
      <button class="confirm-btn cancel" id="confirm-cancel-btn" type="button">Cancel</button>
      <button class="confirm-btn confirm" id="confirm-ok-btn" type="button">Submit Exam</button>
    </div>
  </div>
</div>
<div id="checklist-overlay">
  <div class="checklist-card">
    <div class="checklist-title">Before you submit</div>
    <div class="checklist-row"><span>Total questions</span><span class="val" id="checklist-total">0</span></div>
    <div class="checklist-row"><span>Answered</span><span class="val" id="checklist-answered">0</span></div>
    <div class="checklist-row" id="checklist-unanswered-row"><span>Unanswered</span><span class="val" id="checklist-unanswered">0</span></div>
    <div class="checklist-row marked"><span>Marked for review</span><span class="val" id="checklist-marked">0</span></div>
    <div class="checklist-warning" id="checklist-warning"></div>
    <div class="checklist-actions">
      <button class="confirm-btn cancel" id="checklist-cancel-btn" type="button">Cancel</button>
      <button class="confirm-btn confirm" id="checklist-submit-btn" type="button">Submit Exam</button>
    </div>
  </div>
</div>
<footer>{esc(footer_text)}</footer>
<script>{js}</script>
</body>
</html>'''


# ----------------------------------------------------------------------------
# 4. MAIN
# ----------------------------------------------------------------------------

EXAMPLE_INPUT = r'''TOPIC 1: ANATOMY & PHYSIOLOGY

1. Which organ pumps blood around the body?
A. Lung
B. Kidney
C. Heart
D. Liver
E. Spleen
Answer: C
Explanation: The heart is a muscular pump that circulates blood through the blood vessels.

2. Which chamber of the heart pumps oxygenated blood to the whole body?
A. Right atrium
B. Right ventricle
C. Left atrium
D. Left ventricle
E. Coronary sinus
Answer: D
Explanation: The left ventricle has the thickest muscular wall and pushes blood into the aorta.

TOPIC 2: PHARMACOLOGY

3. Which drug is the antidote for opioid overdose?
A. Flumazenil
B. Naloxone
C. Protamine
D. Atropine
E. Vitamin K
Answer: B
Explanation: Naloxone blocks opioid receptors and reverses respiratory depression.
'''


def write_example_file():
    path = Path("example_input.txt")
    path.write_text(EXAMPLE_INPUT, encoding="utf-8")
    print(f"Created {path.name} — a small sample question file.\n")
    print("To build a quiz from it, run:\n")
    print('  python3 mcq_to_html.py example_input.txt example_quiz.html --book-title "My First Quiz"\n')
    print("Then open example_quiz.html in a browser. When you're ready, put your own")
    print("questions in a new .txt file (same format) and run the same command with")
    print("your own file names.")


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("input_txt", nargs="?", default=None,
                    help="Path to the source MCQ .txt file")
    ap.add_argument("output_file", nargs="?", default=None,
                    help="Path to write the output .html file (the interactive offline quiz).")
    ap.add_argument("--example", action="store_true",
                    help="Write a small example_input.txt showing exactly what the question "
                         "file should look like, print the next commands, and exit.")
    ap.add_argument("--book-title", default="MCQ COMPENDIUM",
                    help="Bold subject/book title shown in the quiz header")
    ap.add_argument("--book-sub", default="Complete Multiple-Choice Question Compendium — With Answers",
                    help="Italic/secondary subtitle under the book title")
    ap.add_argument("--footer", default="DEPARTMENT OF NURSING MCQ COMPENDIUM",
                    help="Text repeated in the footer")
    ap.add_argument("--seed", type=int, default=None,
                    help="Optional random seed, for reproducible option shuffling (mainly for testing)")
    ap.add_argument("--password", action="append", default=None,
                    help="If set, gates the quiz behind a lock screen. Can be "
                         "passed multiple times for several valid passwords. Only SHA-256 hashes are "
                         "embedded in the file, never the plaintext — but this is a soft client-side "
                         "deterrent, not real security (see PASSWORD PROTECTION note in the module "
                         "docstring).")
    ap.add_argument("--password-file", default=None,
                    help="If set, path to a .txt file with one valid password/reg "
                         "number per line — any one of them unlocks the quiz. Combines with --password "
                         "if both are given.")
    args = ap.parse_args()

    if args.example:
        write_example_file()
        return

    if not args.input_txt or not args.output_file:
        ap.error("input_txt and output_file are required (or run with --example first).")

    if args.seed is not None:
        random.seed(args.seed)

    text = Path(args.input_txt).read_text(encoding="utf-8-sig")
    blocks = parse_blocks(text)
    parts = group_into_parts(blocks)
    if not parts:
        print("No questions found — check the input file format.", file=sys.stderr)
        sys.exit(1)

    randomize_all(parts)

    search_dirs = [Path(args.input_txt).resolve().parent, Path.cwd()]
    for part in parts:
        for item in part['items']:
            if item['type'] == 'question' and item.get('image'):
                label = f"Q{item['number']}" if item.get('number') else "A question"
                item['image'] = resolve_image_data_uri(item['image'], search_dirs, label)

    out_path = Path(args.output_file)
    if out_path.suffix.lower() not in (".html", ".htm"):
        out_path = out_path.with_suffix(".html")

    total_q = sum(1 for p in parts for it in p['items'] if it['type'] == 'question')

    passwords = list(args.password) if args.password else []
    if args.password_file:
        pw_lines = Path(args.password_file).read_text(encoding="utf-8").splitlines()
        passwords.extend(line.strip() for line in pw_lines if line.strip())

    quiz_html = build_quiz_html(parts, args.book_title, args.book_sub, args.footer,
                                passwords=passwords)
    out_path.write_text(quiz_html, encoding="utf-8")

    if passwords:
        lock_note = f" (locked — {len(set(passwords))} valid password(s))"
    else:
        lock_note = ""
    print(f"Done: {len(parts)} parts, {total_q} questions -> {out_path}{lock_note} "
          f"(interactive offline quiz — open directly in any mobile/desktop browser)")


if __name__ == "__main__":
    main()