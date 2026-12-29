# Explicit payoff tables from polytope swap regret

[Zenodo DOI](https://doi.org/10.5281/zenodo.25749775)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

An explicit construction and another proof of known exploitability in [Rubinstein–Zhao, EC 2024, first question before §1.1, printed p. 3](https://arxiv.org/pdf/2402.08637#page=4). For a reward-based learner with polytope swap regret R and minimum context probability p₀ > 0, a bounded Bayesian game preserves the full reward history and yields total excess at least (R−1)/(2+2/p₀) over optimistic Stackelberg. The game can depend on the transcript. Not a minimum-action result, an auction-only claim or a priority claim.

回答 [Rubinstein–Zhao，EC 2024，作者稿印页3、§1.1 前第一问](https://arxiv.org/pdf/2402.08637#page=4)，给出显式构造，也是对已知可利用性定理的另一证明。对依据奖励历史的学习者，设多面体交换遗憾为 R、最小情境概率为 p₀>0；构造保持全部奖励历史的有界贝叶斯博弈，总收益超过乐观平局 Stackelberg 总基准的差额下界为 (R−1)/(2+2/p₀)。允许依赖轨迹，不求最少行动数，不限于拍卖，不主张首解。

## Verification

Lean 4.36.0 with Mathlib v4.36.0. Eleven standard-axiom checks: row payments and minorants, mixed commitment cap, potential and residual bounds, clipping and refill inequalities, conditional score and excess bounds. Construction of the couplings and comparators, algorithm instantiation, score identity, game semantics and compression are paper arguments.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Aviad Rubinstein and Junyao Zhao · ACM EC 2024, 894–921](https://doi.org/10.1145/3670865.3673613)
- [Original question · author version printed p. 3, PDF 4, first question before §1.1](https://arxiv.org/pdf/2402.08637#page=4)
- [Definitions 6.1–6.3 and Theorem 6.4 · printed p. 21](https://arxiv.org/pdf/2402.08637#page=22)
- [Mansour, Mohri, Schneider and Sivan · COLT 2022, PMLR 178, 5221–5252](https://proceedings.mlr.press/v178/mansour22a.html)
- [Arunachaleswaran et al. · ACM EC 2025, 130–157](https://doi.org/10.1145/3736252.3742511)
- [Profile swap regret · full text, Theorem 10, Lemma 23 and Theorem 24](https://arxiv.org/pdf/2502.20229)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
