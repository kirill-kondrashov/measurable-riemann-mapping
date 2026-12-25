# The measurable Riemann mapping theorem in Lean 4, for Mathlib v4.36.0

This is a **changed copy of parts of two repositories**, ported to Lean and Mathlib `v4.36.0`. The mathematics and the formalization are the work of their authors.

| Folder | Origin | Commit | Lean of the origin |
| --- | --- | --- | --- |
| `NoWanderingDomains/` (113 files) | [`will1491/no-wandering-domains`](https://github.com/will1491/no-wandering-domains) | `0a6497b0` | 4.33.0 |
| `Carleson/` (46 files) | [`fpvandoorn/carleson`](https://github.com/fpvandoorn/carleson) | `3f6b9fe8` | 4.36.0-rc1 |

Only the files that the three theorems below need are here. The names of the modules are those of the origins.

## The theorems

* `NoWanderingDomains.mrmt_exists` (`QC/MRMT/Existence.lean`): existence of a solution of the Beltrami equation.
* `NoWanderingDomains.mrmt_unique_normalized` (`QC/MRMT/Uniqueness.lean`): for every measurable `μ` with `‖μ‖∞ < 1` there is exactly one
  quasiconformal `f` with dilatation `μ`, `f 0 = 0` and `f 1 = 1`.
* `NoWanderingDomains.mrmt_holomorphic_dependence_principal` (`QC/MRMT/AnalyticDependence.lean`): holomorphic dependence of the principal solution.

`AxiomCheck.lean` fails to compile if one of them depends on anything other than `propext`, `Classical.choice` and `Quot.sound`.

## Build

```bash
lake exe cache get
lake build
```

CI (`.github/workflows/build.yml`) does the same on every push to `main` and every pull request.

## What was changed

Only proofs, with these exceptions:

* `noncomputable` at 6 definitions;
* a measurability hypothesis in 5 auxiliary lemmas (`eLpNorm_fpow_comp`, `eLpNorm_fpow_comp_le_one`, `eLpNorm_truncCompl_le`,
  `eLpNorm_trunc_le`, `cutoff_partial_l1_le`), because `eLpNorm f` is now `⊤` when `f` is not measurable;
* one lemma that Mathlib now has is deleted;
* the new file `NoWanderingDomains/Analysis/Helpers/PortCompat.lean`.

The definitions and the three theorems have the text of the authors.

## Licence and citation

Apache 2.0, as the origins: [`LICENSE`](LICENSE) is the file of `no-wandering-domains`, [`LICENSE-carleson`](LICENSE-carleson) that of `carleson`.
The copyright headers are kept. Please cite the paper of the authors, Ziang Li and Yusheng Luo,
[arXiv:2609.16027](https://arxiv.org/abs/2609.16027) (see `CITATION.cff`), and the Carleson project.
