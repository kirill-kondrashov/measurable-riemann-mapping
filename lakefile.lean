import Lake
open Lake DSL

/-- The port needs `maxHeartbeats = 1000000`. -/
abbrev portOptions : Array LeanOption := #[
  ⟨`pp.unicode.fun, true⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`maxSynthPendingDepth, (3 : Nat)⟩,
  ⟨`maxHeartbeats, (1000000 : Nat)⟩]

package «measurable-riemann-mapping» where
  leanOptions := portOptions

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

/-- The part of `fpvandoorn/carleson` that is needed. -/
lean_lib Carleson where
  globs := #[.submodules `Carleson]

/-- The part of `will1491/no-wandering-domains` that is needed. -/
@[default_target]
lean_lib NoWanderingDomains where
  globs := #[.submodules `NoWanderingDomains]

/-- Fails if one of the main theorems depends on an axiom that is not standard. -/
@[default_target]
lean_lib AxiomCheck
