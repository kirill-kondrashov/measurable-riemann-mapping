import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Compatibility with Mathlib 4.36

Added by the port to Mathlib `v4.36.0`: a criterion for uniform integrability with real `ε` and `δ`, which was
the definition of `UnifIntegrable` before.
-/

open MeasureTheory
open scoped ENNReal

namespace NoWanderingDomains

/-- `MemLp` was a conjunction before; the measurability is now a part of `eLpNorm f p μ < ∞`. -/
theorem memLp_mk {α β : Type*} {m : MeasurableSpace α} {μ : Measure α} [TopologicalSpace β] [ContinuousENorm β]
    {f : α → β} {p : ℝ≥0∞} (_ : AEStronglyMeasurable f μ) (h : eLpNorm f p μ < ⊤) : MemLp f p μ := h

theorem unifIntegrable_of_real {ι α β : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup β] {F : ι → α → β} {p : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, ∃ _ : 0 < δ, ∀ i s, MeasurableSet s →
      μ s ≤ ENNReal.ofReal δ → eLpNorm (s.indicator (F i)) p μ ≤ ENNReal.ofReal ε) :
    UnifIntegrable F p μ := by
  rw [unifIntegrable_iff']
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε'
  · exact ⟨1, one_pos, fun _ _ _ _ => le_top⟩
  · obtain ⟨δ, hδ, hF⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' hε')
    refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.2 hδ, fun i s hs hμ => ?_⟩
    have := hF i s hs hμ
    rwa [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, ENNReal.ofReal_toReal hε'] at this

section
variable {E : Type*} [TopologicalSpace E]

theorem aesm_sub_right {f : ℂ → E} (hf : AEStronglyMeasurable f volume) (t : ℂ) :
    AEStronglyMeasurable (fun x => f (x - t)) volume :=
  hf.comp_quasiMeasurePreserving (measurePreserving_sub_right volume t).quasiMeasurePreserving

theorem aesm_add_right {f : ℂ → E} (hf : AEStronglyMeasurable f volume) (t : ℂ) :
    AEStronglyMeasurable (fun x => f (x + t)) volume :=
  hf.comp_quasiMeasurePreserving (measurePreserving_add_right volume t).quasiMeasurePreserving

theorem aesm_sub_left {f : ℂ → E} (hf : AEStronglyMeasurable f volume) (t : ℂ) :
    AEStronglyMeasurable (fun x => f (t - x)) volume :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant volume t)

theorem aesm_neg {f : ℂ → E} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun x => f (-x)) volume :=
  hf.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving

end

open Lean Meta Elab Tactic in
/-- Adds `AEStronglyMeasurable f μ` to the context for every hypothesis (possibly after `∀`) that contains it. -/
elab "port_meas_facts" : tactic => withMainContext do
  let table := [(``MemLp, ``MemLp.aestronglyMeasurable), (``Integrable, ``Integrable.aestronglyMeasurable),
    (``IntegrableOn, ``Integrable.aestronglyMeasurable),
    (``AEMeasurable, ``AEMeasurable.aestronglyMeasurable), (``LocallyIntegrable, ``LocallyIntegrable.aestronglyMeasurable), (``Continuous, ``Continuous.aestronglyMeasurable)]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    try
      let pf ← forallTelescopeReducing d.type fun xs body => do
        let some (_, thm) := table.find? (fun t => body.isAppOf t.1 && t.1 != ``Continuous) | return none
        return some (← mkLambdaFVars xs (← mkAppM thm #[mkAppN d.toExpr xs]))
      if let some pf := pf then
        liftMetaTactic1 fun g => do
          let (_, g) ← (← g.assert (← mkFreshUserName `hmeas) (← inferType pf) pf).intro1P
          return g
    catch _ => pure ()

open Lean Meta Elab Tactic in
/-- Closes the goal by a hypothesis, possibly after `∀`, with reducible unification only. -/
elab "port_meas_hyp" : tactic => withMainContext do
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← (withReducible <| commitWhen do
        try return (← g.apply d.toExpr).isEmpty catch _ => return false) then
      replaceMainGoal []
      return
  throwError "port_meas_hyp: no hypothesis fits"

/-- Measurability goals that the port adds: hypotheses, `fun_prop`, translations, reflection, conjugation. -/
syntax "port_meas_core" : tactic
macro_rules
  | `(tactic| port_meas_core) => `(tactic| first
      | with_reducible assumption
      | port_meas_hyp
      | (with_reducible refine Complex.continuous_conj.comp_aestronglyMeasurable ?_; port_meas_core)
      | (with_reducible refine Complex.continuous_ofReal.comp_aestronglyMeasurable ?_; port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.norm ?_; port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.convolution ?_ ?_ <;> port_meas_core)
      | (with_reducible refine aesm_sub_right ?_ _; port_meas_core)
      | (with_reducible refine aesm_add_right ?_ _; port_meas_core)
      | (with_reducible refine aesm_sub_left ?_ _; port_meas_core)
      | (with_reducible refine aesm_neg ?_; port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.fun_add ?_ ?_ <;> port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.fun_sub ?_ ?_ <;> port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.fun_mul ?_ ?_ <;> port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.fun_smul ?_ ?_ <;> port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.add ?_ ?_ <;> port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.sub ?_ ?_ <;> port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.mul ?_ ?_ <;> port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.smul ?_ ?_ <;> port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.const_smul ?_ _; port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.fun_const_smul ?_ _; port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.restrict ?_; port_meas_core)
      | (with_reducible refine AEStronglyMeasurable.indicator ?_ ?_ <;> [port_meas_core; measurability])
      | (fun_prop; done)
      | assumption
      | measurability)

/-- See `port_meas_core`. -/
macro "port_meas" : tactic => `(tactic| (port_meas_facts; port_meas_core))

end NoWanderingDomains
