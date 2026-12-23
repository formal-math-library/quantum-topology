/-
The Leibniz rule for the wedge product of two one-forms.
-/
import Canon.Lemmas.Gauge.CovariantSquare

/-!
# The Leibniz rule for the wedge product of two one-forms

Let `α` and `β` be differentiable one-forms, with values multiplied by a bilinear map `B`.  Then
`d(α ∧ β) = dα ∧ β - α ∧ dβ`, here in terms of the values on three tangent vectors.

## Main results

* `Manifold.extDeriv_wedgeOne_apply_one_at`: the rule at a point.
* `Manifold.extDeriv_wedgeOne_apply_one`: the rule for smooth forms.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]

/-- The exterior derivative on a vector space of a one-form on two vectors. -/
theorem extDerivWithin_apply_pair (a : E → E [⋀^Fin 1]→L[ℝ] V) (s : Set E) (x u v : E) :
    extDerivWithin a s x ![u, v] =
      fderivWithin ℝ a s x u ![v] - fderivWithin ℝ a s x v ![u] := by
  have r0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j
    fin_cases j
    rfl
  have r1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j
    fin_cases j
    rfl
  rw [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    r0, r1]
  simp [sub_eq_add_neg]

/-- The derivative of a bounded bilinear expression in two functions, followed by a bounded
linear map. -/
theorem fderivWithin_clm_bilinear {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : Z →L[ℝ] W) (T : V₁ →L[ℝ] V₂ →L[ℝ] Z)
    {a : E → V₁} {b : E → V₂} {s : Set E} {z : E} (ha : DifferentiableWithinAt ℝ a s z)
    (hb : DifferentiableWithinAt ℝ b s z) (hs : UniqueDiffWithinAt ℝ s z) (p : E) :
    fderivWithin ℝ (fun z => L (T (a z) (b z))) s z p =
      L (T (a z) (fderivWithin ℝ b s z p)) + L (T (fderivWithin ℝ a s z p) (b z)) := by
  have h : HasFDerivWithinAt (fun z => L (T (a z) (b z))) _ s z :=
    (L.hasFDerivAt (x := T (a z) (b z))).comp_hasFDerivWithinAt z
      (T.hasFDerivWithinAt_of_bilinear ha.hasFDerivWithinAt hb.hasFDerivWithinAt)
  rw [h.fderivWithin hs]
  simp

/-- **The Leibniz rule for two one-forms differentiable at a point**, on three vectors. -/
theorem extDeriv_wedgeOne_apply_one_at (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁}
    {β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₂}
    {x : M} (hα : DifferentiableWithinAt ℝ (formInChartB I x α) (range I) (extChartAt I x x))
    (hβ : DifferentiableWithinAt ℝ (formInChartB I x β) (range I) (extChartAt I x x))
    (u v w : TangentSpace I x) :
    extDeriv I (wedgeOne I B α β) x ![u, v, w] =
      B (extDeriv I α x ![u, v]) (β x ![w]) - B (extDeriv I α x ![u, w]) (β x ![v]) +
          B (extDeriv I α x ![v, w]) (β x ![u]) -
        (B (α x ![u]) (extDeriv I β x ![v, w]) - B (α x ![v]) (extDeriv I β x ![u, w]) +
          B (α x ![w]) (extDeriv I β x ![u, v])) := by
  set z₀ : E := extChartAt I x x with hz₀
  set a : E → E [⋀^Fin 1]→L[ℝ] V₁ := formInChartB I x α with ha
  set b : E → E [⋀^Fin 1]→L[ℝ] V₂ := formInChartB I x β with hb
  have hu : UniqueDiffWithinAt ℝ (range I) z₀ := I.uniqueDiffOn _ (mem_range_self _)
  have hda : DifferentiableWithinAt ℝ a (range I) z₀ := hα
  have hdb : DifferentiableWithinAt ℝ b (range I) z₀ := hβ
  have hfun : formInChartB I x (wedgeOne I B α β) = fun z =>
      ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ E V₃
        (wedgeOneCurried B (a z) (b z)) := by
    funext z
    rw [formInChart_wedgeOne, wedgeOneAt_eq_alternatizeUncurryFin]
    rfl
  have hq : ∀ p q r : E, fderivWithin ℝ (formInChartB I x (wedgeOne I B α β)) (range I) z₀ p
      ![q, r] =
      B (fderivWithin ℝ a (range I) z₀ p ![q]) (b z₀ ![r]) -
          B (fderivWithin ℝ a (range I) z₀ p ![r]) (b z₀ ![q]) +
        (B (a z₀ ![q]) (fderivWithin ℝ b (range I) z₀ p ![r]) -
          B (a z₀ ![r]) (fderivWithin ℝ b (range I) z₀ p ![q])) := fun p q r => by
    have r0 : Fin.removeNth (0 : Fin 2) ![q, r] = ![r] := by
      funext j
      fin_cases j
      rfl
    have r1 : Fin.removeNth (1 : Fin 2) ![q, r] = ![q] := by
      funext j
      fin_cases j
      rfl
    rw [hfun, fderivWithin_clm_bilinear _ _ hda hdb hu]
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, r0, r1,
      wedgeOneCurried_apply]
    abel
  have ea : a z₀ = α x := formInChart_extChartAt_self α x
  have eb : b z₀ = β x := formInChart_extChartAt_self β x
  suffices h : ∀ u v w : E,
      extDerivWithin (formInChartB I x (wedgeOne I B α β)) (range I) z₀ ![u, v, w] =
        B (extDerivWithin a (range I) z₀ ![u, v]) (b z₀ ![w]) -
            B (extDerivWithin a (range I) z₀ ![u, w]) (b z₀ ![v]) +
            B (extDerivWithin a (range I) z₀ ![v, w]) (b z₀ ![u]) -
          (B (a z₀ ![u]) (extDerivWithin b (range I) z₀ ![v, w]) -
            B (a z₀ ![v]) (extDerivWithin b (range I) z₀ ![u, w]) +
            B (a z₀ ![w]) (extDerivWithin b (range I) z₀ ![u, v])) by
    rw [ea, eb] at h
    exact h u v w
  intro u v w
  have r0 : Fin.removeNth (0 : Fin 3) ![u, v, w] = ![v, w] := by
    funext j
    fin_cases j <;> rfl
  have r1 : Fin.removeNth (1 : Fin 3) ![u, v, w] = ![u, w] := by
    funext j
    fin_cases j <;> rfl
  have r2 : Fin.removeNth (2 : Fin 3) ![u, v, w] = ![u, v] := by
    funext j
    fin_cases j <;> rfl
  rw [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three,
    r0, r1, r2, hq, hq, hq, extDerivWithin_apply_pair, extDerivWithin_apply_pair,
    extDerivWithin_apply_pair, extDerivWithin_apply_pair, extDerivWithin_apply_pair,
    extDerivWithin_apply_pair]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, map_sub,
    sub_apply]
  norm_num
  abel

/-- **The Leibniz rule for two one-forms**, on three vectors. -/
theorem extDeriv_wedgeOne_apply_one (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁}
    {β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₂}
    (hα : IsSmoothForm I α) (hβ : IsSmoothForm I β) (x : M) (u v w : TangentSpace I x) :
    extDeriv I (wedgeOne I B α β) x ![u, v, w] =
      B (extDeriv I α x ![u, v]) (β x ![w]) - B (extDeriv I α x ![u, w]) (β x ![v]) +
          B (extDeriv I α x ![v, w]) (β x ![u]) -
        (B (α x ![u]) (extDeriv I β x ![v, w]) - B (α x ![v]) (extDeriv I β x ![u, w]) +
          B (α x ![w]) (extDeriv I β x ![u, v])) :=
  extDeriv_wedgeOne_apply_one_at B (hα.differentiableWithinAt x) (hβ.differentiableWithinAt x)
    u v w

end Manifold

end
