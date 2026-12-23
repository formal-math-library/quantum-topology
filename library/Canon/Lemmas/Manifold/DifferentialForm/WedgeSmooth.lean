/-
Smoothness of the product of a smooth one-form with a smooth form.
-/
import Canon.Lemmas.Gauge.CovariantSquare
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence

/-!
# The wedge product with a smooth one-form

## Main results

* `Manifold.IsSmoothForm.wedgeOne`: the wedge of a smooth one-form and a smooth form is smooth.
-/

namespace Manifold

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  {k : ℕ}

/-- The image under a linear map of a bilinear expression in two smooth maps is smooth. Stated for
abstract spaces, where the nested norms are cheap to check. -/
theorem contDiffOn_clm_bilinear {P Q R W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : R →L[ℝ] W) (β : P →L[ℝ] Q →L[ℝ] R)
    {a : E → P} {b : E → Q} {s : Set E} {n : WithTop ℕ∞} (ha : ContDiffOn ℝ n a s)
    (hb : ContDiffOn ℝ n b s) : ContDiffOn ℝ n (fun z => L (β (a z) (b z))) s :=
  L.contDiff.comp_contDiffOn ((β.contDiff.comp_contDiffOn ha).clm_apply hb)

set_option maxSynthPendingDepth 3 in
/-- In each chart the product is a bounded bilinear expression in the two factors. -/
theorem IsSmoothForm.wedgeOne (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁}
    {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂}
    (hα : IsSmoothForm I α) (hβ : IsSmoothForm I β) :
    IsSmoothForm I (Manifold.wedgeOne I B α β) := fun x₀ =>
  (contDiffOn_clm_bilinear (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V₃)
    (wedgeOneCurried (E := E) (k := k) B) (hα x₀) (hβ x₀)).congr fun z _ => by
    rw [formInChart_wedgeOne, wedgeOneAt_eq_alternatizeUncurryFin]
    rfl

end Manifold
