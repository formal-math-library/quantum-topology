/-
A form that is near each point equal to a smooth one is smooth.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth

/-!
# Forms glued from smooth forms

* `Manifold.isSmoothForm_of_eventually_eq`: a form that agrees near each point with a form that is
  smooth at that point is smooth.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A form that agrees near each point with a form that is smooth at that point is smooth. -/
theorem isSmoothForm_of_eventually_eq {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : ∀ x : M, ∃ θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V,
      ContDiffWithinAt ℝ ∞ (formInChartB I x θ) (range I) (extChartAt I x x) ∧
        ∀ᶠ y in 𝓝 x, η y = θ y) : IsSmoothForm I η :=
  isSmoothForm_of_forall_contDiffWithinAt fun x => by
    obtain ⟨θ, h1, h2⟩ := h x
    have h3 := formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target (I := I) x)
      (by rwa [extChartAt_to_inv])
    exact h1.congr_of_eventuallyEq h3 (h3.self_of_nhdsWithin (mem_range_self _))

end Manifold
