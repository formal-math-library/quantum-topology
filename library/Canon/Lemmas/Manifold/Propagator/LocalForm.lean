/-
Smooth forms that agree near a point with a form smooth there.
-/
import Canon.Lemmas.Manifold.CompactCutoff
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# Smooth forms with a given germ

A form that is smooth on an open set agrees near each point of the set with a form that is smooth
on the whole manifold.

## Main results

* `Manifold.IsSmoothFormOn.exists_isSmoothForm_eventuallyEq`
-/

open Filter Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ} {U : Set M} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}

/-- A form smooth on an open set is near each of its points a smooth form. -/
theorem IsSmoothFormOn.exists_isSmoothForm_eventuallyEq (h : IsSmoothFormOn I U η) (hU : IsOpen U)
    {x : M} (hx : x ∈ U) :
    ∃ θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ, IsSmoothForm I θ ∧
      ∀ᶠ y in 𝓝 x, θ y = η y := by
  obtain ⟨χ, hχ, -, hχU, hχ1, -⟩ := exists_contMDiff_eq_one_nhdsSet I (isCompact_singleton (x := x))
    hU (singleton_subset_iff.2 hx)
  refine ⟨fun y => χ y • η y, IsSmoothFormOn.isSmoothForm (IsSmoothFormOn.fun_smul (U := U)
    (h.mono inter_subset_right) hχ hχU), ?_⟩
  rw [nhdsSet_singleton] at hχ1
  filter_upwards [hχ1] with y hy
  rw [hy, one_smul]

end Manifold
