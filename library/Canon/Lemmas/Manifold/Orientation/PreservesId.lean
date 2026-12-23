import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Orientations between which the identity map runs

The identity map preserves two orientations only if they are equal, so two orientations that it
reverses are opposite to each other.
-/

open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o o' : Orientation I M}

/-- Two orientations preserved by the identity map are equal. -/
theorem Orientation.eq_of_preserves_id (h : o.Preserves o' id) : o = o' := by
  refine Orientation.ext fun x => ?_
  obtain ⟨A, hA, hA'⟩ := h x
  obtain ⟨B, hB, hB'⟩ := o.preservesAt_id x
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact hB'.symm.trans hA'

/-- Two orientations reversed by the identity map are opposite. -/
theorem Orientation.eq_neg_of_reverses_id (h : o.Reverses o' id) : o' = -o := by
  rw [eq_of_preserves_id (o := o) (o' := -o') h, Orientation.neg_neg]

end Manifold
