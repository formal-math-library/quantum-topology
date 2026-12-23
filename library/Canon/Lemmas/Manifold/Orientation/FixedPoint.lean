/-
The differential at a fixed point of an orientation-preserving map.
-/
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Orientation-preserving maps at a fixed point

## Main results

* `Manifold.Orientation.Preserves.det_pos_of_fixed`: the differential at a fixed point of an
  orientation-preserving self-map has positive determinant.
-/

open Module
open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The differential at a fixed point of an orientation-preserving self-map has positive
determinant. -/
theorem Orientation.Preserves.det_pos_of_fixed {o : Orientation I M} {f : M → M}
    (hf : o.Preserves o f) {y : M} (hy : f y = y) {A : E →L[ℝ] E}
    (hA : ∀ v, A v = mfderiv I I f y v) : 0 < LinearMap.det A.toLinearMap := by
  obtain ⟨B, hB, hBo⟩ := hf y
  let C : E ≃ₗ[ℝ] E := B
  have key : ∀ z : M, z = y → _root_.Orientation.reindex ℝ E (finCongr C.finrank_eq)
        (_root_.Orientation.map _ C (o.toFun y)) = o.toFun z →
      0 < LinearMap.det C.toLinearMap := by
    rintro z rfl h
    exact (Orientation.PreservesAt.reindex_map_eq_self_iff C C.finrank_eq _).1 h
  rw [show A.toLinearMap = C.toLinearMap from LinearMap.ext fun v => (hA v).trans (hB v).symm]
  exact key _ hy hBo

end Manifold
