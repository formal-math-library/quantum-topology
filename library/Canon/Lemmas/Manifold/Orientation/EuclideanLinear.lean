/-
Linear automorphisms of Euclidean space and its standard orientation.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Linear maps and the standard orientation of Euclidean space

A linear automorphism of `ℝⁿ` with positive determinant preserves the standard orientation.
-/

open scoped Manifold
open Module

namespace Manifold

/-- A linear automorphism of Euclidean space with positive determinant preserves the standard
orientation. -/
theorem Orientation.euclidean_preserves_of_det_pos {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : 0 < LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) :
    (Orientation.euclidean n).Preserves (Orientation.euclidean n) A := by
  have h := Orientation.preserves_ofModel_continuousLinearEquiv A
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation)
  rw [(_root_.Orientation.map_eq_iff_det_pos _ A.toLinearEquiv (by simp)).2 hA] at h
  exact h

end Manifold
