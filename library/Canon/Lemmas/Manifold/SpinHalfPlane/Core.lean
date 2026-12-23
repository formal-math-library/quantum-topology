/-
Spin structures on model spaces of dimension two, and the edge of the closed half-plane.
-/
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The orientation of the standard basis

* `Manifold.orientation_eq_euclidean_iff`: a basis of Euclidean space has the standard orientation
  exactly when the matrix of its coordinates has positive determinant.
* `Manifold.orientation_basisFun_reindex`: the standard basis of Euclidean space, indexed by `Fin`
  of the dimension, has the standard orientation.
-/

open scoped Manifold ContDiff
open Module Set

noncomputable section

namespace Manifold

/-- A basis of Euclidean space has the standard orientation exactly when the matrix of its
coordinates has positive determinant. -/
theorem orientation_eq_euclidean_iff {n : ℕ}
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    b.orientation = (Orientation.euclidean n).toFun x ↔
      0 < (Matrix.of fun a c : Fin n =>
        b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm c) a).det := by
  have h : (Orientation.euclidean n).toFun x =
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation := by
    rw [Basis.orientation_reindex]
    rfl
  rw [h, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
    ← Matrix.det_submatrix_equiv_self
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)]
  have h2 : (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).toMatrix b).submatrix
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm) =
      Matrix.of fun a c : Fin n =>
        b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm c) a := by
    ext a c
    simp [Basis.toMatrix_apply]
  rw [h2]

/-- The standard basis of Euclidean space, indexed by `Fin` of the dimension, has the standard
orientation. -/
theorem orientation_basisFun_reindex (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation =
      (Orientation.euclidean n).toFun x := by
  rw [Basis.orientation_reindex]
  rfl

end Manifold
