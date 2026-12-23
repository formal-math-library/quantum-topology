/-
The standard orientation of Euclidean space: positive bases, linear maps, the two orientations.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.FlatCrossing.Basic
import Canon.Manifold.Orientation.Euclidean
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Orientations of Euclidean space and linear automorphisms

* `Manifold.Orientation.eq_euclidean_or_eq_neg`: Euclidean space has no orientation besides the
  standard one and its reverse.
* `Manifold.Orientation.basisFun_det_apply_single`: the determinant, in the standard basis, of the
  images of the standard basis vectors under a linear endomorphism of Euclidean space is the
  determinant of the endomorphism.
* `Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff`: a linear automorphism of
  Euclidean space preserves the standard orientation exactly when its determinant is positive.
-/

open scoped Manifold
open Module Matrix Set

namespace Manifold
namespace Orientation

/-- Euclidean space has no orientation besides the standard one and its reverse. -/
theorem eq_euclidean_or_eq_neg {n : ℕ} (o : Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n))) :
    o = Orientation.euclidean n ∨ o = -Orientation.euclidean n :=
  Orientation.eq_or_eq_neg o (Orientation.euclidean n)

/-- The determinant, in the standard basis, of the images of the standard basis vectors under a
linear endomorphism of Euclidean space is the determinant of the endomorphism. -/
theorem basisFun_det_apply_single {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun j => A (EuclideanSpace.single j (1 : ℝ))) = LinearMap.det A := by
  have h := Basis.det_comp_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A
  rw [Basis.equiv_refl] at h
  have h2 : (fun j => A (EuclideanSpace.single j (1 : ℝ))) =
      A ∘ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := by
    funext j
    simp
  rw [h2, h]
  congr 1

/-- A linear automorphism of Euclidean space preserves the standard orientation exactly when
its determinant is positive. -/
theorem euclidean_preserves_continuousLinearEquiv_iff {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Orientation.euclidean n).Preserves (Orientation.euclidean n) A ↔
      0 < LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by
  constructor
  · intro h
    have h0 := Orientation.euclidean_preservesAt_iff_det_pos.1 (h 0)
    have h1 : (fun j => fderiv ℝ (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 0
        (EuclideanSpace.single j (1 : ℝ))) =
        fun j => (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
          (EuclideanSpace.single j (1 : ℝ)) := by
      funext j
      rw [ContinuousLinearEquiv.fderiv]
      rfl
    rw [h1, basisFun_det_apply_single] at h0
    exact h0
  · exact Orientation.euclidean_preserves_of_det_pos A

end Orientation
end Manifold
