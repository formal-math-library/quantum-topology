/-
Linear automorphisms and the standard orientation.
-/
import Canon.Lemmas.Manifold3.FlatCrossing
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Linear automorphisms and the standard orientation

A linear automorphism of Euclidean space preserves the standard orientation if and only if its
determinant is positive, and reverses it if and only if it is negative.
-/

open scoped Manifold

open Module Matrix Set

namespace Manifold

namespace Orientation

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

/-- A linear automorphism of Euclidean space reverses the standard orientation exactly when its
determinant is negative. -/
theorem euclidean_reverses_continuousLinearEquiv_iff {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Orientation.euclidean n).Reverses (Orientation.euclidean n) A ↔
      LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) < 0 := by
  have h1 : ∀ x : EuclideanSpace ℝ (Fin n),
      (fun j => fderiv ℝ (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x
        (EuclideanSpace.single j (1 : ℝ))) =
        fun j => (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
          (EuclideanSpace.single j (1 : ℝ)) := by
    intro x
    funext j
    rw [ContinuousLinearEquiv.fderiv]
    rfl
  constructor
  · intro h
    rcases lt_trichotomy (LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) 0
      with hd | hd | hd
    · exact hd
    · exact absurd hd (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
    · exact absurd (h 0) (((euclidean_preserves_continuousLinearEquiv_iff A).2 hd) 0).not_neg
  · intro hd x
    refine Orientation.euclidean_preservesAt_neg_of_det_neg ?_
    rw [h1 x, basisFun_det_apply_single]
    exact hd

end Orientation

end Manifold
