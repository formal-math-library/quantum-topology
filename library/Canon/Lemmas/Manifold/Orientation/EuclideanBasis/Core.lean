/-
The standard orientation of Euclidean space is not its own reverse.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis.Basic
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# Positive bases and linear maps for the standard orientation of Euclidean space: basic lemmas

Values and properties of `Manifold.Orientation.euclidean n`: which orderings of the standard basis
are positive, the right-hand rule in `ℝ³`, the sign of the determinant of a linear automorphism,
and the fact that `ℝⁿ` has no orientation besides the standard one and its reverse.

## Main results

* `Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff`: a linear automorphism
  preserves the standard orientation exactly when its determinant is positive, and reverses it
  exactly when its determinant is negative.
-/

open scoped Manifold
open Module Matrix Set

namespace Manifold
namespace Orientation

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

/-- The reflection in the hyperplane orthogonal to a nonzero vector reverses the standard
orientation of Euclidean space. -/
theorem euclidean_reverses_reflection {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) :
    (Orientation.euclidean n).Reverses (Orientation.euclidean n)
      ((Submodule.span ℝ {v})ᗮ.reflection) := by
  have h := (euclidean_reverses_continuousLinearEquiv_iff
    ((Submodule.span ℝ {v})ᗮ.reflection.toContinuousLinearEquiv)).2 (by
      have h1 := (Submodule.span ℝ {v})ᗮ.det_reflection
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
      have h2 : LinearMap.det
          ((Submodule.span ℝ {v})ᗮ.reflection.toContinuousLinearEquiv.toLinearEquiv :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = -1 := h1
      rw [h2]
      norm_num)
  exact h

end Orientation
end Manifold
