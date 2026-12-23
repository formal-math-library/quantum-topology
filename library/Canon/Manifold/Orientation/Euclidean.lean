/-
The standard orientation of Euclidean space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Manifold.Orientation

/-!
# The standard orientation of Euclidean space

Euclidean space `ℝⁿ = EuclideanSpace ℝ (Fin n)`, as a manifold over itself, is oriented by its
standard basis in the usual order.

## Main definitions

* `Manifold.Orientation.euclidean n`: the standard orientation of `ℝⁿ`.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

/-- The standard orientation of Euclidean space `ℝⁿ`, as a manifold over itself: every tangent
space is `ℝⁿ` and carries the orientation of the standard basis `e₀, …, eₙ₋₁` in this order.

See more: standard textbooks
Convention: the standard basis `e₀, …, eₙ₋₁` in this order is positive at every point: a basis is positive exactly when the matrix of its coordinates has positive determinant, so every basis `u, v, u × v` of `ℝ³` is positive (the right-hand rule); for `n = 0` it is the orientation of the empty basis. -/
def Orientation.euclidean (n : ℕ) : Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n)) :=
  Orientation.ofModel (𝓡 n)
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation)

end Manifold
