import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The half-space is a Hausdorff space
-/

noncomputable section

namespace Canon

/-- The Euclidean half-space, a subspace of Euclidean space, is Hausdorff. -/
instance instT2SpaceEuclideanHalfSpace {n : ℕ} [NeZero n] : T2Space (EuclideanHalfSpace n) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})

end Canon
