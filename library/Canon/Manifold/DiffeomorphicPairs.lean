/-
Pairs consisting of an oriented manifold and a subset of it, up to oriented diffeomorphism.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Diffeomorphic pairs of an oriented manifold and a subset

A pair here is an oriented smooth manifold `X` together with a subset `S` of it.  Two pairs `(X, S)`
and `(Y, T)` count as equal when `X` can be mapped to `Y` by a diffeomorphism that preserves
orientation and has `T` as the image of `S`.  The manifolds may have boundary and corners, and
boundary components are allowed to be permuted.

## Main definitions

* `Manifold.Orientation.DiffeomorphicPairs p q S T`: the pairs `(X, S)` and `(Y, T)` are related by
  a diffeomorphism that respects the orientations `p` of `X` and `q` of `Y`.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {B : Type*}
  [TopologicalSpace B] {J : ModelWithCorners ℝ V B} {X : Type*}
  [TopologicalSpace X] [ChartedSpace B X]
  [IsManifold J ∞ X] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {C : Type*}
  [TopologicalSpace C] {K : ModelWithCorners ℝ W C} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace C Y]
  [IsManifold K ∞ Y]

/-- The pairs `(X, S)` and `(Y, T)`, each an oriented smooth manifold with a subset, are
diffeomorphic: there is an orientation-preserving `C^∞` diffeomorphism `X → Y` under which the image
of `S` is exactly `T`.

See more: standard textbooks
Convention: the map is a smooth diffeomorphism of the whole manifolds which preserves their orientations, and the subsets are compared as sets, with no structure on them. -/
def Orientation.DiffeomorphicPairs (p : Orientation J X)
    (q : Orientation K Y) (S : Set X)
    (T : Set Y) : Prop :=
  ∃ f : X ≃ₘ^∞⟮J, K⟯ Y,
    p.Preserves q f ∧ f '' S = T

end Manifold
