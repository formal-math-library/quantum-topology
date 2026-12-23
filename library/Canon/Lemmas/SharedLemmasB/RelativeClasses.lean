/-
The map from relative to absolute cohomology as a map induced by a map of pairs.
-/
import Canon.AlgebraicTopology.RelativeToAbsolute
import Canon.Export.Manifold.RelativePullback

/-!
# From relative to absolute cohomology

The map from the cohomology of a pair to that of the space is induced by the inclusion of pairs.

## Main results

* `SharedLemmasB.RelativeClasses.relativeToAbsolute_eq`: it is the homomorphism of the inclusion.
-/

universe w u v

namespace SharedLemmasB.RelativeClasses

/-- The map from the cohomology of `(X, A)` to that of `X` is the homomorphism of the map of pairs
from `(X, ∅)` to `(X, A)` given by the identity. -/
theorem relativeToAbsolute_eq (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
    (M : Type v) [AddCommGroup M] [Module R M] (A : Set X) (n : ℕ) :
    FurtherTheory.relativeToAbsolute R X M A n =
      Export.relativePullback R M n (ContinuousMap.id X) (Set.mapsTo_empty _ A) :=
  rfl

end SharedLemmasB.RelativeClasses
