import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation

/-!
# Orientation-preserving maps of open subsets of the three-sphere

The sphere is oriented as the boundary of the unit ball. A homeomorphism between open subsets
preserves this orientation when, seen through stereographic projection, it has local degree one.
-/

noncomputable section

namespace Port

open Topology SphereThree

open Classical in
/-- A map defined on a subset of the sphere, read in the stereographic chart. -/
def chartExpression {U : Set SphereThree} (f : U → SphereThree) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  if h : toSphereThree p ∈ U then ofSphereThree (f ⟨toSphereThree p, h⟩) else 0

/-- An orientation-preserving open embedding of an open subset of the sphere in the sphere: in
the stereographic chart it has local degree `+1` at every point.

-/
def IsOrientationPreservingEmbedding {U : Set SphereThree} (f : U → SphereThree) : Prop :=
  IsOpen U ∧ IsOpenEmbedding f ∧
    ∀ (p : EuclideanSpace ℝ (Fin 3)) (h : toSphereThree p ∈ U),
      f ⟨toSphereThree p, h⟩ ≠ northPole → IsOrientationPreservingAt (chartExpression f) p

/-- A homeomorphism between the complements of two closed subsets that preserves orientation.
-/
def IsOrientationPreservingComplementMap {A B : Set SphereThree} (e : ↥Aᶜ ≃ₜ ↥Bᶜ) : Prop :=
  IsOrientationPreservingEmbedding fun q => (e q : SphereThree)

end Port
