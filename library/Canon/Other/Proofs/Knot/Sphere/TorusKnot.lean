import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.Isotopy

/-!
# Torus knots as subsets of the three-sphere
-/

noncomputable section

namespace Canon

/-- A torus knot in the 3-sphere, as a subset: a set ambient isotopic to the image of a curve of
coprime type `(p, q)` on the standard unknotted torus. The unknot, of type `(1, 0)`, is a torus
knot.

-/
def IsTameTorusKnot (K : Set SphereThree) : Prop :=
  ∃ p q : ℤ, IsCoprime p q ∧ AreAmbientIsotopic (Link.torusLink p q).sphereImage K

end Canon
