import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Knot.Sphere.Cable
import Canon.Other.Proofs.Manifold.SmoothTube

/-!
# Cables of knots and iterated torus knots

Cables of smooth knots are made in smooth tubes. An iterated torus knot is what finitely many
non-trivial cablings make of the unknot.
-/

noncomputable section

namespace Canon

/-- `K'` is a `(p, q)`-cable of the knot `K`: a smooth orientation-preserving tube about `K` whose
longitude is the preferred one carries the `(p, q)` curve onto a knot isotopic to `K'`.

-/
def Knot.IsCable (p q : ℤ) (K K' : Knot) : Prop :=
  IsCoprime p q ∧ ∃ (τ : SolidTorus → SphereThree) (L : Knot),
    IsOrientationPreservingTube τ ∧ IsSeifertFramed τ ∧ IsSmoothTube τ ∧
      tubeCore τ = K.1.sphereImage ∧ L.1.sphereImage = τ '' cablePattern p q ∧
        K'.1.IsIsotopicUnoriented L.1

/-- A non-trivial cable: a `(p, q)`-cable whose winding number `q` along the companion is at
least two in absolute value.

-/
def Knot.IsNontrivialCable (p q : ℤ) (K K' : Knot) : Prop :=
  1 < |q| ∧ Knot.IsCable p q K K'

/-- An iterated torus knot: an unknot, or a non-trivial cable of an iterated torus knot.

-/
inductive Knot.IsIteratedTorusKnot : Knot → Prop
  | unknot {K : Knot} : K.1.IsUnknot → Knot.IsIteratedTorusKnot K
  | cable {p q : ℤ} {K K' : Knot} : Knot.IsIteratedTorusKnot K →
      Knot.IsNontrivialCable p q K K' → Knot.IsIteratedTorusKnot K'

end Canon

end
