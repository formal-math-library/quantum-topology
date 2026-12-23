import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Knot.Sphere.WhiteheadDouble
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Manifold.SmoothTube

/-!
# Untwisted Whitehead doubles of knots

The Whitehead pattern is carried untwisted to a companion by a smooth tube whose longitude is the
preferred one. No orientation is asked of the tube, so both clasps occur.
-/

noncomputable section

namespace Canon

/-- `K` is an untwisted Whitehead double of the knot `C`, with either clasp: a smooth tube about
`C` whose longitude is null-homologous off `C` carries the Whitehead pattern onto a knot isotopic
to `K`.

-/
def Knot.IsUntwistedWhiteheadDouble (C K : Knot) : Prop :=
  ∃ (τ : SolidTorus → SphereThree) (L : Knot), IsSeifertFramed τ ∧ IsSmoothTube τ ∧
    tubeCore τ = C.1.sphereImage ∧ L.1.sphereImage = τ '' whiteheadPattern ∧
      K.1.IsIsotopicUnoriented L.1

end Canon

end
