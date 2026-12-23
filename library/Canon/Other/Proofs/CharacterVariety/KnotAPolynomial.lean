import Canon.Other.Proofs.CharacterVariety.APolynomial
import Canon.Other.Proofs.Knot.SurgeryCoefficient

/-!
# The A-polynomial of a knot in the three-sphere

The A-polynomial of the knot group with its meridian and longitude, and the same with the factor
`L - 1` removed.
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

/-- `A` is the A-polynomial of the knot `K` in the 3-sphere: that of the knot group with the
meridian and the preferred longitude of an orientation-preserving Seifert-framed tube about `K`.

-/
def IsKnotAPolynomial (K : Set SphereThree) (A : ℂ[X][X]) : Prop :=
  ∃ (τ : SolidTorus → SphereThree) (hτ : IsTube τ), IsOrientationPreservingTube τ ∧
    IsSeifertFramed τ ∧ tubeCore τ = K ∧
      IsAPolynomialOf hτ.meridianClass hτ.longitudeClass A

/-- `A` is the A-polynomial of the knot `K` with the factor `L - 1` of the abelian
representations removed.
-/
def IsReducedKnotAPolynomial (K : Set SphereThree) (A : ℂ[X][X]) : Prop :=
  IsKnotAPolynomial K ((X - 1) * A)

end Canon.CharacterVariety
