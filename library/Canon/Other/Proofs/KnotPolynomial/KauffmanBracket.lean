import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fintype.Powerset

/-!
# The Kauffman bracket

The bracket of an unoriented diagram as a sum over states, with values in Laurent polynomials in
the variable `A`. A state is the set of crossings that receive the `B`-smoothing. Two
normalisations are in use: in `kauffmanBracket` every circle is worth `δ = -A² - A⁻²`, while in
`reducedKauffmanBracket` one circle of each state is free of charge.
-/

noncomputable section

namespace Canon

open LaurentPolynomial

/-- The value `δ = -A² - A⁻²` of a circle in the Kauffman bracket; the variable is `A = T 1`.
-/
def circleValue : ℤ[T;T⁻¹] := -T 2 - T (-2)

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The Kauffman bracket: each state `B` contributes `A` to the number of `A`-smoothings minus
the number of `B`-smoothings, times one factor `δ` for every circle of the state.

-/
def kauffmanBracket : ℤ[T;T⁻¹] :=
  ∑ B : Finset (Fin D.numCrossings),
    T ((D.numCrossings : ℤ) - 2 * B.card) * circleValue ^ D.stateCircles B

/-- The Kauffman bracket normalised to be `1` on a single circle.

-/
def reducedKauffmanBracket : ℤ[T;T⁻¹] :=
  ∑ B : Finset (Fin D.numCrossings),
    T ((D.numCrossings : ℤ) - 2 * B.card) * circleValue ^ (D.stateCircles B - 1)

end UnorientedDiagram

end Canon
