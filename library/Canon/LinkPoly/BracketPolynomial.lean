/-
The Kauffman bracket polynomial of a link diagram, as the bracket state sum.
-/
import Canon.Diagram.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Kauffman bracket polynomial

The Kauffman bracket polynomial of a link diagram is the bracket state sum
`∑ A ^ (a - b) * d ^ c` over all states of the diagram, where `a` and `b` count the crossings
with the `A`- and the `B`-smoothing, `c` is the number of circles of the state and
`d = -A ^ 2 - A ^ (-2)`.  It is `1` on the empty diagram, a circle without crossings multiplies
it by `d`, and at a crossing it is `A` times the polynomial of the `A`-smoothing plus `A⁻¹` times
the polynomial of the `B`-smoothing.  Every circle of a state counts, so that a circle has the
value `d`: on a diagram with at least one component the polynomial is `d` times the one that is
`1` on a circle.

## Main definitions

* `LinkPoly.bracketPolynomial`: the bracket polynomial of a diagram, a Laurent polynomial in `A`
  over `ℤ`.
* `LinkPoly.bracketPolynomialAt`: the same sum with `A` a unit of any commutative ring, which is
  what the polynomial specialises to and what can be evaluated in examples.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The bracket state sum of a diagram at a unit `A` of a commutative ring: the sum over all
states `s` of `A ^ a * A⁻¹ ^ b * (-A ^ 2 - A⁻¹ ^ 2) ^ c`, where `a` is the number of crossings
with `s c = false`, `b` the number of crossings with `s c = true` and `c` the number of circles
of `s`. -/
def bracketPolynomialAt {R : Type*} [CommRing R] (A : Rˣ) (D : PD) : R :=
  ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
    ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s

/-- The Kauffman bracket polynomial of a link diagram `D`, a Laurent polynomial in the variable
`A` with integer coefficients: the bracket state sum, over all states of the diagram, of
`A ^ (a - b) * d ^ c`, where the state gives the `A`-smoothing to `a` crossings and the
`B`-smoothing to `b` crossings, has `c` circles, and `d = -A ^ 2 - A ^ (-2)`.  It does not use an
orientation.  Its value is `1` on the empty diagram and `d` on a circle without crossings.

See more: aharonov-jones-landau p.8
See more: aharonov-jones-landau p.9
See more: cdm-vassiliev-book p.48
See more: aharonov-jones-landau p.9
See more: cdm-vassiliev-book p.48
Convention: every circle of a state counts: a state with `c` circles contributes `d ^ c`, not `d ^ (c - 1)`, so the empty diagram has value `1` and a circle `d`, which is `d` times the polynomial that is `1` on a circle; the `A`-smoothing, of weight `A`, is the one turning clockwise from the over strand. -/
noncomputable def bracketPolynomial (D : PD) : ℤ[T;T⁻¹] :=
  bracketPolynomialAt (isUnit_T 1).unit D

end LinkPoly
