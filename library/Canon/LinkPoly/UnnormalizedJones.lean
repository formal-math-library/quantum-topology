/-
The Kauffman bracket in the variable `q` and the unnormalized Jones polynomial of a diagram.
-/
import Canon.Diagram.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The unnormalized Jones polynomial

Khovanov's homology of links categorifies the Jones polynomial in the following form.  The
Kauffman bracket of a diagram is written in a variable `q`, with a circle worth `q + q⁻¹` and a
`1`-smoothing worth `-q`; multiplied by a sign and a power of `q` read from the signs of the
crossings, it becomes the unnormalized Jones polynomial, which is `q + q⁻¹` times the Jones
polynomial in `t ^ (1 / 2) = -q`.

## Main definitions

* `LinkPoly.qBracket`: the Kauffman bracket of a diagram in the variable `q`, a Laurent polynomial
  over `ℤ`.
* `LinkPoly.unnormalizedJones`: the unnormalized Jones polynomial of an oriented diagram.
* `LinkPoly.qBracketAt`, `LinkPoly.unnormalizedJonesAt`: the same sums with `q` a unit of any
  commutative ring, which is what the polynomials specialise to and what can be evaluated in
  examples.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The state sum of a diagram at a unit `q` of a commutative ring: the sum over all states `s` of
`(-q) ^ r * (q + q⁻¹) ^ k`, where `r` is the number of crossings with `s c = true` and `k` the
number of circles of `s`. -/
def qBracketAt {R : Type*} [CommRing R] (q : Rˣ) (D : PD) : R :=
  ∑ s : D.State, (-(q : R)) ^ (Finset.univ.filter fun c => s c = true).card *
    ((q : R) + ((q⁻¹ : Rˣ) : R)) ^ D.numCircles s

/-- The Kauffman bracket `⟨D⟩` of a link diagram `D` in the variable `q`, a Laurent polynomial
with integer coefficients: the sum over all states of `(-q) ^ r * (q + q⁻¹) ^ k`, where the state
gives the `1`-smoothing to `r` crossings and the `0`-smoothing to the others, and has `k` circles.
So the empty diagram has bracket `1`, a circle without crossings contributes the factor
`q + q⁻¹`, and at a crossing the bracket is the bracket of the diagram with the crossing replaced
by its `0`-smoothing minus `q` times the bracket of the diagram with its `1`-smoothing.  It does
not use an orientation.

See more: bar-natan-khovanov-2002 p.3
See more: bar-natan-khovanov-2002 p.2
Convention: the 0-smoothing is the A-smoothing (clockwise from the over strand) and the 1-smoothing the B-smoothing; with q = -A⁻² this bracket is A ^ (-n) times the Kauffman bracket in the variable A of a diagram with n crossings. -/
noncomputable def qBracket (D : PD) : ℤ[T;T⁻¹] :=
  qBracketAt (isUnit_T 1).unit D

/-- The scaled state sum of an oriented diagram at a unit `q` of a commutative ring: with `m`
negative and `p` positive crossings, `(-1) ^ m * q ^ p * q⁻¹ ^ (2 * m)` times the state sum
`qBracketAt q D`. -/
def unnormalizedJonesAt {R : Type*} [CommRing R] (q : Rˣ) (D : PD) (o : D.Orientation) : R :=
  (-1) ^ (Finset.univ.filter fun c => D.sign o c = -1).card *
    (q : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
    ((q⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) * qBracketAt q D

/-- The unnormalized Jones polynomial of an oriented link diagram `D`, a Laurent polynomial with
integer coefficients in the variable `q`: the scaled Kauffman bracket
`(-1) ^ x * q ^ (y - 2 * x) * ⟨D⟩`, where `x` is the number of negative crossings of `D`, `y` the
number of positive crossings and `⟨D⟩` the Kauffman bracket in the variable `q` of the diagram
with its orientation forgotten.

See more: bar-natan-khovanov-2002 p.3
See more: bar-natan-khovanov-2002 p.2
Convention: positive crossings are the right-handed ones (local writhe +1); no division by q + q⁻¹ is made, so the empty diagram has value 1 and a circle without crossings has value q + q⁻¹. -/
noncomputable def unnormalizedJones (D : PD) (o : D.Orientation) : ℤ[T;T⁻¹] :=
  unnormalizedJonesAt (isUnit_T 1).unit D o

end LinkPoly
