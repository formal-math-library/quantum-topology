/-
The Kauffman bracket of a link diagram as a state sum.
-/
import Canon.Diagram.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Kauffman bracket

The Kauffman bracket of a link diagram is the state sum `∑ A ^ (a - b) * δ ^ c` over all states of
the diagram, where `a` and `b` count the crossings with the `A`- and the `B`-smoothing, `c` is the
number of circles of the state and `δ = -A ^ 2 - A ^ (-2)`.

## Main definitions

* `LinkPoly.kauffmanBracket`: the bracket of a diagram, a Laurent polynomial in `A` over `ℤ`.
* `LinkPoly.bracketAt`: the same sum with `A` a unit of any commutative ring, which is what the
  bracket specialises to and what can be evaluated in examples.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The Kauffman state sum of a diagram at a unit `A` of a commutative ring: the sum over all
states `s` of `A ^ a * A⁻¹ ^ b * (-A ^ 2 - A⁻¹ ^ 2) ^ c`, where `a` is the number of crossings
with `s c = false`, `b` the number of crossings with `s c = true` and `c` the number of circles
of `s`. -/
def bracketAt {R : Type*} [CommRing R] (A : Rˣ) (D : PD) : R :=
  ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
    ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s

/-- The Kauffman bracket `⟨D⟩` of a link diagram `D`, a Laurent polynomial in the variable `A`
with integer coefficients: the sum over all states of `A ^ (a - b) * δ ^ c`, where the state gives
the `A`-smoothing to `a` crossings and the `B`-smoothing to `b` crossings, has `c` circles, and
`δ = -A ^ 2 - A ^ (-2)`.  It does not use an orientation.

See more: standard textbooks
See more: ohtsuki-problems-invariants p.8
Convention: the bracket is given in closed form, as the sum over states; every circle of a state contributes a factor δ, so the empty diagram has bracket 1 and one circle has bracket δ; this is δ times the bracket that is 1 on a circle. -/
noncomputable def kauffmanBracket (D : PD) : ℤ[T;T⁻¹] :=
  bracketAt (isUnit_T 1).unit D

end LinkPoly
