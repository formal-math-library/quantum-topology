/-
The coloured Jones polynomials of an oriented link diagram, with one colour for each component.
-/
import Canon.Diagram.Linking
import Canon.LinkPoly.MultiBracket
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The coloured Jones polynomials of a link

A link with `n` components has a coloured Jones polynomial for every choice of `n` colours, one
for each component.  It is computed from a diagram `D` of the link: every component is cabled by
a Chebyshev polynomial, the Kauffman multi-bracket of the diagram is taken, and a power of `A`
with a sign, which depends on the crossings of each component with itself, makes the result
independent of the first Reidemeister move.

## Main definitions

* `LinkPoly.multiColoredJones`: the coloured Jones polynomial of an oriented link diagram and a
  family of colours, one for each component, a Laurent polynomial in `A` over `ℤ`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The coloured Jones polynomial `J_{L, i + 1}` of an oriented link diagram `D` for a family
`i = (i_k)` of natural numbers, one for each component of the diagram, as a Laurent polynomial
in the variable `A` of the Kauffman bracket with integer coefficients:

`J_{L, i + 1} = ∏_k ((-1) ^ i_k * A ^ (i_k ^ 2 + 2 * i_k)) ^ (-w_k) * ⟨e_{i_1}, …, e_{i_n}⟩_D`.

Here `w_k` is the sum of the signs of the crossings of `D` at which both strands belong to the
component `k`, the polynomial `e_j` is the Chebyshev polynomial with `e_0 = 1`, `e_1 = z` and
`z * e_j = e_{j+1} + e_{j-1}`, and `⟨e_{i_1}, …, e_{i_n}⟩_D` is the Kauffman multi-bracket of the
diagram with its blackboard framing, the component `k` carrying `e_{i_k}`.  For a diagram of a
knot `w_k` is the writhe of the diagram.

See more: garoufalidis-jones-slopes p.3
See more: murakami-murakami-colored-jones-volume p.1
Convention: the argument is the family `i`, and the value is the polynomial with the colours `i_k + 1`; it is written in the variable `A` of the bracket, the source's `t` being `A ^ (-4)`; a circle has bracket `-A ^ 2 - A ^ (-2)`, so the round circle has the value `(-1) ^ i * (A ^ (2 * i) + A ^ (2 * i - 4) + ⋯ + A ^ (-2 * i))`; the empty diagram has the value `1`. -/
noncomputable def multiColoredJones (D : PD) (o : D.Orientation) (i : D.Component → ℕ) :
    ℤ[T;T⁻¹] :=
  ((∏ k, ((-1) ^ i k * (isUnit_T 1).unit ^ (i k ^ 2 + 2 * i k)) ^ (-D.linking o k k) :
      ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
    multiBracket D fun k => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i k)

end LinkPoly
