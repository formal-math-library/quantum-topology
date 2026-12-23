/-
The Kauffman multi-bracket of a link diagram.
-/
import Canon.LinkPoly.KauffmanBracket
import Canon.Diagram.Cable
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The Kauffman multi-bracket

A diagram `D` with its blackboard framing can be cabled: each component is replaced by a number
of parallel copies of itself.  Sending a family of monomials `z ^ (m i)`, one for each component
`i`, to the Kauffman bracket of the cable with multiplicities `m`, and extending linearly in
each variable, gives the Kauffman multi-bracket of `D`, which takes one polynomial for each
component.

## Main definitions

* `LinkPoly.multiBracket`: the multi-bracket of a diagram, for polynomials whose coefficients are
  Laurent polynomials in `A` over `ℤ`.
* `LinkPoly.multiBracketAt`: the same sum with `A` a unit of any commutative ring.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The Kauffman multi-bracket of a diagram at a unit `A` of a commutative ring `R`, for a family
`p` of polynomials over `R`, one for each component of the diagram: the sum, over all ways `m` of
choosing for each component `i` an exponent `m i` that occurs in `p i`, of the product of the
coefficients of `z ^ (m i)` in `p i` times the Kauffman state sum at `A` of the cable in which
the component `i` is drawn `m i` times. -/
def multiBracketAt {R : Type*} [CommRing R] (A : Rˣ) (D : PD) (p : D.Component → Polynomial R) :
    R :=
  ∑ m ∈ Fintype.piFinset fun i => (p i).support,
    (∏ i, (p i).coeff (m i)) * bracketAt A (D.cable m)

/-- The Kauffman multi-bracket `⟨p_1, …, p_k⟩_D` of a link diagram `D` with components `1, …, k`,
taken with its blackboard framing, for polynomials `p_i` in one variable `z` whose coefficients
are Laurent polynomials in `A` over `ℤ`.  On monomials it is the Kauffman bracket of a cable:
`⟨z ^ m_1, …, z ^ m_k⟩_D` is the bracket of the diagram in which the `i`-th component of `D` is
replaced by `m_i` parallel copies; in general it is the extension of this which is linear in each
`p_i` over the Laurent polynomials.

See more: detcherry-kalfagianni-yang-tv-volume p.5
Convention: the framed link is given by a diagram with its blackboard framing and its components are those of the diagram; the bracket of the empty diagram is 1, so a circle has bracket -A ^ 2 - A ^ (-2). -/
noncomputable def multiBracket (D : PD) (p : D.Component → Polynomial ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  multiBracketAt (isUnit_T 1).unit D p

end LinkPoly
