/-
The normalised Kauffman bracket of an oriented link diagram.
-/
import Canon.LinkPoly.KauffmanBracket

/-!
# The normalised Kauffman bracket

The Kauffman bracket `⟨K⟩` of a link diagram is unchanged by the second and the third Reidemeister
move, but a curl multiplies it by `-A ^ 3` or by `-A ^ (-3)`, according to the sign of its crossing.
For an oriented diagram the writhe `w(K)` counts these signs, so the product
`(-A ^ 3) ^ (-w(K)) * ⟨K⟩` is unchanged by all three moves.

## Main definitions

* `LinkPoly.normalisedKauffmanBracket`: the Laurent polynomial `f[K] = (-A ^ 3) ^ (-w(K)) * ⟨K⟩`
  of an oriented diagram `K`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The normalised Kauffman bracket `f[K] = (-A ^ 3) ^ (-w(K)) * ⟨K⟩` of an oriented link diagram
`K`, a Laurent polynomial in the variable `A` with integer coefficients.  Here `⟨K⟩` is the
Kauffman bracket of the diagram, which does not use the orientation, and `w(K)` is the writhe of
`K`, the sum of the signs of its crossings; the power of the unit `-A ^ 3` is taken in the group
of units of the ring of Laurent polynomials.

See more: standard textbooks
Convention: the bracket is the one of `LinkPoly.kauffmanBracket`, in which every circle of a state contributes δ = -A ^ 2 - A ^ (-2), so a circle without crossings has f = δ and the empty diagram f = 1. -/
noncomputable def normalisedKauffmanBracket (D : PD) (o : D.Orientation) : ℤ[T;T⁻¹] :=
  ((-(isUnit_T (R := ℤ) 3).unit) ^ (-D.writhe o) : ℤ[T;T⁻¹]ˣ) * kauffmanBracket D

end LinkPoly
