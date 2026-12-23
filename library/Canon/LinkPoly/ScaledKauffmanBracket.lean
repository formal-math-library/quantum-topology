/-
The scaled Kauffman bracket of an oriented link diagram.
-/
import Canon.LinkPoly.UnnormalizedJones

/-!
# The scaled Kauffman bracket

The Kauffman bracket of a link diagram in the variable `q` changes under the first and the second
Reidemeister move by a sign and a power of `q`.  For an oriented diagram these are cancelled by
a factor read from the numbers of positive and of negative crossings; the product is the scaled
Kauffman bracket of the diagram, the form of the Jones polynomial that Khovanov's homology
categorifies.

## Main definitions

* `LinkPoly.scaledKauffmanBracket D o`: the scaled Kauffman bracket of the diagram `D` with the
  orientation `o`, a Laurent polynomial over `ℤ`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The scaled Kauffman bracket `K(D)` of an oriented link diagram `D`, also called the
unnormalized Jones polynomial `Ĵ(D)` of the diagram: the Laurent polynomial
`(-1) ^ n₋ * q ^ (n₊ - 2 * n₋) * ⟨D⟩` with integer coefficients in the variable `q`.  Here `n₊`
and `n₋` are the numbers of positive and of negative crossings of `D` for the orientation `o`,
and `⟨D⟩` is the Kauffman bracket of `D` in the variable `q`, which does not use the orientation.

See more: bar-natan-khovanov-2002 p.2
See more: bar-natan-khovanov-2002 p.3
See more: bar-natan-khovanov-2002 p.3
Convention: the variable `T` of the Laurent polynomials stands for `q`; the positive crossings are those of local writhe `+1`; no division by `q + q⁻¹` is made, so the empty diagram has value `1` and a circle without crossings has value `q + q⁻¹`. -/
noncomputable def scaledKauffmanBracket (D : PD) (o : D.Orientation) : ℤ[T;T⁻¹] :=
  (-1) ^ (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card *
    T (((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)) * qBracket D

end LinkPoly
