/-
The coloured Jones polynomials of an oriented link diagram, by cabling.
-/
import Canon.Diagram.Cable
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The coloured Jones polynomials

The `n`-th coloured Jones polynomial of a link is computed from a diagram `D` by cabling: the
Kauffman brackets of the cables of `D` are combined with the coefficients of the Chebyshev
polynomial `S_{n-1}`, and a power of `A` depending on the writhe makes the result independent of
the first Reidemeister move.  For `n = 2` this is the Jones polynomial times `A ^ 2 + A ^ (-2)`.

## Main definitions

* `LinkPoly.coloredJones`: the coloured Jones polynomial of an oriented diagram and a colour
  `n`, a Laurent polynomial in `A` over `ℤ`, with the value `[n]` on the round circle.
* `LinkPoly.coloredJonesAt`: the same expression with `A` a unit of any commutative ring.
* `LinkPoly.cableBracketAt`, `LinkPoly.polynomialBracketAt`: the Kauffman bracket of a cable of a
  diagram, as a state sum, and its linear extension to a polynomial in the cables.

## Implementation notes

The state sum of a cable and the sum over the cables are written out in this file.  They are the
Kauffman bracket `LinkPoly.kauffmanBracket` of the cable and the multi-bracket
`LinkPoly.multiBracket` with the same polynomial on every component
(`LinkPoly.cableBracketAt_eq_bracketAt`, `LinkPoly.polynomialBracketAt_eq_multiBracketAt` in
`Canon/Lemmas/LinkPoly/ColoredJones.lean`).
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The Kauffman bracket, at a unit `A` of a commutative ring, of the blackboard cable of a
diagram `D` in which the component `i` is drawn `m i` times: the sum over all states `s` of the
cable of `A ^ a * A⁻¹ ^ b * (-A ^ 2 - A⁻¹ ^ 2) ^ c`, where `a` is the number of crossings of the
cable with `s c = false`, `b` the number of crossings with `s c = true` and `c` the number of
circles of `s`.  Every circle of a state counts, so a round circle has the value
`-A ^ 2 - A ^ (-2)` and the empty diagram the value `1`. -/
def cableBracketAt {R : Type*} [CommRing R] (A : Rˣ) (D : PD) (m : D.Component → ℕ) : R :=
  ∑ s : (D.cable m).State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
    ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (D.cable m).numCircles s

/-- The Kauffman bracket at a unit `A` of a commutative ring `R`, extended linearly to the
combination of cables of a diagram `D` that a polynomial `p` over `R` prescribes for every
component: the sum, over all ways `m` of choosing for each component `i` an exponent `m i` that
occurs in `p`, of the product of the coefficients of `x ^ (m i)` in `p` times the bracket of the
cable in which the component `i` is drawn `m i` times.  Each component is cabled on its own. -/
def polynomialBracketAt {R : Type*} [CommRing R] (A : Rˣ) (D : PD) (p : Polynomial R) : R :=
  ∑ m ∈ Fintype.piFinset fun _ : D.Component => p.support,
    (∏ i, p.coeff (m i)) * cableBracketAt A D m

/-- The coloured Jones expression of an oriented diagram at a unit `A` of a commutative ring:
with `w` the writhe of the diagram and `k` the number of its components,
`((-1) ^ (n - 1) * A ^ (-(n ^ 2 - 1))) ^ w * (-1) ^ ((n - 1) * k)` times the Kauffman bracket at
`A` of the combination of cables of the diagram in which every component carries the Chebyshev
polynomial `S_{n-1}`. -/
noncomputable def coloredJonesAt {R : Type*} [CommRing R] (A : Rˣ) (D : PD) (o : D.Orientation)
    (n : ℕ) : R :=
  ((((-1 : Rˣ) ^ (n - 1) * A⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o : Rˣ) : R) *
    (-1) ^ ((n - 1) * Fintype.card D.Component) *
    polynomialBracketAt A D (Polynomial.Chebyshev.S R ((n : ℤ) - 1))

/-- The `n`-th coloured Jones polynomial of an oriented link diagram `D`, a Laurent polynomial in
the variable `A` of the Kauffman bracket with integer coefficients.  For a diagram of a knot it is
`((-1) ^ (n - 1) * A ^ (-(n ^ 2 - 1))) ^ w * (-1) ^ (n - 1) * ⟨S_{n-1}(D)⟩`, where `w` is the
writhe of `D`, the polynomial `S_{n-1}` is the Chebyshev polynomial with `S_0 = 1`, `S_1 = x`,
`S_{j+1} = x * S_j - S_{j-1}`, and `⟨S_{n-1}(D)⟩` is the Kauffman bracket extended linearly to the
combination of cables of `D` obtained from `S_{n-1}`, the power `x ^ m` standing for `m` parallel
copies of the diagram.  The colour `n` is the dimension of the representation; the round circle
has the value `A ^ (2 * (n - 1)) + A ^ (2 * (n - 3)) + ⋯ + A ^ (-2 * (n - 1))`.  A link is given
here with one colour on all its components, the `J_{L,n}` of a single integer, and its framing is
corrected by the writhe of the whole diagram; for `n = 2` this makes it a sign times
`A ^ 2 + A ^ (-2)` times the Jones polynomial of the oriented link.  The polynomial with a colour
of its own on each component is `LinkPoly.coloredJonesOfColors`, of which this is the diagonal.

The quantum group gives the same polynomials: on every diagram of a link with at least one component
this is `[n]` times `ColoredJones.ofLink`, the invariant that the R-matrix of quantum `sl₂` defines
(`FurtherNotions.ColouredJones.coloredJones_eq_qInt_mul_ofLink`).

See more: kalfagianni-tran-knot-cabling p.10
See more: kalfagianni-tran-knot-cabling p.9
Convention: the variable is A, the source's v is A ^ (-4); for k components each one is cabled on its own and carries S_{n-1}, the sign is (-1) ^ ((n - 1) * k) and w is the total writhe, so k round circles give the k-th power; colour 0 gives 0, except 1 on the empty diagram. -/
noncomputable def coloredJones (D : PD) (o : D.Orientation) (n : ℕ) : ℤ[T;T⁻¹] :=
  coloredJonesAt (isUnit_T 1).unit D o n

end LinkPoly
