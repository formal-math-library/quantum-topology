/-
The coloured Jones polynomials of an oriented link diagram with a colour on each component.
-/
import Canon.LinkPoly.MultiBracket
import Canon.Diagram.Linking
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Coloured Jones polynomials with a colour on each component

For a link `L` with `n` components and positive integers `i_1, …, i_n` the coloured Jones
polynomial `J_{L,i}` gives the `k`-th component the colour `i_k`, the dimension of a
representation.  It is computed from an oriented diagram by cabling: the component `k` carries
the Chebyshev polynomial `S_{i_k - 1}` in the Kauffman multi-bracket, and a unit depending on the
crossings corrects the framing.  With one common colour on all components this is
`LinkPoly.coloredJones`.

## Main definition

* `LinkPoly.coloredJonesOfColors D o c`: the coloured Jones polynomial of the oriented diagram
  `(D, o)` with the colour `c k` on the component `k`, a Laurent polynomial in `A` over `ℤ`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The coloured Jones polynomial `J_{L,i}` of an oriented link diagram `D` whose component `k`
carries the colour `c k ≥ 1`: a Laurent polynomial with integer coefficients in the variable `A`
of the Kauffman bracket, where `t = A ^ 4`.  It is the product of three factors.  The first is
the product over the crossings `x` of `D` of `((-1) ^ (j - 1) * A ^ (-(j ^ 2 - 1))) ^ ε`, with
`ε` the sign of `x` and `j` the colour of the component that passes over at `x`.  The second is
the sign `(-1) ^ ∑ k, (c k - 1)`.  The third is the Kauffman multi-bracket of `D` with the
Chebyshev polynomial `S_{c k - 1}` on the component `k`, where `S_0 = 1`, `S_1 = z` and
`S_{j+1} = z * S_j - S_{j-1}`.  If all components carry one colour `i`, the first factor is
`((-1) ^ (i - 1) * A ^ (-(i ^ 2 - 1))) ^ w` for the writhe `w` of the diagram, counting the
crossings between different components as well, and the polynomial is written `J_{L,i}`.

This is not the coloured Jones polynomial in which every component has the framing zero.  That one
is `LinkPoly.multiColoredJones`; the two differ by a sign and a power of `A`, which depend on the
colours and on the linking numbers of different components.  So a component of the colour `1` may
not be left out here.  If its linking number with a component of another colour is not zero, as on
the Hopf link, it changes the power of `A`, and so does reversing it.

See more: standard textbooks
Convention: each crossing corrects the framing of the component passing over it, which for one common colour is the correction by the total writhe; so the value differs from that of the link with zero framings by a sign and a power of `A`; a colour `0` on some component gives `0`; the Jones polynomial in `J_{L,2}` is read at `s` with `s ^ (1/2) = A ^ (-2)`. -/
noncomputable def coloredJonesOfColors (D : PD) (o : D.Orientation) (c : D.Component → ℕ) :
    ℤ[T;T⁻¹] :=
  ((∏ x : D.Crossing, ((-1 : ℤ[T;T⁻¹]ˣ) ^ (c (D.overComponent x) - 1) *
      (isUnit_T 1).unit⁻¹ ^ (c (D.overComponent x) ^ 2 - 1)) ^ D.sign o x : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) *
    (-1) ^ (∑ k, (c k - 1)) *
    multiBracket D fun k => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((c k : ℤ) - 1)

end LinkPoly
