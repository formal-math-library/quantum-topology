/-
The reduced coloured Jones polynomials of an oriented link diagram, as rational functions.
-/
import Canon.LinkPoly.ColoredJones
import Canon.LinkPoly.QDegree

/-!
# The reduced coloured Jones polynomials

The coloured Jones polynomial `LinkPoly.coloredJones` takes the value `[n]` on the round circle.
The reduced coloured Jones polynomial is its quotient by that value, so that the unknot has the
value `1` for every colour.  The quotient is taken in the field of rational functions of the
variable `A` of the Kauffman bracket; for a knot and the colour `2` it is the Jones polynomial, a
Laurent polynomial in `q = A ^ (-4)`.

## Main definitions

* `LinkPoly.coloredJonesRatio`: the reduced coloured Jones polynomial of an oriented diagram and a
  colour `n`, a rational function of `A` over `ℚ`.
-/

namespace LinkPoly

open Diagram

/-- The round circle: the diagram without crossings that has one component. -/
def roundCircle : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd fun c => c.elim0, PD.overOfOdd_rot _, 1⟩

/-- An orientation of the round circle. -/
def roundCircleOrientation : roundCircle.Orientation :=
  ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => false⟩

/-- The reduced `n`-th coloured Jones polynomial of an oriented link diagram `D`: the quotient
`J_D(n) / J_O(n)` of the coloured Jones polynomial of `D` by that of the round circle `O`, taken
in the field of rational functions of the variable `A` of the Kauffman bracket.  For a diagram of
a knot with writhe `w` it is
`((-1) ^ (n - 1) * A ^ (n ^ 2 - 1)) ^ (-w) * ⟨S_{n-1}(D)⟩ / ⟨S_{n-1}(O)⟩`.  It has the value `1`
on the round circle for every colour `n ≥ 1`, and for a diagram of a knot and `n = 2` it is the
Jones polynomial, which for the right-handed trefoil is `q + q ^ 3 - q ^ 4` with `q = A ^ (-4)`.
For a diagram with `c` components, the empty diagram having `c = 0`, it is
`(-1) ^ ((n - 1) * (c + 1))` times that expression with `S_{n-1}` on every component, since
`LinkPoly.coloredJones` has the value `[n] ^ c` on `c` round circles; so for `n = 2` and `c ≥ 1`
it is `(-1) ^ (c + 1)` times the Jones polynomial `V`.

See more: garoufalidis-le-q-holonomic p.12
See more: gukov-a-polynomial p.45
See more: gukov-a-polynomial p.45
See more: futer-kalfagianni-purcell-slopes p.1
Convention: the variable is the bracket's `A`, the source's `q` is `A^(-4)`; colour `n` is the dimension; the knot is given by an oriented diagram and has the framing `0`, by the writhe factor of `LinkPoly.coloredJones`; links and the empty diagram: the same quotient; colour `0` gives `0` -/
noncomputable def coloredJonesRatio (D : PD) (o : D.Orientation) (n : ℕ) : RatFunc ℚ :=
  toRatFunc (coloredJones D o n) / toRatFunc (coloredJones roundCircle roundCircleOrientation n)

end LinkPoly
