/-
The reduced coloured Jones polynomials of an oriented link diagram, from the Kauffman brackets of
its blackboard cables.
-/
import Canon.Diagram.Cable
import Canon.LinkPoly.KauffmanBracket
import Canon.LinkPoly.QDegree
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The reduced coloured Jones polynomial `J_K(n + 1, q)` from a diagram

Let `D` be an oriented diagram of a link `K`, with writhe `w`.  For `m ≥ 0` let `D^m` be the
blackboard `m`-cable of `D`, and let `⟨·⟩` be the Kauffman bracket with the value `1` on the
diagram of the unknot without crossings.  The Chebyshev polynomial `S_n`, with `S_0 = 1`,
`S_1 = x` and `S_{n+1} = x * S_n - S_{n-1}`, gives a combination `S_n(D)` of the cables of `D`,
each power `x ^ m` standing for `D^m`, and the bracket is extended linearly to it.  The reduced
coloured Jones polynomial of colour `n + 1` is

`((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-w) * (-1) ^ (n - 1) *
  ((A ^ 4 - A ^ (-4)) / (A ^ (2 * n + 2) - A ^ (-2 * n - 2))) * ⟨S_n(D)⟩`

with `q = A ^ (-4)`.

## Main definitions

* `LinkPoly.reducedColoredJones`: this expression, for an oriented diagram and `n ≥ 0`, as a
  rational function of `A`.
* `LinkPoly.unitBracket`: the Kauffman bracket with the value `1` on the unknot.
* `LinkPoly.chebyshevBracket`: the bracket `⟨S_n(D)⟩`.
-/

namespace LinkPoly

open Diagram

/-- The Kauffman bracket of a link diagram with the value `1` on the diagram of the unknot
without crossings, a rational function of the variable `A`: the state sum
`LinkPoly.kauffmanBracket`, in which every circle of a state contributes a factor
`-A ^ 2 - A ^ (-2)`, divided by `-A ^ 2 - A ^ (-2)`.  The empty diagram has the value
`1 / (-A ^ 2 - A ^ (-2))`. -/
noncomputable def unitBracket (D : PD) : RatFunc ℚ :=
  toRatFunc (kauffmanBracket D) / (-RatFunc.X ^ 2 - RatFunc.X ^ (-2 : ℤ))

/-- The bracket `⟨S_n(D)⟩` of a link diagram `D`: the sum over `m ≤ n` of the coefficient of
`x ^ m` in the Chebyshev polynomial `S_n` times the bracket, with the value `1` on the unknot, of
the blackboard cable `D^m`, in which every component of `D` is replaced by `m` parallel copies.
This is the bracket extended linearly to the combination of cables that `S_n` prescribes. -/
noncomputable def chebyshevBracket (D : PD) (n : ℕ) : RatFunc ℚ :=
  ∑ m ∈ Finset.range (n + 1),
    ((Polynomial.Chebyshev.S ℤ (n : ℤ)).coeff m : RatFunc ℚ) * unitBracket (D.cable fun _ => m)

/-- The reduced coloured Jones polynomial `J_K(n + 1, q)` of colour `n + 1`, for `n ≥ 0`, computed
from an oriented diagram `D` of a link `K`; it is given as a rational function of the variable
`A` of the Kauffman bracket, and `q = A ^ (-4)`.  With `w` the writhe of `D`, that is, the number of
positive crossings less the number of negative ones, it is

`((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-w) * (-1) ^ (n - 1) *
  ((A ^ 4 - A ^ (-4)) / (A ^ (2 * n + 2) - A ^ (-2 * n - 2))) * ⟨S_n(D)⟩`.

Here `S_n` is the Chebyshev polynomial with `S_0 = 1`, `S_1 = x` and
`S_{n+1} = x * S_n - S_{n-1}`; the combination `S_n(D)` is obtained from `S_n(x)` by replacing
each power `x ^ m` by the blackboard `m`-cable `D^m` of `D`, with `D^1 = D` and `D^0` the empty
diagram; and `⟨·⟩` is the Kauffman bracket with the value `1` on the diagram of the unknot without
crossings and `1 / (-A ^ 2 - A ^ (-2))` on the empty diagram, extended linearly.  For a diagram of
a knot this is the quotient `LinkPoly.coloredJonesRatio` of the coloured Jones polynomial of
colour `n + 1` by its value on the unknot.

See more: futer-kalfagianni-purcell-slopes p.4
See more: futer-kalfagianni-purcell-slopes p.5
See more: futer-kalfagianni-purcell-slopes p.5
Convention: the value is the expression `G(n + 1, A)` as a rational function of `A`, and the source's `q` is `A ^ (-4)`; in `D^m` every component of the diagram is replaced by `m` parallel copies, also when there are several components. -/
noncomputable def reducedColoredJones (D : PD) (o : D.Orientation) (n : ℕ) : RatFunc ℚ :=
  ((-1) ^ n * RatFunc.X ^ (n ^ 2 + 2 * n)) ^ (-D.writhe o) * (-1) ^ ((n : ℤ) - 1) *
    ((RatFunc.X ^ 4 - RatFunc.X ^ (-4 : ℤ)) /
      (RatFunc.X ^ (2 * n + 2) - RatFunc.X ^ (-(2 * (n : ℤ) + 2)))) *
    chebyshevBracket D n

end LinkPoly
