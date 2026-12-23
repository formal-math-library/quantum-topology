/-
The Jones polynomial of an oriented link diagram.
-/
import Canon.Diagram.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Jones polynomial

The Jones polynomial of an oriented link diagram is the Kauffman bracket of the diagram, made
invariant under the first Reidemeister move by the factor `(-A ^ 3) ^ (-w)`, `w` the writhe,
divided by `δ = -A ^ 2 - A ^ (-2)` and rewritten in `t ^ (1 / 2) = A ^ (-2)`.  Here it is written
as one state sum in the variable `t ^ (1 / 2)`, in which no division occurs.

## Main definitions

* `LinkPoly.jones`: the Jones polynomial of an oriented diagram, a Laurent polynomial over `ℤ` in
  the variable `t ^ (1 / 2)`.
* `LinkPoly.jonesAt`: the same sum with `t ^ (1 / 2)` a unit of any commutative ring.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The Jones state sum of an oriented diagram at a unit `x` of a commutative ring, `x` standing
for `t ^ (1 / 2)`: with `n` crossings, of which `p` are positive and `m` negative,
`(-1) ^ n * x ^ p * x⁻¹ ^ (2 * m)` times the sum over all states `s` of
`x ^ b * (-x - x⁻¹) ^ (c - 1)`, where `b` is the number of crossings with `s c = true` and `c`
the number of circles of `s` (a state without circles contributes `x ^ b`). -/
def jonesAt {R : Type*} [CommRing R] (x : Rˣ) (D : PD) (o : D.Orientation) : R :=
  (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
    ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
    ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
      (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1)

/-- The Jones polynomial `V` of an oriented link diagram, as a Laurent polynomial with integer
coefficients in the variable `t ^ (1 / 2)`.  For a diagram with `n` crossings, `p` positive and
`m` negative, it is `(-1) ^ n * t ^ ((p - 2 * m) / 2)` times the sum over all states of
`t ^ (b / 2) * (-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (c - 1)`, where the state gives the `B`-smoothing
to `b` crossings and has `c` circles.  On a diagram with at least one component this is
`δ⁻¹ * (-A ^ 3) ^ (-w) * ⟨D⟩` with `t ^ (1 / 2) = A ^ (-2)`, `w` the writhe and `⟨D⟩` the
Kauffman bracket; the unknot has `V = 1`.

See more: ohtsuki-problems-invariants p.8
Convention: the variable T of the Laurent polynomial stands for t ^ (1 / 2) = A ^ (-2), so V is an integer Laurent polynomial in t ^ (1 / 2); the state sum is δ⁻¹ (-A ^ 3) ^ (-w) ⟨D⟩ with the division by δ carried out in each term; the empty diagram is given V = 1. -/
noncomputable def jones (D : PD) (o : D.Orientation) : ℤ[T;T⁻¹] :=
  jonesAt (isUnit_T 1).unit D o

end LinkPoly
