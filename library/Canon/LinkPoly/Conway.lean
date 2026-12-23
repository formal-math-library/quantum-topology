/-
The Conway polynomial of an oriented link diagram.
-/
import Canon.Diagram.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The Conway polynomial of an oriented link diagram

The Conway polynomial `∇` is the polynomial invariant of oriented links that takes the value `1`
on the unknot and satisfies `∇(L₊) - ∇(L₋) = z * ∇(L₀)`.  Here it is computed from a diagram by
its state sum: the coefficient of `z ^ k` counts, with signs, the sets of `k` crossings whose
smoothing is a single closed curve on which every smoothed crossing is met for the first time
from above.  That the state sum satisfies Conway's relations, which determine it, is proved in
`Canon/Lemmas/LinkPoly/ConwayDescent.lean`.

## Main definitions

* `LinkPoly.conway`: the Conway polynomial of an oriented diagram, a polynomial over `ℤ` in `z`.
* `LinkPoly.conway.coeff`: its coefficients, as sums that can be evaluated on closed examples.
-/

namespace LinkPoly

open Diagram

/-- One step of the walk along an oriented diagram in which the crossings of the set `S` have
been smoothed: from the dart `d` at which an arc leaves a crossing to the dart at which the next
arc of the walk leaves a crossing.  The walk follows the arc to its other end; there it goes
straight across the crossing if the crossing is not in `S`, and otherwise it turns into the
outgoing end of the other strand, as the smoothing that respects the orientation prescribes. -/
def conway.step (D : PD) (o : D.Orientation) (S : Finset D.Crossing) (d : D.Dart) : D.Dart :=
  if (D.edge d).1 ∈ S then
    if o.out ((D.edge d).1, (D.edge d).2 + 1) then ((D.edge d).1, (D.edge d).2 + 1)
    else ((D.edge d).1, (D.edge d).2 - 1)
  else D.opp (D.edge d)

/-- The smoothing of the crossings in `S` is one closed curve, and ascending from the arc that
leaves a crossing at the dart `b`: the walk that starts along this arc comes back to it after
`2 n` steps, `n` the number of crossings, and not before, so that it runs through all the `2 n`
arcs of the diagram; and whenever the walk arrives at a crossing of `S` on the undercrossing
strand, it has been at this crossing before. -/
def conway.IsAscending (D : PD) (o : D.Orientation) (S : Finset D.Crossing) (b : D.Dart) : Prop :=
  (conway.step D o S)^[2 * D.numCrossings] b = b ∧
    ∀ k < 2 * D.numCrossings,
      (0 < k → (conway.step D o S)^[k] b ≠ b) ∧
        ((D.edge ((conway.step D o S)^[k] b)).1 ∈ S →
          D.isOver (D.edge ((conway.step D o S)^[k] b)) = false →
            ∃ j < k, (D.edge ((conway.step D o S)^[j] b)).1 =
              (D.edge ((conway.step D o S)^[k] b)).1)

instance (D : PD) (o : D.Orientation) (S : Finset D.Crossing) (b : D.Dart) :
    Decidable (conway.IsAscending D o S b) := by
  unfold conway.IsAscending
  infer_instance

/-- The arc on which the walk along an oriented diagram with at least one crossing starts,
recorded by the dart at which it leaves a crossing: the arc that leaves the crossing `0` on the
strand through the darts `0` and `2`.  Any other arc gives the same Conway polynomial. -/
def conway.start (D : PD) (o : D.Orientation) (h : 0 < D.numCrossings) : D.Dart :=
  if o.out (⟨0, h⟩, 0) then (⟨0, h⟩, 0) else (⟨0, h⟩, 2)

/-- The set `S` of crossings of an oriented diagram contributes to the Conway polynomial: the
diagram has no component without crossings, and the smoothing of the crossings in `S` is one
closed curve, ascending from the starting arc.  For a diagram without crossings the condition
is that the diagram has at most one closed curve: the round circle and the empty diagram. -/
def conway.Contributes (D : PD) (o : D.Orientation) (S : Finset D.Crossing) : Prop :=
  if h : 0 < D.numCrossings then D.loops = 0 ∧ conway.IsAscending D o S (conway.start D o h)
  else D.loops ≤ 1

instance (D : PD) (o : D.Orientation) (S : Finset D.Crossing) :
    Decidable (conway.Contributes D o S) := by
  unfold conway.Contributes
  infer_instance

/-- The coefficient of `z ^ k` in the Conway polynomial of an oriented diagram: the sum, over the
contributing sets of `k` crossings, of the products of the local writhes of the crossings in the
set. -/
def conway.coeff (D : PD) (o : D.Orientation) (k : ℕ) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset D.Crossing).powersetCard k with conway.Contributes D o S,
    ∏ c ∈ S, D.sign o c

/-- The Conway polynomial `∇(z)` of an oriented link diagram, a polynomial with integer
coefficients whose variable `X` stands for `z`.  It is computed by the state sum that the
Gauss diagram formula for its coefficients gives: walk along the diagram from a starting arc,
following the orientation; a set `S` of crossings contributes when the diagram with the crossings
of `S` smoothed along the orientation is a single closed curve and the walk along this curve
meets every crossing of `S` for the first time on the overcrossing strand; its contribution is
`z ^ k` times the product of the local writhes of the crossings of `S`, where `k` is the number
of these crossings.  The round circle has `∇ = 1`, a diagram with a component that is disjoint
from the rest has `∇ = 0`, and the empty diagram is given `∇ = 1`.

The sum does not depend on the arc on which the walk starts
(`LinkPoly.conway.stateSum_eq_stateSum`), and `∇` is the polynomial that Conway's relations
define (`LinkPoly.isHomflyPT_conway`, `LinkPoly.eval₂_conway_eq`): it is invariant under the
Reidemeister moves, it is `1` on the round circle, `∇(L₊) - ∇(L₋) = z * ∇(L₀)`, and these
properties determine it.

See more: cdm-vassiliev-book p.400
See more: cdm-vassiliev-book p.45
Convention: the Chmutov–Khoury–Rossi state sum (the Gauss diagram formula for the coefficients), for links too; it is invariant and satisfies both defining relations; the walk starts at crossing 0 along its darts 0 and 2; the empty diagram gets 1, like V. -/
noncomputable def conway (D : PD) (o : D.Orientation) : Polynomial ℤ :=
  ∑ k ∈ Finset.Iic D.numCrossings, Polynomial.monomial k (conway.coeff D o k)

end LinkPoly
