import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases

/-!
# Orienting a diagram

An orientation of an unoriented diagram is given by saying at which slots the strands come in:
opposite slots of a crossing and the two ends of an edge must disagree. The slots are then turned
so that slot `0` receives the lower strand.

## Main definitions

* `Canon.UnorientedDiagram.forward`: going straight on through a crossing and along the next edge.
* `Canon.UnorientedDiagram.orient`: the oriented diagram with prescribed incoming slots.
-/

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram)

theorem involutive_opposite (x : Fin D.numCrossings × Fin 4) : D.opposite (D.opposite x) = x := by
  obtain ⟨c, s⟩ := x
  simp only [opposite, Prod.mk.injEq, true_and]
  revert s
  decide

theorem opposite_apply_ne (x : Fin D.numCrossings × Fin 4) : D.opposite x ≠ x := by
  obtain ⟨c, s⟩ := x
  simp only [opposite, ne_eq, Prod.mk.injEq, true_and]
  revert s
  decide

/-- The successor of a slot at which one enters a crossing: straight on through the crossing,
then along the edge to the slot where the next crossing is entered. -/
def forward : Equiv.Perm (Fin D.numCrossings × Fin 4) :=
  (Function.Involutive.toPerm D.opposite D.involutive_opposite).trans D.edge

theorem forward_apply (x : Fin D.numCrossings × Fin 4) : D.forward x = D.edge (D.opposite x) :=
  rfl

theorem forward_pow_ne_opposite (k : ℕ) (x : Fin D.numCrossings × Fin 4) :
    (D.forward ^ k) x ≠ D.opposite x := by
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    match k with
    | 0 => exact fun h => D.opposite_apply_ne x h.symm
    | 1 => exact fun h => D.edge_ne (D.opposite x) (by simpa [forward_apply] using h)
    | k + 2 =>
      intro h
      refine ih k (by omega) (D.forward x) ?_
      have h2 : D.forward ((D.forward ^ k) (D.forward x)) = D.opposite x := by
        rw [← h, pow_succ', Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply]
      apply D.forward.injective
      rw [h2, forward_apply, forward_apply, involutive_opposite, D.edge_edge]

/-- A strand never comes back through the slot opposite to the one it started from. -/
theorem not_sameCycle_opposite (x : Fin D.numCrossings × Fin 4) :
    ¬ D.forward.SameCycle x (D.opposite x) := fun h =>
  let ⟨k, hk⟩ := h.exists_nat_pow_eq
  D.forward_pow_ne_opposite k x hk

/-- Whether the slots at a crossing are turned by a half-turn, so that the lower strand comes in
at slot `0`. -/
def orientTurn (incoming : Fin D.numCrossings × Fin 4 → Bool) (c : Fin D.numCrossings) : Fin 4 :=
  if incoming (c, 0) then 0 else 2

/-- The sign that a choice of incoming slots gives a crossing. -/
def orientSign (incoming : Fin D.numCrossings × Fin 4 → Bool) (c : Fin D.numCrossings) : Bool :=
  incoming (c, 3 + D.orientTurn incoming c)

theorem outgoing_orientTurn {incoming : Fin D.numCrossings × Fin 4 → Bool}
    (hopp : ∀ x, incoming (D.opposite x) = !incoming x) (c : Fin D.numCrossings) (s : Fin 4) :
    ![false, D.orientSign incoming c, true, !D.orientSign incoming c] s =
      !incoming (c, s + D.orientTurn incoming c) := by
  have h2 : incoming (c, 2) = !incoming (c, 0) := hopp (c, 0)
  have h3 : incoming (c, 3) = !incoming (c, 1) := hopp (c, 1)
  unfold orientSign orientTurn
  cases h0 : incoming (c, 0) <;> fin_cases s <;> simp_all

theorem orient_aux {incoming : Fin D.numCrossings × Fin 4 → Bool}
    (hopp : ∀ x, incoming (D.opposite x) = !incoming x)
    (hedge : ∀ x, incoming (D.edge x) = !incoming x) (c : Fin D.numCrossings) (s : Fin 4) :
    ![false, D.orientSign incoming (D.edge (c, s + D.orientTurn incoming c)).1, true,
        !D.orientSign incoming (D.edge (c, s + D.orientTurn incoming c)).1]
      ((D.edge (c, s + D.orientTurn incoming c)).2 -
        D.orientTurn incoming (D.edge (c, s + D.orientTurn incoming c)).1) =
      !![false, D.orientSign incoming c, true, !D.orientSign incoming c] s := by
  have hs : ∀ a b : Fin 4, a - b + b = a := by decide
  rw [D.outgoing_orientTurn hopp, D.outgoing_orientTurn hopp, hs, Prod.mk.eta, hedge]

/-- The oriented diagram in which the strands come in at the slots marked by `incoming`: the
slots of a crossing are turned by a half-turn where needed, and the signs follow. -/
def orient (incoming : Fin D.numCrossings × Fin 4 → Bool)
    (hopp : ∀ x, incoming (D.opposite x) = !incoming x)
    (hedge : ∀ x, incoming (D.edge x) = !incoming x) : LinkDiagram where
  toUnorientedDiagram := D.rotate (D.orientTurn incoming)
  isPositive := D.orientSign incoming
  edge_outgoing x := D.orient_aux hopp hedge x.1 x.2

end Canon.UnorientedDiagram
