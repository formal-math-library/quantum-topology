import Canon.Lemmas.Port.Knot.Erasure
import Canon.Lemmas.Port.Notions.Knot.Virtual.GaussDiagram
import Canon.Lemmas.Port.Knot.Slots
import Canon.Lemmas.Port.Knot.StateCircles
import Mathlib.Data.Rat.Defs
import Canon.Lemmas.Port.Notions.Knot.Diagram.Smoothing
import Canon.Lemmas.Port.Notions.Knot.Diagram.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Ring.NegOnePow
import Canon.Lemmas.Port.Knot.ClassCount
import Canon.Lemmas.Port.Knot.DiagramIso
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Canon.Lemmas.Port.Knot.ClassesTransport
import Canon.Lemmas.Port.Knot.DiagramCode.Contraction

/-!
# Invariance of the bracket and of the Jones polynomial of a diagram

The Kauffman bracket is invariant under regular isotopy and multiplies by `-A ^ (±3)` at a kink,
so that the Jones polynomial of a diagram, in both variables, and the unnormalised Jones
polynomial are invariant under Reidemeister equivalence. The proofs run through the sum over
states with arbitrary weights.
-/

namespace Port

open LaurentPolynomial Finset

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram}

theorem numComponents_ne_zero_iff (D : UnorientedDiagram) :
    D.numComponents ≠ 0 ↔ D.numCrossings ≠ 0 ∨ D.numFreeCircles ≠ 0 := by
  by_cases hn : D.numCrossings = 0
  · have : IsEmpty (Fin D.numCrossings) := by rw [hn]; infer_instance
    simp [numComponents, hn, numClassesUnder, univ_eq_empty]
  · have : 0 < numClassesUnder D.edge D.opposite :=
      card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ (⟨0, Nat.pos_of_ne_zero hn⟩, 0))⟩
    simp only [numComponents, hn, ne_eq, not_false_iff, true_or, iff_true]
    omega

end UnorientedDiagram

end Port
