/-
Grid moves keep a grid diagram of a knot one.
-/
import Canon.Grid.Moves
import Canon.Lemmas.LowDimensionalTopology.MoveBound.GridStart
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.Reorder
import Canon.Lemmas.Grid.ComponentEquiv

/-!
# The knot clause under grid moves

A grid diagram is one of a knot when the step from each column to the next has period the grid
number.  A cyclic permutation conjugates that step, and a stabilisation keeps the components, so
both keep this clause, in both directions.

## Main results

* `LowDimensionalTopology.GridMoves.minimalPeriod_of_isCyclicPermutation`
* `LowDimensionalTopology.GridMoves.minimalPeriod_of_isStabilization`,
  `LowDimensionalTopology.GridMoves.minimalPeriod_of_isStabilization_symm`
-/

namespace LowDimensionalTopology.GridMoves

open Grid Grid.Diagram Equiv GridStart

variable {n : ℕ} {G G' : Diagram n} {i : Fin n}

/-- A conjugate step has the same period. -/
theorem minimalPeriod_of_next_conj (ρ : Perm (Fin n)) (h : G'.next = ρ⁻¹ * G.next * ρ)
    (hper : Function.minimalPeriod G.next i = n) (k : Fin n) :
    Function.minimalPeriod G'.next k = n := by
  refine minimalPeriod_of_sameCycle (fun a b => ?_) k
  rw [h]
  simpa using (Perm.sameCycle_conj (f := G.next) (g := ρ⁻¹) (x := a) (y := b)).2
    (by simpa using sameCycle_of_minimalPeriod hper (ρ a) (ρ b))

/-- A cyclic permutation keeps the knot clause. -/
theorem minimalPeriod_of_isCyclicPermutation (h : G.IsCyclicPermutation G')
    (hper : Function.minimalPeriod G.next i = n) (k : Fin n) :
    Function.minimalPeriod G'.next k = n := by
  obtain ⟨a, b, hO, hX⟩ := h
  refine minimalPeriod_of_next_conj (finCycle b) ?_ hper k
  simp only [next, hO, hX]; group

/-- All columns lie on one cycle when there is at most one component. -/
theorem sameCycle_iff_subsingleton (G : Diagram n) :
    (∀ a b, G.next.SameCycle a b) ↔ Subsingleton G.Component := by
  refine ⟨fun h => ⟨fun x y => ?_⟩, fun h a b => Quotient.exact (h.elim (G.comp a) (G.comp b))⟩
  induction x using Quotient.inductionOn with | _ a => ?_
  induction y using Quotient.inductionOn with | _ b => ?_
  exact Quotient.sound (h a b)

/-- A stabilisation keeps the knot clause. -/
theorem minimalPeriod_of_isStabilization {G' : Diagram (n + 1)} (h : G.IsStabilization G')
    (hper : Function.minimalPeriod G.next i = n) (k : Fin (n + 1)) :
    Function.minimalPeriod G'.next k = n + 1 := by
  obtain ⟨j, p, rO, rX, -, hO, hX, hOp, hXp⟩ := h
  obtain ⟨ε, -⟩ := (show G.IsSplitAt j rO rX p G' from ⟨hO, hX, hOp, hXp⟩).exists_equiv_component
  have := (sameCycle_iff_subsingleton G).1 (sameCycle_of_minimalPeriod hper)
  exact minimalPeriod_of_sameCycle ((sameCycle_iff_subsingleton G').2 ε.symm.subsingleton) k

/-- A destabilisation keeps the knot clause. -/
theorem minimalPeriod_of_isStabilization_symm {G' : Diagram (n + 1)} (h : G.IsStabilization G')
    {i' : Fin (n + 1)} (hper : Function.minimalPeriod G'.next i' = n + 1) (k : Fin n) :
    Function.minimalPeriod G.next k = n := by
  obtain ⟨j, p, rO, rX, -, hO, hX, hOp, hXp⟩ := h
  obtain ⟨ε, -⟩ := (show G.IsSplitAt j rO rX p G' from ⟨hO, hX, hOp, hXp⟩).exists_equiv_component
  have := (sameCycle_iff_subsingleton G').1 (sameCycle_of_minimalPeriod hper)
  exact minimalPeriod_of_sameCycle ((sameCycle_iff_subsingleton G).2 ε.subsingleton) k

end LowDimensionalTopology.GridMoves
