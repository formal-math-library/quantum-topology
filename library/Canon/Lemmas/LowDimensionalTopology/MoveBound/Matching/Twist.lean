/-
The twist of a rim of a grid diagram.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.GridRim
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin

/-!
# The twist of a rim

The curve of a rim runs up or down each column between its start and its stop, on the meridian
circles of the vertex, and along the arcs.  Its linking number with the knot is the twist: summed
over the columns, the signed number of times that the rows passed on the way go over the column.

## Main definitions

* `LowDimensionalTopology.GridJoin.rowCross`: how often a row passes over a gap.
* `LowDimensionalTopology.GridJoin.twist`: the twist.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n]

/-- The algebraic number of times that the row passes over the gap after a column. -/
def rowCross (G : Grid.Diagram n) (g i : Fin n) : ℤ :=
  (if G.X.symm i ≤ g then 1 else 0) - if G.O.symm i ≤ g then 1 else 0

omit [NeZero n] in
/-- Over a gap the rows pass as often in the one direction as in the other. -/
theorem sum_rowCross (G : Grid.Diagram n) (g : Fin n) : ∑ i, rowCross G g i = 0 := by
  rw [← sub_self (∑ s : Fin n, if s ≤ g then (1 : ℤ) else 0)]
  simp only [rowCross, sum_sub_distrib]
  rw [Equiv.sum_comp G.X.symm fun s => if s ≤ g then (1 : ℤ) else 0,
    Equiv.sum_comp G.O.symm fun s => if s ≤ g then (1 : ℤ) else 0]

/-- The row of a level: a lifted level read on the rows. -/
def rowOfLevel (l : ℤ) : Fin n :=
  ⟨(l % n).toNat, by
    have h₁ := Int.emod_nonneg l (Int.natCast_ne_zero.2 (NeZero.ne n))
    have h₂ := Int.emod_lt_of_pos l (Int.natCast_pos.2 (Nat.pos_of_neZero n))
    omega⟩

/-- The twist of a rim: over the columns, upwards from a start at an `X` and downwards from one at
an `O`, the rows strictly between start and stop counted by the times they pass over the column. -/
def twist (G : Grid.Diagram n) (R : Matching.Rim n) : ℤ :=
  ∑ s, (if rowOfLevel (R.lo s) = G.X s then 1 else -1) *
    ∑ l ∈ Ioo (R.lo s) (R.hi s), rowCross G s (rowOfLevel l)

end LowDimensionalTopology.GridJoin
