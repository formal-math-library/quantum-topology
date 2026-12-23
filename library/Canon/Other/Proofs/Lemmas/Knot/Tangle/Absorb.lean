import Canon.Other.Proofs.Knot.Tangle.StrandTrace

/-!
# Absorbing one piece of strand into another

Where a maximum joins two pieces of strand, one is absorbed into the other.

## Main results

* `Canon.SlicedTangle.succAbove_absorb`: the piece that a piece becomes.
-/

namespace Canon.SlicedTangle

/-- Undoing the absorption of the piece `j` into `i`. -/
theorem succAbove_absorb {n : ℕ} (i j : Fin (n + 1)) (h : i ≠ j) (x : Fin (n + 1)) :
    j.succAbove (StrandTrace.absorb i j h x) = if x = j then i else x := by
  split_ifs with hx
  · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq h
    simp [StrandTrace.absorb, hx]
  · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx
    simp [StrandTrace.absorb, Fin.succAbove_ne]

end Canon.SlicedTangle
