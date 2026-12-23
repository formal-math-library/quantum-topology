import Mathlib.GroupTheory.Perm.Basic

/-!
# Transpositions of neighbours

The transposition of the two positions next to a generator of a braid group or a symmetric group.
-/

namespace Canon

/-- The transposition of `i` and `i + 1`. -/
def adjacentSwap {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩

end Canon
