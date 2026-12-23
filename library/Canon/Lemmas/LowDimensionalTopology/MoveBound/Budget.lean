/-
The arithmetic of the polynomial bound on Reidemeister moves for the unknot.
-/
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The budget of Lackenby's bound

Grids of size at most `8 c` are met on the way.  A round costs `O(n ^ 3)` moves, `O(n ^ 6)` rounds
halve the weight, the first weight is `2 ^ O(n ^ 2)` and the end takes `O(n ^ 8)` steps: all
together `(236 c) ^ 11` moves suffice as soon as the constants fit under `236 ^ 11`.

## Main results

* `LowDimensionalTopology.budget_le`: the number of moves.
-/

namespace LowDimensionalTopology

/-- The moves of the descent and of the way to its start fit in `(236 c) ^ 11`. -/
theorem budget_le {c n C Q L E I a b K e i : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 8 * c)
    (hC : C ≤ a * n ^ 3) (hQ : Q ≤ b * n ^ 6) (hL : L ≤ K * n ^ 2) (hE : E ≤ e * n ^ 8)
    (hI : I ≤ i * c ^ 11) (hconst : a * (b * K + 1 + e) * 8 ^ 11 + i ≤ 236 ^ 11) :
    I + C * (Q * L + 1 + E) ≤ (236 * c) ^ 11 := by
  have h8 : Q * L + 1 + E ≤ (b * K + 1 + e) * n ^ 8 := by
    have hQL : Q * L ≤ b * K * n ^ 8 :=
      calc Q * L ≤ (b * n ^ 6) * (K * n ^ 2) := Nat.mul_le_mul hQ hL
        _ = b * K * n ^ 8 := by ring
    have h1 : 1 ≤ n ^ 8 := Nat.one_le_pow 8 n hn
    calc Q * L + 1 + E ≤ b * K * n ^ 8 + n ^ 8 + e * n ^ 8 :=
          Nat.add_le_add (Nat.add_le_add hQL h1) hE
      _ = (b * K + 1 + e) * n ^ 8 := by ring
  calc I + C * (Q * L + 1 + E)
      ≤ i * c ^ 11 + (a * n ^ 3) * ((b * K + 1 + e) * n ^ 8) :=
        Nat.add_le_add hI (Nat.mul_le_mul hC h8)
    _ = i * c ^ 11 + a * (b * K + 1 + e) * n ^ 11 := by ring
    _ ≤ i * c ^ 11 + a * (b * K + 1 + e) * (8 * c) ^ 11 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn' 11)) _
    _ = (a * (b * K + 1 + e) * 8 ^ 11 + i) * c ^ 11 := by rw [mul_pow]; ring
    _ ≤ 236 ^ 11 * c ^ 11 := Nat.mul_le_mul_right _ hconst
    _ = (236 * c) ^ 11 := (mul_pow 236 c 11).symm

end LowDimensionalTopology
