/-
Arithmetic of indices used with the fusion rules of the metaplectic modular categories.
-/
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Index arithmetic for the fusion rules of `SO(N)₂`

For `N = 2 r + 1` and indices between `1` and `r`, the indices `min (i + j) (N - i - j)` and
`|i - j|` that occur in the product of two objects of dimension two are described by linear
relations between `i`, `j` and the third index.  In that form the symmetry of the rules under
permutations of the three indices is visible.
-/

namespace Metaplectic

/-- For `1 ≤ k ≤ r`, the index `min (i + j) (2 r + 1 - i - j)` equals `k` exactly when
`k = i + j` or `i + j + k = 2 r + 1`; the two cases exclude each other. -/
theorem ite_min_eq {r i j k : ℕ} (hk : 1 ≤ k ∧ k ≤ r) :
    (if min (i + j) (2 * r + 1 - i - j) = k then 1 else 0) =
      (if k = i + j then 1 else 0) + if i + j + k = 2 * r + 1 then 1 else 0 := by
  split_ifs <;> omega

/-- The case `i = j` of `Metaplectic.ite_min_eq`, with `2 * i` written for `i + i`. -/
theorem ite_min_two_mul_eq {r i k : ℕ} (hk : 1 ≤ k ∧ k ≤ r) :
    (if min (2 * i) (2 * r + 1 - 2 * i) = k then 1 else 0) =
      (if k = i + i then 1 else 0) + if i + i + k = 2 * r + 1 then 1 else 0 := by
  split_ifs <;> omega

/-- For `1 ≤ k`, the distance `|i - j|` equals `k` exactly when `i = j + k` or `j = i + k`;
the two cases exclude each other. -/
theorem ite_dist_eq {i j k : ℕ} (hk : 1 ≤ k) :
    (if Nat.dist i j = k then 1 else 0) =
      (if i = j + k then 1 else 0) + if j = i + k then 1 else 0 := by
  unfold Nat.dist
  split_ifs <;> omega

/-- The number of the relations `k = i + j`, `i + j + k = n`, `i = j + k`, `j = i + k` that
hold does not change when `j` and `k` are exchanged. -/
theorem ite_relations_swap (i j k n : ℕ) :
    (if k = i + j then 1 else 0) + (if i + j + k = n then 1 else 0) +
        (if i = j + k then 1 else 0) + (if j = i + k then 1 else 0) =
      (if j = i + k then 1 else 0) + (if i + k + j = n then 1 else 0) +
        (if i = k + j then 1 else 0) + if k = i + j then 1 else 0 := by
  rw [add_right_comm i k j, add_comm k j]
  ring

end Metaplectic
