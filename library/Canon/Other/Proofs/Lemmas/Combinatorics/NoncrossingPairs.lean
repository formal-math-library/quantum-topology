import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-!
# Pairs of neighbours in a noncrossing matching

In a matching of the points `0, …, m - 1` on a circle without two crossing pairs there are two
points that are matched to their successors.

## Main results

* `Canon.exists_two_adjacent_of_noncrossing`
-/

namespace Canon

variable {m : ℕ} {M : ℕ → ℕ}

/-- Inside a pair of a noncrossing matching two neighbours are matched. -/
private theorem exists_adjacent_inside (hinv : ∀ i < m, M (M i) = i) (hne : ∀ i < m, M i ≠ i)
    (hnc : ∀ i j, i < j → j < M i → M i < M j → M j < m → False) (hlt : ∀ i < m, M i < m) :
    ∀ k i, i < m → i < M i → M i - i ≤ k → ∃ j, i ≤ j ∧ j + 1 ≤ M i ∧ M j = j + 1 := by
  intro k
  induction k with
  | zero => intro i _ h1 h2; omega
  | succ k ih =>
    intro i hi h1 h2
    by_cases hadj : M i = i + 1
    · exact ⟨i, le_rfl, hadj.ge, hadj⟩
    have hj : i + 1 < m := by have := hlt i hi; omega
    have hjne := hne _ hj
    have hjm := hlt _ hj
    have hjinv := hinv _ hj
    rcases lt_trichotomy (M (i + 1)) (M i) with h | h | h
    · rcases lt_trichotomy (M (i + 1)) i with h' | h' | h'
      · -- the partner lies before the pair
        refine (hnc (M (i + 1)) i h' (by omega) ?_ (hlt i hi)).elim
        rw [hjinv]
        omega
      · rw [h'] at hjinv
        omega
      · obtain ⟨j, hj1, hj2, hj3⟩ := ih (i + 1) hj (by omega) (by omega)
        exact ⟨j, by omega, by omega, hj3⟩
    · have := hinv i hi
      rw [← h, hjinv] at this
      omega
    · exact (hnc i (i + 1) (by omega) (by omega) h hjm).elim

/-- A noncrossing matching of an even cycle has two points matched to their successors. -/
theorem exists_two_adjacent_of_noncrossing (hm : 2 ≤ m) (hlt : ∀ i < m, M i < m)
    (hinv : ∀ i < m, M (M i) = i) (hne : ∀ i < m, M i ≠ i)
    (hnc : ∀ i j, i < j → j < M i → M i < M j → M j < m → False) :
    ∃ i j, i < m ∧ j < m ∧ i ≠ j ∧ M i = (i + 1) % m ∧ M j = (j + 1) % m := by
  have h0 : 0 < M 0 := Nat.pos_of_ne_zero (hne 0 (by omega))
  have h0m := hlt 0 (by omega)
  have h00 := hinv 0 (by omega)
  obtain ⟨j, -, hj2, hj3⟩ := exists_adjacent_inside hinv hne hnc hlt m 0 (by omega) h0 (by omega)
  by_cases hlast : M 0 = m - 1
  · refine ⟨j, m - 1, by omega, by omega, by omega, ?_, ?_⟩
    · rw [hj3, Nat.mod_eq_of_lt (by omega)]
    · rw [← hlast, h00, hlast, show m - 1 + 1 = m by omega, Nat.mod_self]
  -- the pair of the point after the partner of zero
  have hk : M 0 + 1 < m := by omega
  have hkne := hne _ hk
  have hkm := hlt _ hk
  have hkinv := hinv _ hk
  have hk0 : M 0 + 1 < M (M 0 + 1) := by
    rcases lt_trichotomy (M (M 0 + 1)) (M 0 + 1) with h | h | h
    · rcases Nat.eq_zero_or_pos (M (M 0 + 1)) with h' | h'
      · rw [h'] at hkinv
        omega
      rcases lt_trichotomy (M (M 0 + 1)) (M 0) with h'' | h'' | h''
      · exact (hnc 0 (M (M 0 + 1)) h' h'' (by omega) (by omega)).elim
      · rw [h'', h00] at hkinv
        omega
      · omega
    · exact absurd h hkne
    · exact h
  obtain ⟨l, hl1, hl2, hl3⟩ :=
    exists_adjacent_inside hinv hne hnc hlt m _ hk hk0 (by omega)
  refine ⟨j, l, by omega, by omega, by omega, ?_, ?_⟩
  · rw [hj3, Nat.mod_eq_of_lt (by omega)]
  · rw [hl3, Nat.mod_eq_of_lt (by omega)]

end Canon
