import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Window

/-!
# The levels of a chain with the ends of the window

The middle levels of a chain and the two ends of the window cut the run into the slabs of the
chain, numbered from the bottom.

## Main definitions

* `Canon.Sutured.allLevels`

## Main results

* `Canon.Sutured.IsLevelChain.mem_Icc`, `Canon.Sutured.exists_mem_slab`
-/

noncomputable section

open Set

namespace Canon.Sutured

variable {K : Knot} {W : Window K} {P : Piece SphereThree}

/-- The levels of a chain with the ends of the window. -/
def allLevels (W : Window K) (n : ℕ) (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then W.low else if k ≤ n + 1 then t (k - 1) else W.high

/-- The levels of the chain among all. -/
theorem allLevels_succ (W : Window K) {n : ℕ} (t : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) :
    allLevels W n t (i + 1) = t i := by
  rw [allLevels, if_neg (Nat.succ_ne_zero i), if_pos (by omega), Nat.add_sub_cancel]

namespace IsLevelChain

variable {n : ℕ} {t : ℕ → ℝ}

/-- The levels increase. -/
theorem le_of_le (h : IsLevelChain W P n t) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : t i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (h.lt_succ k (by omega)).le

/-- The levels are middle levels of the window. -/
theorem mem_Ioo (h : IsLevelChain W P n t) {i : ℕ} (hi : i ≤ n) :
    t i ∈ Ioo W.bottom W.top :=
  ⟨h.bottom_lt.trans_le (h.le_of_le (Nat.zero_le i) hi), (h.le_of_le hi le_rfl).trans_lt h.lt_top⟩

/-- The levels lie between the ends of the window. -/
theorem mem_Icc (h : IsLevelChain W P n t) {i : ℕ} (hi : i ≤ n) : t i ∈ Icc W.low W.high :=
  Icc_subset_Icc W.low_lt_bottom.le W.top_lt_high.le (Ioo_subset_Icc_self (h.mem_Ioo hi))

/-- With the ends of the window they increase. -/
theorem allLevels_lt (h : IsLevelChain W P n t) {k : ℕ} (hk : k < n + 2) :
    allLevels W n t k < allLevels W n t (k + 1) := by
  unfold allLevels
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa using W.low_lt_bottom.trans h.bottom_lt
  · rw [if_neg (by omega), if_pos (by omega : k ≤ n + 1), if_neg (by omega)]
    by_cases hk1 : k + 1 ≤ n + 1
    · rw [if_pos hk1]
      have := h.lt_succ (k - 1) (by omega)
      rwa [show k - 1 + 1 = k from by omega] at this
    · rw [if_neg hk1, show k - 1 = n from by omega]
      exact h.lt_top.trans W.top_lt_high

/-- With the ends of the window they are monotone. -/
theorem allLevels_mono (h : IsLevelChain W P n t) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n + 2) :
    allLevels W n t i ≤ allLevels W n t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (h.allLevels_lt (by omega)).le

/-- The last level is the top end. -/
theorem allLevels_last : allLevels W n t (n + 2) = W.high := by
  simp [allLevels]

/-- All lie between the ends of the window. -/
theorem allLevels_mem (h : IsLevelChain W P n t) {k : ℕ} (hk : k ≤ n + 2) :
    allLevels W n t k ∈ Icc W.low W.high :=
  ⟨(h.allLevels_mono (Nat.zero_le k) hk).trans_eq' (by simp [allLevels]),
    (h.allLevels_mono hk le_rfl).trans_eq allLevels_last⟩

end IsLevelChain

/-- Each level between the ends lies in a slab. -/
theorem exists_mem_slab {n : ℕ} {t : ℕ → ℝ} {c : ℝ} (hc : c ∈ Icc W.low W.high) :
    ∃ k < n + 2, c ∈ Icc (allLevels W n t k) (allLevels W n t (k + 1)) := by
  have hex : ∃ k, c ≤ allLevels W n t (k + 1) :=
    ⟨n + 1, by rw [IsLevelChain.allLevels_last]; exact hc.2⟩
  refine ⟨Nat.find hex, (Nat.find_le (by rw [IsLevelChain.allLevels_last]; exact hc.2 :
    c ≤ allLevels W n t (n + 1 + 1))).trans_lt (by omega), ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0]; simpa [allLevels] using hc.1
  · have := Nat.find_min hex (Nat.sub_one_lt_of_lt h0)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex from by omega] at this
    exact (not_le.1 this).le

end Canon.Sutured

end
