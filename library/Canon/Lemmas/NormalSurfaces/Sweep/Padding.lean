/-
Finitely many values in their order, spread symmetrically over a longer row of places.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Symmetric padding of a sorted set

A set of `n + 1` values is read in increasing order at the places `0, …, 2 M + 1` by an index that
keeps the two ends, goes up by at most one and commutes with reversing the order.  So a row of
places on an edge can be read in both directions.

## Main definitions

* `NormalSurfaces.padIndex`: the index.
* `NormalSurfaces.sortedNth`: the values in increasing order.
-/

namespace NormalSurfaces

/-- The index of the value at the place `k` of `2 M + 2` places, for values numbered up to `n`. -/
def padIndex (n M k : ℕ) : ℕ :=
  if k ≤ M then min k (n / 2) else n - min (2 * M + 1 - k) (n / 2)

/-- The first place has the first value. -/
@[simp]
theorem padIndex_zero (n M : ℕ) : padIndex n M 0 = 0 := by simp [padIndex]

/-- The last place has the last value. -/
theorem padIndex_last (n M : ℕ) : padIndex n M (2 * M + 1) = n := by
  rw [padIndex, if_neg (by omega)]; simp

/-- The index is at most the last. -/
theorem padIndex_le (n M k : ℕ) : padIndex n M k ≤ n := by
  unfold padIndex; split_ifs <;> omega

/-- Reversing the places reverses the index. -/
theorem padIndex_reverse {n M i j : ℕ} (h : i + j = 2 * M + 1) :
    padIndex n M j = n - padIndex n M i := by
  unfold padIndex; split_ifs <;> omega

/-- The index does not go down. -/
theorem monotone_padIndex (n M : ℕ) : Monotone (padIndex n M) := by
  intro i j h; unfold padIndex; split_ifs <;> omega

/-- From one place to the next the index goes up by one at most. -/
theorem padIndex_succ_le {n M : ℕ} (h : n ≤ 2 * M + 1) (k : ℕ) :
    padIndex n M (k + 1) ≤ padIndex n M k + 1 := by
  unfold padIndex; split_ifs <;> omega

/-- An inner place has an inner index, if there is one. -/
theorem padIndex_mem_Ioo {n M k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ 2 * M) :
    0 < padIndex n M k ∧ padIndex n M k < n := by
  unfold padIndex; split_ifs <;> omega

/-- Every index occurs. -/
theorem exists_padIndex_eq {n M i : ℕ} (h : n ≤ 2 * M + 1) (hi : i ≤ n) :
    ∃ k ≤ 2 * M + 1, padIndex n M k = i := by
  by_cases h' : i ≤ n / 2
  · exact ⟨i, by omega, by rw [padIndex, if_pos (by omega)]; omega⟩
  · exact ⟨2 * M + 1 - (n - i), by omega, by rw [padIndex, if_neg (by omega)]; omega⟩

/-- Every step of the index occurs between neighbouring places. -/
theorem exists_padIndex_succ {n M i : ℕ} (h : n ≤ 2 * M + 1) (hi : i < n) :
    ∃ k ≤ 2 * M, padIndex n M k = i ∧ padIndex n M (k + 1) = i + 1 := by
  have hlast : i < padIndex n M (2 * M + 1) := by rwa [padIndex_last]
  have hex : ∃ k, i < padIndex n M k := ⟨_, hlast⟩
  have h₁ := Nat.find_spec hex
  have hle : Nat.find hex ≤ 2 * M + 1 := Nat.find_le hlast
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun e => by rw [e] at h₁; simp at h₁
  have h₂ : ¬i < padIndex n M k := Nat.find_min hex (by omega)
  rw [hk] at h₁
  have := padIndex_succ_le h k
  exact ⟨k, by omega, by omega, by omega⟩

/-- The value with number `i` of a finite set of reals, in increasing order from number `0`. -/
noncomputable def sortedNth (s : Finset ℝ) (i : ℕ) : ℝ :=
  if h : i < s.card then s.orderEmbOfFin rfl ⟨i, h⟩ else 0

/-- A numbered value is in the set. -/
theorem sortedNth_mem {s : Finset ℝ} {i : ℕ} (h : i < s.card) : sortedNth s i ∈ s := by
  rw [sortedNth, dif_pos h]; exact Finset.orderEmbOfFin_mem _ _ _

/-- The only value of a single point. -/
@[simp]
theorem sortedNth_singleton (x : ℝ) : sortedNth {x} 0 = x :=
  Finset.mem_singleton.1 (sortedNth_mem (by simp))

/-- The values go up with the numbers. -/
theorem sortedNth_lt {s : Finset ℝ} {i j : ℕ} (hij : i < j) (hj : j < s.card) :
    sortedNth s i < sortedNth s j := by
  rw [sortedNth, dif_pos (hij.trans hj), sortedNth, dif_pos hj]
  exact (s.orderEmbOfFin rfl).strictMono hij

/-- Every value has a number. -/
theorem exists_sortedNth_eq {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) :
    ∃ i < s.card, sortedNth s i = x := by
  obtain ⟨i, hi⟩ : x ∈ Set.range (s.orderEmbOfFin rfl) := by simpa using hx
  exact ⟨i, i.2, by rw [sortedNth, dif_pos i.2]; exact hi⟩

/-- No value lies between two values with successive numbers. -/
theorem not_sortedNth_between {s : Finset ℝ} {i : ℕ} (hi : i + 1 < s.card) {x : ℝ} (hx : x ∈ s) :
    x ≤ sortedNth s i ∨ sortedNth s (i + 1) ≤ x := by
  obtain ⟨j, hj, rfl⟩ := exists_sortedNth_eq hx
  rcases lt_trichotomy j i with h | rfl | h
  · exact .inl (sortedNth_lt h (by omega)).le
  · exact .inl le_rfl
  · refine .inr ?_
    rcases (Nat.succ_le_iff.2 h).eq_or_lt with h | h
    · subst h; exact le_rfl
    · exact (sortedNth_lt h hj).le

/-- Reflecting the set reflects the numbering. -/
theorem sortedNth_image_sub {s : Finset ℝ} (c : ℝ) {i : ℕ} (hi : i < s.card) :
    sortedNth (s.image (c - ·)) (s.card - 1 - i) = c - sortedNth s i := by
  have hcard : (s.image (c - ·)).card = s.card :=
    Finset.card_image_of_injective _ sub_right_injective
  let f : Fin (s.image (c - ·)).card → ℝ := fun j => c - sortedNth s (s.card - 1 - j)
  have hf := Finset.orderEmbOfFin_unique (s := s.image (c - ·)) rfl (f := f)
    (fun j => Finset.mem_image_of_mem _ (sortedNth_mem (by omega)))
    (fun j k h => sub_lt_sub_left (sortedNth_lt (by
      have := k.2; have : (j : ℕ) < k := h; omega) (by omega)) c)
  rw [sortedNth, dif_pos (by omega), ← congrFun hf]
  simp only [f]
  rw [show s.card - 1 - (s.card - 1 - i) = i by omega]

end NormalSurfaces
