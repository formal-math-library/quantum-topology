import Canon.Lemmas.ModularInvariant.SlTwo.Invariant

/-!
# Invariance of the exceptional candidates

Every value of the kernel `sin (π x / n)` is an integer combination of the values at
`0 ≤ j ≤ n / 2`. For `n = 12, 18, 30` commutation with the kernel thus becomes a finite
computation with integers; at `n = 18` it also uses `sin (π / 2) = 2 sin (π / 6)`.

## Main results

* `ModularInvariant.SlTwo.isInvariant_candE6`, `ModularInvariant.SlTwo.isInvariant_candE7`,
  `ModularInvariant.SlTwo.isInvariant_candE8`: the exceptional candidates are invariants.
-/

open Finset

namespace ModularInvariant.SlTwo

/-- The coefficient of the value at `j ≤ n / 2` in the value at `x` of the kernel. -/
def coord (n : ℕ) (x : ℤ) (j : ℕ) : ℤ :=
  if min (fold n x) (n - fold n x) = j then sgn n x else 0

/-- A value of the kernel as a combination of those on the first half of the labels. -/
theorem sn_eq_sum_coord {n : ℕ} (hn : n ≠ 0) (x : ℤ) :
    sn n x = ∑ j ∈ range (n / 2 + 1), (coord n x j : ℝ) * sn n j := by
  have hle := fold_le hn x
  rw [sum_eq_single (min (fold n x) (n - fold n x))]
  · rw [coord, if_pos rfl, sn_eq hn x]
    rcases le_total (fold n x) (n - fold n x) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      congr 1
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      unfold sn
      rw [← Real.sin_pi_sub]
      congr 1
      push_cast [Nat.cast_sub hle]
      field_simp
  · intro j _ hj
    simp [coord, Ne.symm hj]
  · intro h
    exact absurd (mem_range.2 (by omega)) h

/-- The coefficient at `j` of the defect of commutation at `(a, b)`. -/
def defect (n : ℕ) (Z : ℕ → ℕ → ℤ) (a b j : ℕ) : ℤ :=
  (∑ c ∈ (Ioo 0 n).filter fun c => Z c b ≠ 0, coord n ((a : ℤ) * c) j * Z c b) -
    ∑ c ∈ (Ioo 0 n).filter fun c => Z a c ≠ 0, Z a c * coord n ((c : ℤ) * b) j

/-- The defect of commutation as a combination of kernel values. -/
theorem sum_defect_mul {n : ℕ} (hn : n ≠ 0) (Z : ℕ → ℕ → ℤ) (a b : ℕ) :
    ∑ j ∈ range (n / 2 + 1), (defect n Z a b j : ℝ) * sn n j =
      (∑ c ∈ Ioo 0 n, sn n ((a : ℤ) * c) * Z c b) -
        ∑ c ∈ Ioo 0 n, (Z a c : ℝ) * sn n ((c : ℤ) * b) := by
  simp only [defect, Int.cast_sub, Int.cast_sum, Int.cast_mul, sub_mul, sum_sub_distrib, sum_mul]
  congr 1
  · rw [sum_comm, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : Z c b = 0
    · simp [h]
    · rw [if_pos h, sn_eq_sum_coord hn ((a : ℤ) * c), sum_mul]
      exact sum_congr rfl fun j _ => by ring
  · rw [sum_comm, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : Z a c = 0
    · simp [h]
    · rw [if_pos h, sn_eq_sum_coord hn ((c : ℤ) * b), mul_sum]
      exact sum_congr rfl fun j _ => by ring

/-- The finite conditions that make a candidate invariant. -/
theorem isInvariant_of_defect {n : ℕ} (hn : n ≠ 0) {Z : ℕ → ℕ → ℤ} (h₀ : ∀ a b, 0 ≤ Z a b)
    (h₁ : Z 1 1 = 1)
    (h₂ : ∀ a < n, ∀ b < n, Z a b ≠ 0 → (a * a) % (4 * n) = (b * b) % (4 * n))
    (h₃ : ∀ a < n, 0 < a → ∀ b < n, 0 < b →
      ∑ j ∈ range (n / 2 + 1), (defect n Z a b j : ℝ) * sn n j = 0) :
    IsInvariant n Z where
  nonneg := h₀
  vacuum := h₁
  sq_modEq a b _ ha _ hb h := h₂ a ha b hb h
  comm a b ha₀ ha hb₀ hb := by
    rw [← sub_eq_zero, ← sum_defect_mul hn]
    exact h₃ a ha ha₀ b hb hb₀

/-- An entry of a product of two indicator vectors is non-negative. -/
theorem block_nonneg (J K : Finset ℕ) (a b : ℕ) : 0 ≤ block J K a b := by
  unfold block; split_ifs <;> norm_num

/-- The candidate of type `E₆` is an invariant. -/
theorem isInvariant_candE6 : IsInvariant 12 candE6 := by
  have h : ∀ a < 12, 0 < a → ∀ b < 12, 0 < b → ∀ j < 7, defect 12 candE6 a b j = 0 := by
    decide +kernel
  refine isInvariant_of_defect (by norm_num) (fun a b => ?_) (by decide) (by decide +kernel)
    fun a ha ha₀ b hb hb₀ => sum_eq_zero fun j hj => ?_
  · unfold candE6
    linarith [block_nonneg {1, 7} {1, 7} a b, block_nonneg {4, 8} {4, 8} a b,
      block_nonneg {5, 11} {5, 11} a b]
  · rw [h a ha ha₀ b hb hb₀ j (mem_range.1 hj)]; simp

/-- The candidate of type `E₈` is an invariant. -/
theorem isInvariant_candE8 : IsInvariant 30 candE8 := by
  have h : ∀ a < 30, 0 < a → ∀ b < 30, 0 < b → ∀ j < 16, defect 30 candE8 a b j = 0 := by
    decide +kernel
  refine isInvariant_of_defect (by norm_num) (fun a b => ?_) (by decide) (by decide +kernel)
    fun a ha ha₀ b hb hb₀ => sum_eq_zero fun j hj => ?_
  · unfold candE8
    linarith [block_nonneg {1, 11, 19, 29} {1, 11, 19, 29} a b,
      block_nonneg {7, 13, 17, 23} {7, 13, 17, 23} a b]
  · rw [h a ha ha₀ b hb hb₀ j (mem_range.1 hj)]; simp

/-- The value at the middle label is twice that at a third of it. -/
theorem sn_eighteen_nine : sn 18 9 = 2 * sn 18 3 := by
  unfold sn
  rw [show Real.pi * ((9 : ℤ) : ℝ) / ((18 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring,
    show Real.pi * ((3 : ℤ) : ℝ) / ((18 : ℕ) : ℝ) = Real.pi / 6 by norm_num; ring,
    Real.sin_pi_div_two, Real.sin_pi_div_six]
  norm_num

/-- The candidate of type `E₇` is an invariant. -/
theorem isInvariant_candE7 : IsInvariant 18 candE7 := by
  have h : ∀ a < 18, 0 < a → ∀ b < 18, 0 < b →
      (∀ j ∈ range 10 \ {3, 9}, defect 18 candE7 a b j = 0) ∧
        defect 18 candE7 a b 3 + 2 * defect 18 candE7 a b 9 = 0 := by
    decide +kernel
  refine isInvariant_of_defect (by norm_num) (fun a b => ?_) (by decide) (by decide +kernel)
    fun a ha ha₀ b hb hb₀ => ?_
  · unfold candE7
    linarith [block_nonneg {1, 17} {1, 17} a b, block_nonneg {5, 13} {5, 13} a b,
      block_nonneg {7, 11} {7, 11} a b, block_nonneg {9} {9} a b,
      block_nonneg {3, 15} {9} a b, block_nonneg {9} {3, 15} a b]
  · obtain ⟨h0, h39⟩ := h a ha ha₀ b hb hb₀
    rw [← sum_subset (show ({3, 9} : Finset ℕ) ⊆ range (18 / 2 + 1) by decide) fun j hj hj' => by
      rw [h0 j (mem_sdiff.2 ⟨hj, hj'⟩)]; simp]
    rw [sum_pair (by norm_num)]
    have h39' : (defect 18 candE7 a b 3 : ℝ) + 2 * defect 18 candE7 a b 9 = 0 := by
      exact_mod_cast h39
    rw [show ((9 : ℕ) : ℤ) = 9 from rfl, show ((3 : ℕ) : ℤ) = 3 from rfl, sn_eighteen_nine]
    linear_combination sn 18 3 * h39'

end ModularInvariant.SlTwo
