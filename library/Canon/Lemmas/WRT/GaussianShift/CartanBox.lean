/-
The shifted box of the root lattice of `sl_n` in orthogonal coordinates.
-/
import Canon.Lemmas.WRT.GaussianShift.Cartan
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Cast

/-!
# Weights in the coordinates of the orthogonal vectors `h_j`

In the coordinates of `h_j = diag (1, …, 1, -(j + 1), 0, …)` the Weyl vector of `sl_n` has all
entries one half, so `ρ + ∑ a_j h_j` is the point `a + 1 / 2`. The exponent of the twist there is
`∑ T_j (a_j² + a_j)` with the triangular numbers `T_j = (j + 1) (j + 2) / 2`, and the values on the
simple coroots are `(i + 2) t_i - i t_(i - 1)`.

## Main results

* `MvPolynomial.sum_cartanVector_mul`
* `MvPolynomial.sum_half_cartanVector`
* `MvPolynomial.sum_sq_boxPoint_sub`
* `MvPolynomial.sum_cartanVector_mul_sub_succ`
-/

noncomputable section

open Finset

namespace MvPolynomial

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The vectors `h_j` are orthogonal, of squared lengths `(j + 1) (j + 2)`. -/
theorem sum_cartanVector_mul (j k : Fin (n - 1)) :
    ∑ i : Fin n, cartanVector K i j * cartanVector K i k =
      if j = k then ((((j : ℕ) + 1) * ((j : ℕ) + 2) : ℕ) : K) else 0 := by
  set f : ℕ → ℕ → K := fun a i =>
    if i ≤ a then 1 else if i = a + 1 then -((a : K) + 1) else 0
  have hsum : ∀ a b : ℕ, a ≤ b → ∀ m, b + 1 < m → ∑ i ∈ range m, f a i * f b i =
      if a = b then (((a + 1) * (a + 2) : ℕ) : K) else 0 := fun a b hab m hm => by
    rw [← sum_range_add_sum_Ico _ (show a + 2 ≤ m by omega), sum_range_succ,
      sum_congr rfl fun i hi => show f a i * f b i = 1 by
        have := mem_range.1 hi
        simp only [f, show i ≤ a by omega, show i ≤ b by omega, if_true, one_mul],
      sum_eq_zero (s := Ico (a + 2) m) fun i hi => by
        have := (mem_Ico.1 hi).1
        simp only [f, show ¬ i ≤ a by omega, show i ≠ a + 1 by omega, if_false, zero_mul],
      add_zero, sum_const, card_range, nsmul_eq_mul, mul_one]
    rcases hab.lt_or_eq with h | rfl
    · simp only [f, show ¬ a + 1 ≤ a by omega, show a + 1 ≤ b by omega, if_true, if_false, h.ne]
      push_cast
      ring
    · simp only [f, show ¬ a + 1 ≤ a by omega, if_true, if_false]
      push_cast
      ring
  have hj := j.isLt
  have hk := k.isLt
  rw [show ∑ i : Fin n, cartanVector K i j * cartanVector K i k =
    ∑ i ∈ range n, f j i * f k i from (Fin.sum_univ_eq_sum_range (fun i => f j i * f k i) n)]
  rcases le_total (j : ℕ) k with h | h
  · rw [hsum j k h n (by omega)]
    simp [Fin.ext_iff]
  · simp only [mul_comm (f (j : ℕ) _)]
    rw [hsum k j h n (by omega)]
    by_cases he : (j : ℕ) = k
    · simp [Fin.ext_iff, he]
    · rw [if_neg (Ne.symm he), if_neg fun e => he (congrArg Fin.val e)]

/-- Half the sum of the vectors `h_j` is the Weyl vector. -/
theorem sum_half_cartanVector (i : Fin n) :
    ∑ j, (2 : K)⁻¹ * cartanVector K i j = ((n : K) - 1) / 2 - (i : ℕ) := by
  have hsum : ∀ m (a : ℕ), a ≤ m → ∑ j ∈ range m,
      (if a ≤ j then (1 : K) else if a = j + 1 then -((j : K) + 1) else 0) =
        (m : K) - 2 * a := fun m => by
    induction m with
    | zero => intro a ha; simp [show a = 0 by omega]
    | succ m ih =>
      intro a ha
      rw [sum_range_succ]
      rcases Nat.lt_or_eq_of_le ha with h | rfl
      · rw [ih a (by omega), if_pos (by omega : a ≤ m)]
        push_cast; ring
      · rw [sum_eq_zero fun j hj => by
          have := mem_range.1 hj
          rw [if_neg (by omega : ¬ m + 1 ≤ j), if_neg (by omega : m + 1 ≠ j + 1)],
          if_neg (by omega : ¬ m + 1 ≤ m), if_pos rfl]
        push_cast; ring
  have h : n - 1 + 1 = n := by have := i.pos; omega
  rw [← mul_sum, show ∑ j, cartanVector K i j =
    ∑ j ∈ range (n - 1), (if (i : ℕ) ≤ j then (1 : K) else if (i : ℕ) = j + 1 then
      -((j : K) + 1) else 0) from Fin.sum_univ_eq_sum_range
        (fun j => if (i : ℕ) ≤ j then (1 : K) else if (i : ℕ) = j + 1 then -((j : K) + 1) else 0)
        (n - 1),
    hsum _ _ (by have := i.isLt; omega)]
  rw [show (n : K) = ((n - 1 : ℕ) : K) + 1 by exact_mod_cast h.symm]
  ring

omit [CharZero K] in
/-- The squared length of a combination of the vectors `h_j`. -/
theorem sum_sq_cartanCombination (t : Fin (n - 1) → K) :
    ∑ i : Fin n, (∑ j, t j * cartanVector K i j) ^ 2 =
      ∑ j, t j ^ 2 * ((((j : ℕ) + 1) * ((j : ℕ) + 2) : ℕ) : K) := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, sum_eq_single j]
  · simp only [mul_mul_mul_comm (t j), ← mul_sum, sum_cartanVector_mul, if_true]
  · intro k _ hk
    simp only [mul_mul_mul_comm (t j), ← mul_sum, sum_cartanVector_mul, if_neg (Ne.symm hk),
      mul_zero]
  · simp

/-- **The exponent of the twist at the point `ρ + ∑ a_j h_j`**: half the difference of the squared
lengths of this point and of `ρ` is a sum of integers `T_j (a_j² + a_j)`. -/
theorem sum_sq_boxPoint_sub (a : Fin (n - 1) → ℤ) :
    ((∑ i : Fin n, (∑ j, ((a j : K) + 2⁻¹) * cartanVector K i j) ^ 2) -
        ∑ i : Fin n, (∑ j, (2 : K)⁻¹ * cartanVector K i j) ^ 2) / 2 =
      ((∑ j : Fin (n - 1),
        (((j : ℕ) + 2).choose 2 * a j ^ 2 + ((j : ℕ) + 2).choose 2 * a j) : ℤ) : K) := by
  rw [sum_sq_cartanCombination, sum_sq_cartanCombination, ← sum_sub_distrib, sum_div,
    Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  rw [Nat.cast_choose_two]
  push_cast
  ring

omit [CharZero K] in
/-- The values on the simple coroots of a combination of the vectors `h_j`. -/
theorem sum_cartanVector_mul_sub_succ (i : Fin (n - 1)) (t : Fin (n - 1) → K) :
    ∑ j, t j * cartanVector K ⟨i, by omega⟩ j - ∑ j, t j * cartanVector K ⟨i + 1, by omega⟩ j =
      ((i : ℕ) + 2) * t i -
        if h : (i : ℕ) = 0 then 0 else (i : ℕ) * t ⟨i - 1, by omega⟩ := by
  rw [← sum_sub_distrib, ← add_sum_erase univ _ (mem_univ i)]
  simp only [cartanVector, le_refl, if_true, add_le_iff_nonpos_right, Nat.one_ne_zero,
    nonpos_iff_eq_zero, if_false]
  split_ifs with h
  · rw [sum_eq_zero fun j hj => ?_]
    · ring
    · have hji : (j : ℕ) ≠ i := fun e => (mem_erase.1 hj).1 (Fin.ext e)
      simp [show (i : ℕ) ≤ j by omega, show (i : ℕ) + 1 ≤ j by omega]
  · rw [sum_eq_single (⟨i - 1, by omega⟩ : Fin (n - 1))]
    · dsimp only
      rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
        Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h)]
      push_cast
      ring
    · intro j hj hne
      have hji : (j : ℕ) ≠ i := fun e => (mem_erase.1 hj).1 (Fin.ext e)
      have hj1 : (j : ℕ) ≠ i - 1 := fun e => hne (Fin.ext e)
      rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
      · simp [show ¬ (i : ℕ) ≤ j by omega, show ¬ (i : ℕ) + 1 ≤ j by omega,
          show (i : ℕ) ≠ j + 1 by omega, hji.symm]
      · simp [show (i : ℕ) ≤ j by omega, show (i : ℕ) + 1 ≤ j by omega]
    · intro hmem
      refine absurd (mem_erase.2 ⟨fun e => ?_, mem_univ _⟩) hmem
      have := congrArg Fin.val e
      dsimp only at this
      omega

end MvPolynomial

end
