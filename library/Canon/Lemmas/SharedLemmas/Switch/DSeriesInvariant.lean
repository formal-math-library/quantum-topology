import Canon.AffineSl2.ModularInvariant
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The matrix of type `D` is a modular invariant

The reflection `a ↦ k - a` of the labels changes the entries of the matrix `S` by signs. Hence the
product of the matrix of type `D` with `S` is `S` with factors that are symmetric in the two labels,
so it is a symmetric matrix, and the two matrices commute.

## Main results

* `AffineSl2.isModularInvariant_dSeriesMatrix_switched`: the matrix of type `D` is a modular
  invariant at every positive even level.
-/

open Matrix

namespace SharedLemmas.DSeries

open AffineSl2

variable {k : ℕ}

/-- The matrix `S` is symmetric. -/
theorem transpose_sMatrix (k : ℕ) : (sMatrix k)ᵀ = sMatrix k := by
  ext a b
  simp only [sMatrix, transpose_apply, of_apply, mul_comm ((b : ℝ) + 1)]

/-- The reflection of a label changes the entries of `S` by a sign. -/
theorem sMatrix_rev_apply (a b : Fin (k + 1)) :
    sMatrix k a.rev b = (-1) ^ (b : ℕ) * sMatrix k a b := by
  have ha : ((a.rev : ℕ) : ℝ) = k - a := by
    rw [Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub a.is_le]
  have h : Real.pi * ((((a.rev : ℕ) : ℝ) + 1) * ((b : ℕ) + 1)) / (k + 2) =
      ((b + 1 : ℕ) : ℝ) * Real.pi - Real.pi * (((a : ℕ) + 1) * ((b : ℕ) + 1)) / (k + 2) := by
    rw [ha]; push_cast; field_simp; ring
  simp only [sMatrix, of_apply, h, Real.sin_nat_mul_pi_sub]
  push_cast
  ring

/-- The matrix of type `D` is symmetric at even levels. -/
theorem transpose_dSeriesMatrix (hk : Even k) : (dSeriesMatrix k)ᵀ = dSeriesMatrix k := by
  ext a b
  rw [Nat.even_iff] at hk
  simp only [dSeriesMatrix, transpose_apply, of_apply, Fin.ext_iff, Nat.even_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The product of the matrix of type `D` with another matrix: its rows at even labels are sums of
two reflected rows if `4 ∣ k`, and otherwise its rows at odd labels are reflected. -/
theorem dSeriesMatrix_mul_apply (hk : Even k) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (a b : Fin (k + 1)) :
    (dSeriesMatrix k * M) a b = if 4 ∣ k then (if Even (a : ℕ) then M a b + M a.rev b else 0)
      else if Even (a : ℕ) then M a b else M a.rev b := by
  have hrev (c : Fin (k + 1)) : (a : ℕ) + c = k ↔ a.rev = c := by
    rw [Fin.ext_iff, Fin.val_rev]; omega
  rw [Nat.even_iff] at hk
  rw [mul_apply]
  by_cases h4 : 4 ∣ k <;> by_cases ha : Even (a : ℕ)
  · have hD (c : Fin (k + 1)) : dSeriesMatrix k a c =
        (if a = c then 1 else 0) + if a.rev = c then 1 else 0 := by
      rw [Nat.even_iff] at ha
      simp only [dSeriesMatrix, of_apply, if_pos h4, ← hrev, Fin.ext_iff, Nat.even_iff]
      split_ifs <;> first | rfl | (exfalso; omega) | norm_num
    simp [hD, add_mul, Finset.sum_add_distrib, h4, ha]
  · simp [dSeriesMatrix, h4, ha]
  · simp [dSeriesMatrix, h4, ha]
  · simp [dSeriesMatrix, h4, ha, hrev]

/-- The product of the matrix of type `D` with `S` is symmetric. -/
theorem transpose_dSeriesMatrix_mul_sMatrix (hk : Even k) :
    (dSeriesMatrix k * sMatrix k)ᵀ = dSeriesMatrix k * sMatrix k := by
  ext a b
  have hS : sMatrix k b a = sMatrix k a b := congrFun₂ (transpose_sMatrix k) a b
  simp only [transpose_apply, dSeriesMatrix_mul_apply hk, sMatrix_rev_apply, hS]
  rcases Nat.even_or_odd (a : ℕ) with ha | ha <;> rcases Nat.even_or_odd (b : ℕ) with hb | hb <;>
    simp [ha, hb, ha.neg_one_pow, hb.neg_one_pow, Nat.not_even_iff_odd.2]

/-- Two labels with sum `k` have the same phase in `T` if `4` divides `k - 2a`. -/
theorem tMatrix_phase_eq {a b : ℕ} (hab : a + b = k) (h : (4 : ℤ) ∣ k - 2 * a) :
    Complex.exp (2 * Real.pi * Complex.I * ((b + 1) ^ 2 / (4 * (k + 2)) - 1 / 8)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a + 1) ^ 2 / (4 * (k + 2)) - 1 / 8)) := by
  obtain ⟨t, ht⟩ := h
  have hk : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  have hb : (b : ℂ) = k - a := by rw [← hab]; push_cast; ring
  have ht' : (k : ℂ) - 2 * a = 4 * t := by exact_mod_cast ht
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨t, ?_⟩
  rw [hb]
  field_simp
  linear_combination 8 * (k + 2) * ht'

end SharedLemmas.DSeries

namespace AffineSl2

open SharedLemmas.DSeries

/-- **Type D.** At every positive even level the matrix of type `D_{k/2+2}` is a modular invariant.
The proof works with the matrix itself: its product with `S` is a symmetric matrix. -/
theorem isModularInvariant_dSeriesMatrix_switched (k : ℕ) (hk : 2 ≤ k) (heven : Even k) :
    IsModularInvariant k (dSeriesMatrix k) where
  exists_natCast a b := by
    simp only [dSeriesMatrix, of_apply]
    split_ifs
    exacts [⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩,
      ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩]
  vacuum := by
    have : ¬ 0 = k := by omega
    simp [dSeriesMatrix, this]
  mul_sMatrix := by
    rw [← transpose_dSeriesMatrix_mul_sMatrix heven, transpose_mul, transpose_sMatrix,
      transpose_dSeriesMatrix heven]
  mul_tMatrix := by
    ext a b
    rw [tMatrix, mul_diagonal, diagonal_mul, mul_comm]
    rcases eq_or_ne (dSeriesMatrix k a b) 0 with h | h
    · rw [h, mul_zero, mul_zero]
    rcases eq_or_ne a b with rfl | hab
    · rfl
    · rw [Nat.even_iff] at heven
      rw [tMatrix_phase_eq (a := a) (b := b)] <;>
        simp only [dSeriesMatrix, of_apply, if_neg hab, Nat.even_iff] at h <;>
        split_ifs at h <;> first | omega | simp at h

end AffineSl2
