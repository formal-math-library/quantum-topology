/-
Orthonormal rows in which a diagonal matrix is tridiagonal.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Orthonormal rows in which a diagonal matrix is tridiagonal

Let `R i`, for `i < k`, be orthonormal vectors in `ℝ^S`, where `S` has `k` elements, in which the
diagonal matrix of distinct numbers `lam c` is tridiagonal. Then the gradients of its eigenvalues in
the coordinates on the diagonal and next to it are linearly independent.

## Main results

* `StatementNotions.KhovanovFlow.sum_col_mul_col`: the columns are orthonormal.
* `StatementNotions.KhovanovFlow.mul_eq_zero_of_cut`: where an entry next to the diagonal is zero,
  every eigenvector lives on one side.
* `StatementNotions.KhovanovFlow.eq_zero_of_sum_mul_row`: independence of the gradients.
-/

open Finset

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} {lam x : ι → ℝ} {S : Finset ι} {R : ℕ → ι → ℝ} {c c' : ι} {i j m : ℕ}

section Orthonormal

variable (hR : ∀ i < S.card, ∀ j < S.card, ∑ c ∈ S, R i c * R j c = if i = j then 1 else 0)
include hR

/-- The columns of a square matrix with orthonormal rows are orthonormal. -/
theorem sum_col_mul_col [DecidableEq ι] (hc : c ∈ S) (hc' : c' ∈ S) :
    ∑ i ∈ range S.card, R i c * R i c' = if c = c' then 1 else 0 := by
  let M : Matrix (Fin S.card) S ℝ := .of fun i c => R i c
  have h : M * M.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [M, Fin.ext_iff, sum_attach S fun c => R i c * R j c] using hR i i.2 j j.2
  have h' := (Matrix.mul_eq_one_comm_of_equiv S.equivFin.symm).1 h
  have h2 := congrFun (congrFun h' ⟨c, hc⟩) ⟨c', hc'⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  simpa [M, sum_range] using h2

/-- The product of two matrices that are diagonal in the coordinates of `S`, in the basis of the
rows. -/
theorem sum_mul_row_mul_row (f g : ι → ℝ) (i j : ℕ) :
    ∑ m ∈ range S.card, (∑ c ∈ S, f c * (R i c * R m c)) * ∑ c ∈ S, g c * (R m c * R j c) =
      ∑ c ∈ S, f c * g c * (R i c * R j c) := by
  classical
  calc
    _ = ∑ c ∈ S, ∑ c' ∈ S, f c * g c' * (R i c * R j c') * ∑ m ∈ range S.card, R m c * R m c' := by
      simp_rw [sum_mul_sum, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun c' _ => sum_congr rfl fun m _ => by ring
    _ = _ := by
      refine sum_congr rfl fun c hc => ?_
      rw [sum_eq_single_of_mem c hc fun c' hc' h => ?_]
      · rw [sum_col_mul_col hR hc hc, if_pos rfl, mul_one]
      · rw [sum_col_mul_col hR hc hc', if_neg (Ne.symm h), mul_zero]

/-- The columns are eigenvectors. -/
theorem sum_mul_row (f : ι → ℝ) (hc : c ∈ S) (i : ℕ) :
    ∑ m ∈ range S.card, (∑ d ∈ S, f d * (R i d * R m d)) * R m c = f c * R i c := by
  classical
  simp_rw [sum_mul]
  rw [sum_comm, sum_eq_single_of_mem c hc fun d hd h => ?_]
  · rw [sum_congr rfl fun m _ => show f c * (R i c * R m c) * R m c =
      f c * R i c * (R m c * R m c) by ring, ← mul_sum, sum_col_mul_col hR hc hc, if_pos rfl,
      mul_one]
  · rw [sum_congr rfl fun m _ => show f d * (R i d * R m d) * R m c =
      f d * R i d * (R m d * R m c) by ring, ← mul_sum, sum_col_mul_col hR hd hc, if_neg h,
      mul_zero]

variable (hlam : Set.InjOn lam S)
  (hJ : ∀ i j, i + 2 ≤ j → j < S.card → ∑ c ∈ S, lam c * (R i c * R j c) = 0)
include hlam hJ

/-- Where an entry next to the diagonal is zero, every eigenvector lives on one side. -/
theorem mul_eq_zero_of_cut (hm : ∑ c ∈ S, lam c * (R m c * R (m + 1) c) = 0) (hi : i ≤ m)
    (hj : m < j) (hjS : j < S.card) (hc : c ∈ S) : R i c * R j c = 0 := by
  classical
  have hsub : range (m + 1) ⊆ range S.card := range_subset_range.2 (hj.trans hjS)
  have h0 (i) (hi : i ∈ range (m + 1)) (n) (hn : n ∈ range S.card) (hn' : n ∉ range (m + 1)) :
      ∑ c ∈ S, lam c * (R i c * R n c) = 0 := by
    rw [mem_range] at hi hn hn'
    by_cases h : i + 2 ≤ n
    · exact hJ i n h hn
    · obtain ⟨rfl, rfl⟩ : i = m ∧ n = m + 1 := by omega
      exact hm
  have h1 {c} (hc : c ∈ S) (i) (hi : i ∈ range (m + 1)) : lam c * R i c =
      ∑ n ∈ range (m + 1), (∑ d ∈ S, lam d * (R i d * R n d)) * R n c := by
    rw [← sum_mul_row hR lam hc]
    exact (sum_subset hsub fun n hn hn' => by rw [h0 i hi n hn hn', zero_mul]).symm
  have h2 {c'} (hc' : c' ∈ S) (hne : c' ≠ c) : ∑ i ∈ range (m + 1), R i c * R i c' = 0 := by
    have : lam c * ∑ i ∈ range (m + 1), R i c * R i c' =
        lam c' * ∑ i ∈ range (m + 1), R i c * R i c' := by
      rw [mul_sum, mul_sum, sum_congr rfl fun i hi => show lam c * (R i c * R i c') =
        (∑ n ∈ range (m + 1), (∑ d ∈ S, lam d * (R i d * R n d)) * R n c) * R i c' by
          rw [← h1 hc i hi]; ring, sum_congr rfl fun i hi => show lam c' * (R i c * R i c') =
        (∑ n ∈ range (m + 1), (∑ d ∈ S, lam d * (R i d * R n d)) * R n c') * R i c by
          rw [← h1 hc' i hi]; ring]
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun n _ => ?_
      simp_rw [← sum_mul]
      rw [sum_congr rfl fun d _ => show lam d * (R n d * R i d) = lam d * (R i d * R n d) by ring]
      ring
    by_contra h
    exact hne (hlam hc' hc (mul_right_cancel₀ h this.symm))
  have h3 : (∑ i ∈ range (m + 1), R i c * R i c) * R j c = 0 := by
    have : ∑ c' ∈ S, (∑ i ∈ range (m + 1), R i c * R i c') * R j c' = 0 := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [sum_congr rfl fun c' _ => mul_assoc (R i c) (R i c') (R j c'), ← mul_sum,
        hR i (mem_range.1 (hsub hi)) j hjS, if_neg, mul_zero]
      rw [mem_range] at hi
      omega
    rwa [sum_eq_single_of_mem c hc fun c' hc' h => by rw [h2 hc' h, zero_mul]] at this
  rcases mul_eq_zero.1 h3 with h | h
  · rw [sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h
    rw [mul_self_eq_zero.1 (h i (mem_range.2 (Nat.lt_succ_of_le hi))), zero_mul]
  · rw [h, mul_zero]

/-- **Independence of the gradients.** A diagonal matrix that has only zeros on the diagonal and
next to it, in the basis of the rows, is zero. -/
theorem eq_zero_of_sum_mul_row (h0 : ∀ i < S.card, ∑ c ∈ S, x c * (R i c * R i c) = 0)
    (h1 : ∀ i, i + 1 < S.card → ∑ c ∈ S, x c * (R i c * R (i + 1) c) = 0) (hc : c ∈ S) :
    x c = 0 := by
  classical
  have hsymm (f : ι → ℝ) (i j : ℕ) :
      ∑ c ∈ S, f c * (R i c * R j c) = ∑ c ∈ S, f c * (R j c * R i c) :=
    sum_congr rfl fun c _ => by ring
  have key (d) : ∀ i, i + d < S.card → ∑ c ∈ S, x c * (R i c * R (i + d) c) = 0 := by
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      match d, ihd with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | d + 2, ihd =>
        intro i
        induction i using Nat.strong_induction_on with
        | _ i ih =>
          intro hi
          have hL : ∑ c ∈ S, lam c * x c * (R i c * R (i + d + 1) c) = 0 := by
            rw [← sum_mul_row_mul_row hR]
            refine sum_eq_zero fun m hm => ?_
            rw [mem_range] at hm
            by_cases h : m + 2 ≤ i ∨ i + 2 ≤ m
            · have : ∑ c ∈ S, lam c * (R i c * R m c) = 0 := by
                rcases h with h | h
                · rw [hsymm]
                  exact hJ m i h (by omega)
                · exact hJ i m h hm
              rw [this, zero_mul]
            · have : ∑ c ∈ S, x c * (R m c * R (i + d + 1) c) = 0 := by
                obtain h | rfl | rfl : m + 1 = i ∨ m = i ∨ m = i + 1 := by omega
                · rw [show i + d + 1 = m + (d + 2) by omega]
                  exact ih m (by omega) (by omega)
                · exact ihd (d + 1) (by omega) m (by omega)
                · rw [show i + d + 1 = i + 1 + d by omega]
                  exact ihd d (by omega) (i + 1) (by omega)
              rw [this, mul_zero]
          have hR' : ∑ c ∈ S, x c * lam c * (R i c * R (i + d + 1) c) =
              (∑ c ∈ S, x c * (R i c * R (i + (d + 2)) c)) *
                ∑ c ∈ S, lam c * (R (i + d + 1) c * R (i + d + 1 + 1) c) := by
            rw [← sum_mul_row_mul_row hR, sum_eq_single_of_mem (i + (d + 2)) (mem_range.2 hi)]
            · rw [hsymm lam, show i + (d + 2) = i + d + 1 + 1 by omega]
            · intro m hm hne
              rw [mem_range] at hm
              by_cases h : m + 2 ≤ i + d + 1 ∨ i + d + 1 + 2 ≤ m
              · have : ∑ c ∈ S, lam c * (R m c * R (i + d + 1) c) = 0 := by
                  rcases h with h | h
                  · exact hJ m _ h (by omega)
                  · rw [hsymm]
                    exact hJ _ m h hm
                rw [this, mul_zero]
              · have : ∑ c ∈ S, x c * (R i c * R m c) = 0 := by
                  obtain rfl | rfl : m = i + d ∨ m = i + (d + 1) := by omega
                  · exact ihd d (by omega) i hm
                  · exact ihd (d + 1) (by omega) i hm
                rw [this, zero_mul]
          rw [sum_congr rfl fun c _ => by rw [mul_comm (lam c)], hR'] at hL
          refine (mul_eq_zero.1 hL).elim id fun h => sum_eq_zero fun c hc => ?_
          rw [mul_eq_zero_of_cut hR hlam hJ h (by omega) (by omega) hi hc, mul_zero]
  have hz (i) (hi : i < S.card) : x c * R i c = 0 := by
    rw [← sum_mul_row hR x hc i]
    refine sum_eq_zero fun m hm => ?_
    rcases le_total i m with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [key d i (mem_range.1 hm), zero_mul]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hsymm, key d m hi, zero_mul]
  by_contra hx
  have := sum_col_mul_col hR hc hc
  rw [if_pos rfl, sum_eq_zero fun i hi => ?_] at this
  · exact zero_ne_one this
  · rw [(mul_eq_zero.1 (hz i (mem_range.1 hi))).resolve_left hx, zero_mul]

end Orthonormal

end StatementNotions.KhovanovFlow
