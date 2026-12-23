/-
Variations of a diagonal matrix in an orthonormal basis.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Tridiagonal
import Mathlib.Tactic.LinearCombination

/-!
# Variations of a diagonal matrix in an orthonormal basis

The matrix of the distinct numbers `lam` in the basis of the orthonormal rows `R` changes with the
rows. Where it does not change, neither do the squares of the entries of `R`; this file has the
finite and the infinitesimal form, with the variation `D` of the rows.

## Main results

* `StatementNotions.KhovanovFlow.sq_eq_sq_of_matrix_eq`: the matrix determines the squares of the
  entries of the rows.
* `StatementNotions.KhovanovFlow.sum_sum_mul_variation`: the variation of the matrix in the basis of
  the eigenvectors.
* `StatementNotions.KhovanovFlow.eq_zero_of_variation_eq_zero`: if the matrix does not change to first
  order, neither do the rows.
-/

open Finset

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} {lam x : ι → ℝ} {S : Finset ι} {R R' D : ℕ → ι → ℝ} {c d : ι} {i j m k : ℕ}

/-- A double sum over the entries of a tridiagonal matrix. -/
theorem sum_sum_tridiagonal {f : ℕ → ℕ → ℝ}
    (h : ∀ i < k, ∀ j < k, i + 2 ≤ j ∨ j + 2 ≤ i → f i j = 0) :
    ∑ i ∈ range k, ∑ j ∈ range k, f i j =
      ∑ i ∈ range k, f i i + ∑ i ∈ range (k - 1), (f i (i + 1) + f (i + 1) i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ (fun j => f k j)]
    simp_rw [sum_range_succ (fun j => f _ j) k]
    rw [sum_add_distrib, ih fun i hi j hj => h i (hi.trans_le k.le_succ) j (hj.trans_le k.le_succ)]
    rcases k with _ | k
    · simp
    · have h₁ : ∑ i ∈ range (k + 1), f i (k + 1) = f k (k + 1) := by
        rw [sum_range_succ, sum_eq_zero fun i hi => ?_, zero_add]
        rw [mem_range] at hi
        exact h i (by omega) _ (by omega) (by omega)
      have h₂ : ∑ i ∈ range (k + 1), f (k + 1) i = f (k + 1) k := by
        rw [sum_range_succ, sum_eq_zero fun i hi => ?_, zero_add]
        rw [mem_range] at hi
        exact h _ (by omega) i (by omega) (by omega)
      rw [h₁, h₂, Nat.add_sub_cancel, Nat.add_sub_cancel,
        sum_range_succ (fun i => f i (i + 1) + f (i + 1) i)]
      ring

section Orthonormal

variable (hR : ∀ i < S.card, ∀ j < S.card, ∑ c ∈ S, R i c * R j c = if i = j then 1 else 0)
include hR

/-- A column is determined by its products with the columns of `R`. -/
theorem sum_mul_sum_mul (x : ℕ → ℝ) (hj : j < S.card) :
    ∑ c ∈ S, R j c * ∑ i ∈ range S.card, R i c * x i = x j := by
  simp_rw [mul_sum]
  rw [sum_comm, sum_eq_single_of_mem j (mem_range.mpr hj) fun i hi h => ?_]
  · simp_rw [← mul_assoc]
    rw [← sum_mul, hR j hj j hj, if_pos rfl, one_mul]
  · simp_rw [← mul_assoc]
    rw [← sum_mul, hR j hj i (mem_range.mp hi), if_neg (Ne.symm h), zero_mul]

/-- The matrix determines the squares of the entries of the rows. -/
theorem sq_eq_sq_of_matrix_eq (hlam : Set.InjOn lam S)
    (hR' : ∀ i < S.card, ∀ j < S.card, ∑ c ∈ S, R' i c * R' j c = if i = j then 1 else 0)
    (hJ : ∀ i < S.card, ∀ j < S.card, ∑ c ∈ S, lam c * (R i c * R j c) = ∑ c ∈ S, lam c * (R' i c *
        R' j c))
    (hi : i < S.card) (hc : c ∈ S) : R i c ^ 2 = R' i c ^ 2 := by
  classical
  have h₁ {d} (hd : d ∈ S) (hdc : d ≠ c) : ∑ i ∈ range S.card, R i d * R' i c = 0 := by
    have h : lam d * ∑ i ∈ range S.card, R i d * R' i c = lam c * ∑ i ∈ range S.card, R i d * R' i c
        := by
      calc
        _ = ∑ i ∈ range S.card, ∑ j ∈ range S.card,
            (∑ e ∈ S, lam e * (R i e * R j e)) * R j d * R' i c := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_mul, sum_mul_row hR lam hd, mul_assoc]
        _ = ∑ j ∈ range S.card, ∑ i ∈ range S.card,
            (∑ e ∈ S, lam e * (R' j e * R' i e)) * R' i c * R j d := by
          rw [sum_comm]
          refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
          rw [hJ i (mem_range.mp hi) j (mem_range.mp hj)]
          simp_rw [mul_comm (R' i _) (R' j _)]
          ring
        _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_mul, sum_mul_row hR' lam hc]
          ring
    by_contra h'
    exact hdc (hlam hd hc (mul_right_cancel₀ h' h))
  have h₂ {i} (hi : i < S.card) : R' i c = R i c * ∑ j ∈ range S.card, R j c * R' j c := by
    rw [← sum_mul_sum_mul hR (fun i => R' i c) hi, sum_eq_single_of_mem c hc fun d hd h => by
      rw [h₁ hd h, mul_zero]]
  have h₃ : (∑ j ∈ range S.card, R j c * R' j c) ^ 2 = 1 := by
    have h := sum_col_mul_col hR' hc hc
    rw [if_pos rfl, sum_congr rfl fun i hi => by rw [h₂ (mem_range.mp hi), mul_mul_mul_comm],
      ← sum_mul, sum_col_mul_col hR hc hc, if_pos rfl, one_mul] at h
    rw [sq, h]
  rw [h₂ hi, mul_pow, h₃, mul_one]

section Variation

variable (hD : ∀ c ∈ S, ∀ d ∈ S, ∑ i ∈ range S.card, (D i c * R i d + R i c * D i d) = 0)
include hD

/-- The variation of the matrix, in the basis of the eigenvectors. -/
theorem sum_sum_mul_variation (hc : c ∈ S) (hd : d ∈ S) :
    ∑ i ∈ range S.card, ∑ j ∈ range S.card,
      R i c * R j d * ∑ e ∈ S, lam e * (D i e * R j e + R i e * D j e) =
        (lam d - lam c) * ∑ i ∈ range S.card, R i c * D i d := by
  classical
  calc
    _ = ∑ e ∈ S, lam e * ((∑ i ∈ range S.card, R i c * D i e) * (∑ j ∈ range S.card, R j d * R j e)
        +
        (∑ i ∈ range S.card, R i c * R i e) * ∑ j ∈ range S.card, R j d * D j e) := by
      simp_rw [sum_mul_sum, ← sum_add_distrib, mul_sum]
      refine (sum_congr rfl fun i _ => sum_comm).trans (sum_comm.trans ?_)
      exact sum_congr rfl fun e _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp_rw [mul_add, sum_add_distrib]
      have h := hD c hc d hd
      rw [sum_add_distrib, add_eq_zero_iff_eq_neg] at h
      rw [sum_eq_single_of_mem d hd fun e he hne => by
        rw [sum_col_mul_col hR hd he, if_neg hne.symm, mul_zero, mul_zero],
        sum_eq_single_of_mem c hc fun e he hne => by
        rw [sum_col_mul_col hR hc he, if_neg hne.symm, zero_mul, mul_zero],
        sum_col_mul_col hR hd hd, sum_col_mul_col hR hc hc, if_pos rfl, if_pos rfl,
        sum_congr rfl fun i _ => mul_comm (R i d) (D i c), h]
      ring

/-- If the matrix does not change to first order, neither do the rows. -/
theorem eq_zero_of_variation_eq_zero (hlam : Set.InjOn lam S)
    (h : ∀ i < S.card, ∀ j < S.card, ∑ e ∈ S, lam e * (D i e * R j e + R i e * D j e) = 0) (hi : i <
        S.card)
    (hc : c ∈ S) : D i c = 0 := by
  rw [← sum_mul_sum_mul hR (fun i => D i c) hi]
  refine sum_eq_zero fun d hd => mul_eq_zero_of_right _ ?_
  rcases eq_or_ne d c with rfl | hdc
  · have h₁ := hD d hd d hd
    simp_rw [mul_comm (D _ d), ← two_mul] at h₁
    rw [← mul_sum] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left two_ne_zero
  · have h₁ := sum_sum_mul_variation (lam := lam) hR hD hd hc
    rw [sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
      rw [h i (mem_range.mp hi) j (mem_range.mp hj), mul_zero]] at h₁
    exact (mul_eq_zero.mp h₁.symm).resolve_left (sub_ne_zero.mpr fun e => hdc (hlam hd hc e.symm))

/-- A variation of the matrix that keeps it tridiagonal is orthogonal to the gradients of its
eigenvalues. -/
theorem sum_sq_mul_variation (hc : c ∈ S)
    (h : ∀ i j, i + 2 ≤ j → j < S.card → ∑ e ∈ S, lam e * (D i e * R j e + R i e * D j e) = 0) :
    ∑ i ∈ range S.card, R i c ^ 2 * ∑ e ∈ S, lam e * (D i e * R i e + R i e * D i e) +
      ∑ i ∈ range (S.card - 1), 2 * (R i c * R (i + 1) c) *
        ∑ e ∈ S, lam e * (D i e * R (i + 1) e + R i e * D (i + 1) e) = 0 := by
  have hsymm (i j : ℕ) : ∑ e ∈ S, lam e * (D i e * R j e + R i e * D j e) =
      ∑ e ∈ S, lam e * (D j e * R i e + R j e * D i e) := sum_congr rfl fun e _ => by ring
  have h₁ := sum_sum_mul_variation (lam := lam) hR hD hc hc
  rw [sub_self, zero_mul, sum_sum_tridiagonal fun i hi j hj hij => ?_] at h₁
  · rw [← h₁]
    refine congrArg₂ _ (sum_congr rfl fun i _ => by rw [sq]) (sum_congr rfl fun i _ => ?_)
    rw [hsymm (i + 1) i]
    ring
  · rcases hij with hij | hij
    · rw [h i j hij hj, mul_zero]
    · rw [hsymm, h j i hij hi, mul_zero]

/-- If only the entry in the position `(m, m + 1)` changes and the matrix is cut there, then the
squares of the entries of the rows do not change to first order. -/
theorem mul_eq_zero_of_variation_eq_single (hlam : Set.InjOn lam S) (hm : m + 1 < S.card)
    (hcut : ∀ i ≤ m, ∀ j, m < j → j < S.card → ∀ c ∈ S, R i c * R j c = 0)
    (h : ∀ i j, i ≤ j → j < S.card → ¬ (i = m ∧ j = m + 1) →
      ∑ e ∈ S, lam e * (D i e * R j e + R i e * D j e) = 0) (hj : j < S.card) (hd : d ∈ S) :
    R j d * D j d = 0 := by
  have hsymm (i j : ℕ) : ∑ e ∈ S, lam e * (D i e * R j e + R i e * D j e) =
      ∑ e ∈ S, lam e * (D j e * R i e + R j e * D i e) := sum_congr rfl fun e _ => by ring
  rw [← sum_mul_sum_mul hR (fun i => D i d) hj, mul_sum]
  refine sum_eq_zero fun c hc => ?_
  rcases eq_or_ne c d with rfl | hcd
  · have h₁ := hD c hc c hc
    simp_rw [mul_comm (D _ c), ← two_mul] at h₁
    rw [← mul_sum] at h₁
    rw [(mul_eq_zero.mp h₁).resolve_left two_ne_zero, mul_zero, mul_zero]
  · have h₁ : R j d * R j c * ((lam d - lam c) * ∑ i ∈ range S.card, R i c * D i d) = 0 := by
      rw [← sum_sum_mul_variation hR hD hc hd, mul_sum]
      refine sum_eq_zero fun i hi => ?_
      rw [mul_sum]
      refine sum_eq_zero fun i' hi' => ?_
      rw [mem_range] at hi hi'
      by_cases h₁ : i = m ∧ i' = m + 1
      · obtain ⟨rfl, rfl⟩ := h₁
        rcases le_or_gt j i with hji | hji
        · linear_combination (R j c * R i c * ∑ e ∈ S, lam e * (D i e * R (i + 1) e +
            R i e * D (i + 1) e)) * hcut j hji (i + 1) i.lt_succ_self hm d hd
        · linear_combination (R j d * R (i + 1) d * ∑ e ∈ S, lam e * (D i e * R (i + 1) e +
            R i e * D (i + 1) e)) * hcut i le_rfl j hji hj c hc
      · by_cases h₂ : i' = m ∧ i = m + 1
        · obtain ⟨rfl, rfl⟩ := h₂
          rcases le_or_gt j i' with hji | hji
          · linear_combination (R j d * R i' d * ∑ e ∈ S, lam e * (D (i' + 1) e * R i' e +
              R (i' + 1) e * D i' e)) * hcut j hji (i' + 1) i'.lt_succ_self hm c hc
          · linear_combination (R j c * R (i' + 1) c * ∑ e ∈ S, lam e * (D (i' + 1) e * R i' e +
              R (i' + 1) e * D i' e)) * hcut i' le_rfl j hji hj d hd
        · have h₃ : ∑ e ∈ S, lam e * (D i e * R i' e + R i e * D i' e) = 0 := by
            rcases le_total i i' with hii | hii
            · exact h i i' hii hi' h₁
            · rw [hsymm]
              exact h i' i hii hi h₂
          rw [h₃, mul_zero, mul_zero]
    rcases mul_eq_zero.mp h₁ with h₁ | h₁
    · rw [← mul_assoc, h₁, zero_mul]
    · rw [(mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr fun e => hcd (hlam hc hd e.symm)),
        mul_zero, mul_zero]

end Variation

end Orthonormal

end StatementNotions.KhovanovFlow
