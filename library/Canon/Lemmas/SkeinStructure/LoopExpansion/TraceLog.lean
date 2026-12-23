/-
The logarithm of a determinant of power series is the trace of the logarithm.
-/
import Canon.Lemmas.KnotsQuivers.PlethysticSeries
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The trace of the logarithm

For a matrix `M` of power series without constant terms the closed chains, that is, the traces of
the powers of `M`, sum to the logarithm of `det (1 + M)`.  In the loop expansion these chains are
the wheels of the part with one loop, so `det` of the equivariant linking matrix is its weight.

## Main results

* `SkeinStructure.LoopExpansion.derivative_det`: Jacobi's formula for a derivation.
* `SkeinStructure.LoopExpansion.exp_subst_eq_det_one_add`: `exp (tr log (1 + M)) = det (1 + M)`.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Derivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)

/-- A derivation of a product is the sum of the products with one factor derived. -/
theorem derivative_prod {κ : Type*} [DecidableEq κ] (s : Finset κ) (f : κ → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, D.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul, smul_eq_mul,
      mul_sum, add_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
      prod_insert (fun h => ha (mem_of_mem_erase h)), mul_assoc]

/-- **Jacobi's formula.** -/
theorem derivative_det (W : Matrix ι ι A) :
    D W.det = (W.adjugate * W.map D).trace := by
  have hcol : ∀ i, (W.adjugate * W.map D) i i = (W.updateCol i fun k => D (W k i)).det :=
      fun i => by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, Matrix.mul_apply, mulVec, dotProduct]
    rfl
  simp only [Matrix.trace, Matrix.diag_apply, hcol, Matrix.det_apply', map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [D.leibniz, D.map_intCast, smul_zero, add_zero, smul_eq_mul, derivative_prod, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), updateCol_self, mul_comm]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [updateCol_ne (ne_of_mem_erase hj)]

omit [DecidableEq ι] in
/-- A derivation of a product of matrices. -/
theorem map_derivative_mul (P Q : Matrix ι ι A) :
    (P * Q).map D = P.map D * Q + P * Q.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, D.leibniz,
    smul_eq_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- Inside a trace the derivative of a power is a multiple of the derivative. -/
theorem trace_pow_mul_derivative_pow (M : Matrix ι ι A) (j : ℕ) :
    ∀ k, (M ^ k * (M ^ (j + 1)).map D).trace = (j + 1) • (M ^ (k + j) * M.map D).trace := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro k
    rw [pow_succ M (j + 1), map_derivative_mul, Matrix.mul_add, Matrix.trace_add,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ', ih,
      ← Matrix.mul_assoc, ← pow_add, show k + 1 + j = k + (j + 1) by omega, ← succ_nsmul]

end Derivation

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The `n`-th power of a matrix without constant terms is divisible by `X ^ n`. -/
theorem X_pow_dvd_pow_apply {M : Matrix ι ι (PowerSeries K)}
    (hM : ∀ i j, PowerSeries.constantCoeff (M i j) = 0) :
    ∀ n i j, (PowerSeries.X : PowerSeries K) ^ n ∣ (M ^ n) i j
  | 0, _, _ => by simp
  | n + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    exact dvd_sum fun k _ => mul_dvd_mul (X_pow_dvd_pow_apply hM n i k)
      (PowerSeries.X_dvd_iff.2 (hM k j))

omit [CharZero K] in
/-- The powers from the degree on do not contribute to a coefficient of the trace. -/
theorem coeff_trace_pow_eq_zero {M : Matrix ι ι (PowerSeries K)}
    (hM : ∀ i j, PowerSeries.constantCoeff (M i j) = 0) {d n : ℕ} (h : d < n) :
    PowerSeries.coeff d (M ^ n).trace = 0 :=
  PowerSeries.X_pow_dvd_iff.1 (dvd_sum fun i _ => X_pow_dvd_pow_apply hM n i i) d h

/-- **The exponential of the trace of the logarithm is the determinant.** -/
theorem exp_subst_eq_det_one_add {M : Matrix ι ι (PowerSeries K)}
    (hM : ∀ i j, PowerSeries.constantCoeff (M i j) = 0) {L : PowerSeries K}
    (hL : ∀ d, PowerSeries.coeff d L = ∑ j ∈ range d,
      ((-1) ^ j / ((j : K) + 1)) * PowerSeries.coeff d (M ^ (j + 1)).trace) :
    (PowerSeries.exp K).subst L = (1 + M).det := by
  set D := PowerSeries.derivative K
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hL]
    simp
  have hDM : (1 + M).map D = M.map D := by
    ext i j
    by_cases h : i = j <;> simp [h]
  -- the derivative of the determinant
  have hdet : D (1 + M).det = (1 + M).det * D L := by
    ext n
    set G : Matrix ι ι (PowerSeries K) := ∑ j ∈ range (n + 1), (-M) ^ j
    set LN : PowerSeries K :=
      ∑ j ∈ range (n + 1), ((-1) ^ j / ((j : K) + 1)) • (M ^ (j + 1)).trace
    have hDLN : D LN = (G * M.map D).trace := by
      simp only [LN, G, map_sum, Finset.sum_mul, Matrix.trace_sum]
      refine sum_congr rfl fun j _ => ?_
      have h1 : D (M ^ (j + 1)).trace = (M ^ 0 * (M ^ (j + 1)).map D).trace := by
        simp [Matrix.trace, map_sum]
      rw [D.map_smul, h1, trace_pow_mul_derivative_pow, zero_add, ← neg_one_smul K M, smul_pow,
        Matrix.smul_mul, Matrix.trace_smul, ← Nat.cast_smul_eq_nsmul K, smul_smul, Nat.cast_succ,
        div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero j)]
    have hgeo : (1 + M) * G + (-M) ^ (n + 1) = 1 := by
      have h := mul_neg_geom_sum (-M) (n + 1)
      rw [sub_neg_eq_add] at h
      rw [h, sub_add_cancel]
    have hsplit : D (1 + M).det = (1 + M).det * D LN +
        ((1 + M).adjugate * (-M) ^ (n + 1) * M.map D).trace := by
      have h : (1 + M).adjugate = (1 + M).adjugate * ((1 + M) * G + (-M) ^ (n + 1)) := by
        rw [hgeo, Matrix.mul_one]
      rw [derivative_det, hDM]
      conv_lhs => rw [h]
      rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, hDLN]
    have hrest : (PowerSeries.X : PowerSeries K) ^ (n + 1) ∣
        ((1 + M).adjugate * (-M) ^ (n + 1) * M.map D).trace := by
      refine dvd_sum fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
      rw [Matrix.mul_apply]
      exact dvd_sum fun l _ => dvd_mul_of_dvd_right
        (X_pow_dvd_pow_apply (fun a b => by simp [hM]) (n + 1) l k) _
    have hdiff : (PowerSeries.X : PowerSeries K) ^ (n + 1) ∣ D LN - D L := by
      refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
      rw [map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, ← sub_mul]
      refine mul_eq_zero_of_left (sub_eq_zero.2 ?_) _
      simp only [LN, map_sum, PowerSeries.coeff_smul, hL]
      refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_).symm
      simp [coeff_trace_pow_eq_zero hM (show m + 1 < j + 1 by simp only [mem_range] at hj; omega)]
    refine sub_eq_zero.1 ?_
    rw [← map_sub, hsplit, ← sub_add_eq_add_sub, ← mul_sub]
    exact PowerSeries.X_pow_dvd_iff.1 (dvd_add (dvd_mul_of_dvd_right hdiff _) hrest) n
      n.lt_succ_self
  have hc : PowerSeries.constantCoeff (1 + M).det = 1 := by
    rw [RingHom.map_det]
    convert! Matrix.det_one (n := ι) (R := K)
    ext i j
    by_cases h : i = j <;> simp [h, hM, Matrix.one_apply]
  exact KnotsQuivers.eq_of_derivative_eq_mul (KnotsQuivers.derivative_exp_subst hL0) hdet
    (KnotsQuivers.constantCoeff_exp_subst hL0) hc

end SkeinStructure.LoopExpansion
