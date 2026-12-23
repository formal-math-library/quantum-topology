/-
Translations of the pairing of two logarithms.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PairValue
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Translations and the pairing

`shiftSeq s t` are the coefficients at `u - s` of the series with coefficients `t`.  Shifting one
sequence translates the pairing, the logarithm commutes with the shift and takes products of
series to sums.

## Main results

* `QuantumGroup.GTL.pairValue_shiftSeq_right`, `QuantumGroup.GTL.pairValue_shiftSeq_left`
* `QuantumGroup.GTL.logCoeff_mul`, `QuantumGroup.GTL.logCoeff_unitSeries_shiftSeq`
-/

noncomputable section

open Finset

namespace QuantumGroup.GTL

section Module

variable {E : Type*} [AddCommMonoid E] [Module ℂ E]

/-- The coefficients of `∑ t k (u - s) ^ (-k-1)` in powers of `u⁻¹`. -/
def shiftSeq (s : ℂ) (t : ℕ → E) (p : ℕ) : E :=
  ∑ k ∈ range (p + 1), ((p.choose k : ℂ) * s ^ (p - k)) • t k

/-- The first coefficient does not change. -/
@[simp]
theorem shiftSeq_apply_zero (s : ℂ) (t : ℕ → E) : shiftSeq s t 0 = t 0 := by
  simp [shiftSeq]

end Module

/-- A shift keeps a geometric bound. -/
theorem norm_shiftSeq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : ℕ → E}
    {D r : ℝ} (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) (s : ℂ) (p : ℕ) :
    ‖shiftSeq s t p‖ ≤ D * (r + ‖s‖) ^ p := by
  rw [add_pow, mul_sum]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [norm_smul, norm_mul, norm_pow, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (ht k) (by positivity)).trans_eq (by ring)

/-- A diagonal of a shifted pairing is a translated coefficient. -/
theorem pairDiag_shiftSeq {R : Type*} [Ring R] [Algebra ℂ R] (s : ℂ) (t t' : ℕ → R) (n : ℕ) :
    pairDiag t (shiftSeq s t') n = pairCoeff (-s) t t' (n + 2) := by
  rw [pairCoeff, sum_range_succ, show n + 2 - 1 - (n + 1) = 0 by omega, sum_range_zero, add_zero,
    pairDiag, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  rw [shiftSeq, mul_sum, smul_sum, show n + 2 - 1 - p = n - p + 1 by omega]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [mul_smul_comm, smul_smul, pairScalar_eq, neg_neg,
    show n + 2 - (p + k + 2) = n - p - k by omega, show n + 2 - 1 = n + 1 by omega]
  congr 1
  have h : (n + 1).choose (n - p - k) * (p + k + 1).choose (p + 1) =
      (n + 1).choose (p + 1) * (n - p).choose k := by
    rw [← Nat.choose_symm (show n - p - k ≤ n + 1 by omega),
      show n + 1 - (n - p - k) = p + k + 1 by omega, Nat.choose_mul (by omega),
      show n + 1 - (p + 1) = n - p by omega, show p + k + 1 - (p + 1) = k by omega]
  have hc := congrArg (Nat.cast : ℕ → ℂ) h
  rw [pairKernel, pairKernel, show p + (n - p) + 1 = n + 1 by omega]
  push_cast at hc ⊢
  linear_combination (-(-1 : ℂ) ^ (p + 1) * (p + 1) * s ^ (n - p - k)) * hc

section Normed

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {t t' : ℕ → R}
  {D r : ℝ} {y s : ℂ}

/-- **Shifting the second sequence translates the pairing.** -/
theorem pairValue_shiftSeq_right (hr : 0 ≤ r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) (hy : 16 * (r + ‖s‖) < ‖y‖) :
    pairValue t (shiftSeq s t') y = pairValue t t' (y - s) := by
  have hD := nonneg_of_norm_le_mul_pow ht
  have hs := norm_nonneg s
  have h1 := hasSum_pairDiag (r := r + ‖s‖) (by positivity)
    (fun q => (ht q).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (by linarith) q) hD))
    (norm_shiftSeq_le ht' s) (show 4 * (r + ‖s‖) < ‖y‖ by linarith)
  have h2 := (hasSum_nat_add_iff' 1).2 (hasSum_pairCoeff hr ht ht' (δ := -s) (w := y)
    (by linarith) (by rw [norm_neg]; linarith))
  simp only [sum_range_one, zero_add, pairCoeff_one, smul_zero, sub_zero, add_assoc,
    one_add_one_eq_two, ← sub_eq_add_neg] at h2
  exact h1.unique (h2.congr_fun fun n => by rw [pairDiag_shiftSeq])

/-- **Shifting the first sequence translates the pairing the other way.** -/
theorem pairValue_shiftSeq_left (hr : 0 ≤ r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) (hy : 16 * (r + ‖s‖) < ‖y‖) :
    pairValue (shiftSeq s t) t' y = pairValue t t' (y + s) := by
  rw [← pairValue_neg, pairValue_shiftSeq_right hr ht' ht (by rwa [norm_neg]),
    show -y - s = -(y + s) by ring, pairValue_neg]

end Normed

/-! ### The logarithm -/

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The exponential of the logarithm as series. -/
theorem expSeries_logCoeff {S : ℕ → R} (h0 : S 0 = 1) :
    expSeries (logCoeff S) = PowerSeries.mk S := by
  ext n
  rw [coeff_expSeries, PowerSeries.coeff_mk, expCoeff_logCoeff h0]

/-- **The logarithm takes products of series to sums.** -/
theorem logCoeff_mul {S S' : ℕ → R} (h0 : S 0 = 1) (h0' : S' 0 = 1) (n : ℕ) :
    logCoeff (fun m => ∑ x ∈ antidiagonal m, S x.1 * S' x.2) (n + 1) =
      logCoeff S (n + 1) + logCoeff S' (n + 1) := by
  refine eq_of_expSeries_eq (b := logCoeff S + logCoeff S') ?_ n
  rw [expSeries_add, expSeries_logCoeff h0, expSeries_logCoeff h0',
    expSeries_logCoeff (by simp [h0, h0'])]
  ext m
  simp [PowerSeries.coeff_mul]

/-- The series `t / (1 - s t)`. -/
def shiftVar (s : R) : PowerSeries R :=
  PowerSeries.X * PowerSeries.mk (s ^ ·)

omit [Algebra ℂ R] in
/-- The coefficients of the powers of `t / (1 - s t)`. -/
theorem coeff_shiftVar_pow (s : R) (n k : ℕ) :
    PowerSeries.coeff (n + 1) (shiftVar s ^ (k + 1)) = (n.choose k : R) * s ^ (n - k) := by
  have h0 : ∀ k, PowerSeries.coeff 0 (shiftVar s ^ (k + 1)) = 0 := fun k => by simp [shiftVar]
  have hu : shiftVar s = PowerSeries.X + PowerSeries.C s * PowerSeries.X * shiftVar s := by
    ext m
    rcases m with _ | _ | m <;>
      simp [shiftVar, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, pow_succ']
  have hrec : ∀ m k, PowerSeries.coeff (m + 1) (shiftVar s ^ (k + 1)) =
      PowerSeries.coeff m (shiftVar s ^ k) + s * PowerSeries.coeff m (shiftVar s ^ (k + 1)) := by
    intro m k
    conv_lhs => rw [pow_succ']; enter [2, 1]; rw [hu]
    rw [add_mul, mul_assoc, mul_assoc, ← pow_succ', map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  induction n generalizing k with
  | zero =>
    rw [hrec, h0, mul_zero, add_zero]
    rcases k with _ | k
    · simp
    · simp [h0]
  | succ n ih =>
    rw [hrec, ih]
    rcases k with _ | k
    · simp [pow_succ']
    rw [ih, Nat.choose_succ_succ', Nat.cast_add, add_mul, Nat.succ_sub_succ_eq_sub]
    congr 1
    rcases Nat.lt_or_ge n (k + 1) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · rw [show n - k = n - (k + 1) + 1 by omega, pow_succ]
      ring

/-- **The logarithm commutes with the shift.** -/
theorem logCoeff_unitSeries_shiftSeq (ħ s : ℂ) (ξ : ℕ → R) (p : ℕ) :
    logCoeff (unitSeries ħ (shiftSeq s ξ)) (p + 1) =
      shiftSeq s (fun q => logCoeff (unitSeries ħ ξ) (q + 1)) p := by
  set u := shiftVar (algebraMap ℂ R s) with hu
  have hu' : PowerSeries.HasSubst u :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hu, shiftVar])
  have hcoeff : ∀ (a : ℕ → R) (n : ℕ), PowerSeries.coeff (n + 1) ((PowerSeries.mk a).subst u) =
      shiftSeq s (fun k => a (k + 1)) n := by
    intro a n
    rw [PowerSeries.coeff_subst' hu', finsum_eq_sum_of_support_subset _ (s := range (n + 2)) ?_,
      sum_range_succ']
    · simp only [shiftSeq, PowerSeries.coeff_mk, hu, coeff_shiftVar_pow, pow_zero,
        PowerSeries.coeff_one, n.succ_ne_zero, if_false, smul_zero, add_zero]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, Algebra.smul_def, map_mul, map_natCast, map_pow]
      ring
    · intro d hd
      simp only [Function.mem_support, coe_range, Set.mem_Iio] at hd ⊢
      by_contra h
      rw [not_lt] at h
      refine hd ?_
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [hu, coeff_shiftVar_pow, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hcoeff0 : ∀ a : ℕ → R, PowerSeries.constantCoeff ((PowerSeries.mk a).subst u) = a 0 := by
    intro a
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hu',
      finsum_eq_single _ 0 fun d hd => ?_]
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      simp [hu, shiftVar]
  set L := logCoeff (unitSeries ħ ξ) with hL
  set L' : ℕ → R := fun m => shiftSeq s (fun q => L (q + 1)) (m - 1)
  have hser : ∀ a : ℕ → R, derivSeries a =
      PowerSeries.derivative R (PowerSeries.mk fun m => if m = 0 then 0 else a m) := by
    intro a
    ext n
    rw [PowerSeries.coeff_derivative, derivSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      if_neg n.succ_ne_zero, Algebra.smul_def]
    simp [mul_comm]
  have hlin : (PowerSeries.mk fun m => if m = 0 then 0 else L' m) =
      (PowerSeries.mk fun m => if m = 0 then 0 else L m).subst u := by
    refine PowerSeries.ext fun m => ?_
    rcases m with _ | m
    · rw [PowerSeries.coeff_mk, if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff0,
        if_pos rfl]
    · rw [hcoeff, PowerSeries.coeff_mk, if_neg m.succ_ne_zero]
      simp [L']
  have hexp : PowerSeries.mk (unitSeries ħ (shiftSeq s ξ)) =
      (PowerSeries.mk (unitSeries ħ ξ)).subst u := by
    refine PowerSeries.ext fun m => ?_
    rcases m with _ | m
    · rw [PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff0]
      simp
    · rw [hcoeff, PowerSeries.coeff_mk]
      simp only [unitSeries_succ, shiftSeq, smul_sum]
      exact sum_congr rfl fun k _ => smul_comm _ _ _
  have key : expSeries (logCoeff (unitSeries ħ (shiftSeq s ξ))) = expSeries L' := by
    rw [expSeries_logCoeff (unitSeries_zero _ _), hexp]
    refine eq_expSeries (by rw [hcoeff0]; simp) ?_
    rw [PowerSeries.derivative_subst hu', ← expSeries_logCoeff (unitSeries_zero ħ ξ),
      derivative_expSeries, PowerSeries.subst_mul hu', hser L', hlin,
      PowerSeries.derivative_subst hu', ← hser]
    ring
  simpa [L'] using eq_of_expSeries_eq key p

end QuantumGroup.GTL
