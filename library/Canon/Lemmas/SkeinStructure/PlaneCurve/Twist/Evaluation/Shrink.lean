/-
The specialisation at `(1 - A) / (1 - Q)` after the substitution `X ↦ (1 - Q) X`.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.HookShift
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Series
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Evaluation of the shrunk series

The specialised series is multiplicative, and the alphabet `(1 - A) / (1 - Q)` after the
substitution `X ↦ (1 - Q) X` is `1 - A`: every complete function of positive degree goes to
`1 - A`.

## Main definitions

* `SkeinStructure.PlaneCurve.evalSeriesHom`: the specialised series, as a ring homomorphism.
* `SkeinStructure.PlaneCurve.oneSubEval`: the specialisation at the alphabet `1 - A`.

## Main results

* `SkeinStructure.PlaneCurve.coeff_evalSeries_shrinkSeries`.
-/

open Finset
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- A coefficient of the specialised series depends only on the coefficients below it. -/
theorem coeff_evalSeries_congr {G G' : PowerSeries (MvPolynomial ℕ ℤ)} {l : ℕ}
    (h : ∀ j ≤ l, PowerSeries.coeff j G = PowerSeries.coeff j G') :
    PowerSeries.coeff l (evalSeries G) = PowerSeries.coeff l (evalSeries G') := by
  simp only [evalSeries, PowerSeries.coeff_mk]
  exact sum_congr rfl fun j hj => by rw [h j (Nat.lt_succ_iff.1 (mem_range.1 hj))]

/-- On polynomials in `Q` the specialised series is the evaluation. -/
theorem evalSeries_coe (p : Polynomial (MvPolynomial ℕ ℤ)) :
    evalSeries (p : PowerSeries (MvPolynomial ℕ ℤ)) =
      Polynomial.eval₂ unknotEval PowerSeries.X p := by
  refine PowerSeries.ext fun l => ?_
  rw [Polynomial.eval₂_eq_sum_range' unknotEval
    (show p.natDegree < p.natDegree + (l + 1) by omega), map_sum, evalSeries, PowerSeries.coeff_mk]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mul_X_pow']
  rw [← sum_filter]
  refine sum_subset_zero_on_sdiff (fun j hj => ?_) (fun j hj => ?_) fun _ _ => rfl
  · simp only [mem_filter, mem_range] at hj ⊢
    omega
  · simp only [mem_sdiff, mem_filter, mem_range] at hj
    omega

/-- The specialised series is multiplicative. -/
theorem evalSeries_mul (G G' : PowerSeries (MvPolynomial ℕ ℤ)) :
    evalSeries (G * G') = evalSeries G * evalSeries G' := by
  refine PowerSeries.ext fun l => ?_
  have ht : ∀ H : PowerSeries (MvPolynomial ℕ ℤ), ∀ j ≤ l,
      PowerSeries.coeff j H = PowerSeries.coeff j (PowerSeries.trunc (l + 1) H :) :=
    fun H j hj => by
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_of_le hj)]
  have hp : ∀ j ≤ l, PowerSeries.coeff j (G * G') = PowerSeries.coeff j
      ((PowerSeries.trunc (l + 1) G * PowerSeries.trunc (l + 1) G' : Polynomial _) :
        PowerSeries (MvPolynomial ℕ ℤ)) := fun j hj => by
    rw [Polynomial.coe_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have := mem_antidiagonal.1 hp
    rw [ht G p.1 (by omega), ht G' p.2 (by omega)]
  rw [coeff_evalSeries_congr hp, evalSeries_coe, Polynomial.eval₂_mul, ← evalSeries_coe,
    ← evalSeries_coe, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have := mem_antidiagonal.1 hp
  rw [coeff_evalSeries_congr fun j hj => (ht G j (by omega)).symm,
    coeff_evalSeries_congr fun j hj => (ht G' j (by omega)).symm]

/-- The specialised series, as a ring homomorphism. -/
def evalSeriesHom : PowerSeries (MvPolynomial ℕ ℤ) →+* PowerSeries (Polynomial ℤ) where
  toFun := evalSeries
  map_one' := by rw [← Polynomial.coe_one, evalSeries_coe, Polynomial.eval₂_one]
  map_mul' := evalSeries_mul
  map_zero' := by rw [← Polynomial.coe_zero, evalSeries_coe, Polynomial.eval₂_zero]
  map_add' G G' := PowerSeries.ext fun l => by simp [evalSeries, sum_add_distrib]

/-- On the constants the specialised series is the specialisation. -/
theorem evalSeriesHom_C (a : MvPolynomial ℕ ℤ) :
    evalSeriesHom (PowerSeries.C a) = unknotEval a := by
  show evalSeries _ = _
  rw [← Polynomial.coe_C, evalSeries_coe, Polynomial.eval₂_C]

/-- The specialised series keeps `Q`. -/
theorem evalSeriesHom_X : evalSeriesHom PowerSeries.X = PowerSeries.X := by
  show evalSeries _ = _
  rw [← Polynomial.coe_X, evalSeries_coe, Polynomial.eval₂_X]

/-- The specialisation at the alphabet `1 - A`. -/
def oneSubEval : MvPolynomial ℕ ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun _ => 1 - Polynomial.X

/-- The specialised complete functions, degree zero included. -/
theorem unknotEval_complete (k : ℕ) :
    unknotEval (complete ℤ k) = ∏ i ∈ range k,
      (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ i) *
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ (i + 1)) 1 := by
  rcases k with _ | m
  · simp [complete]
  · rw [complete, if_neg (by omega), if_neg (by omega), unknotEval, MvPolynomial.eval₂Hom_X',
      show ((m + 1 : ℕ) : ℤ).toNat - 1 = m by omega]

/-- The series of the complete and of the signed elementary functions are inverse. -/
theorem sum_antidiagonal_complete_mul_elementary (k : ℕ) :
    ∑ p ∈ antidiagonal (k + 1), complete ℤ p.1 * ((-1) ^ p.2 * elementary p.2) = 0 := by
  have h := congrArg (fun x => (-1 : MvPolynomial ℕ ℤ) ^ (k + 1) * x)
    (sum_complete_mul_elementary (k + 1))
  rw [if_neg k.succ_ne_zero, mul_zero, mul_sum] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => complete ℤ a * ((-1) ^ b * elementary b)), ← h]
  refine sum_congr rfl fun i hi => ?_
  have hk : i ≤ k + 1 := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [← mul_assoc ((-1) ^ (k + 1) : MvPolynomial ℕ ℤ),
    ← mul_assoc ((-1) ^ (k + 1) : MvPolynomial ℕ ℤ), ← pow_add,
    show k + 1 + i = k + 1 - i + 2 * i by omega, pow_add, pow_mul, neg_one_sq, one_pow]
  ring

/-- The substitution `X ↦ (1 - Q) X` followed by the specialisation is the alphabet `1 - A`. -/
theorem evalSeriesHom_shrink_X (m : ℕ) :
    evalSeriesHom (shrink (MvPolynomial.X m)) = PowerSeries.C (1 - Polynomial.X) := by
  let Q : PowerSeries (Polynomial ℤ) := PowerSeries.X
  let H : PowerSeries (PowerSeries (Polynomial ℤ)) :=
    PowerSeries.mk fun k => unknotEval (complete ℤ k)
  let Ei : PowerSeries (PowerSeries (Polynomial ℤ)) :=
    PowerSeries.mk fun j => (-1) ^ j * unknotEval (elementary j)
  have hinv : H * Ei = 1 := PowerSeries.ext fun k => by
    rcases k with _ | k
    · simp [H, Ei, PowerSeries.coeff_mul, complete]
    · rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg k.succ_ne_zero,
        ← map_zero unknotEval, ← sum_antidiagonal_complete_mul_elementary k, map_sum]
      simp [H, Ei]
  have hfun : (1 - PowerSeries.X) * H = (1 - PowerSeries.C (PowerSeries.C Polynomial.X) *
      PowerSeries.X) * PowerSeries.rescale Q H := PowerSeries.ext fun k => by
    rw [sub_mul, one_mul, sub_mul, one_mul, map_sub, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    rcases k with _ | k
    · simp [H, PowerSeries.coeff_rescale]
    · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, H, PowerSeries.coeff_mk,
        unknotEval_complete, prod_range_succ, Q]
      have hu := PowerSeries.mul_invOfUnit
        (1 - PowerSeries.X ^ (k + 1) : PowerSeries (Polynomial ℤ)) 1 (by simp)
      linear_combination (norm := ring) ((∏ i ∈ range k,
        (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ i) *
          PowerSeries.invOfUnit (1 - PowerSeries.X ^ (i + 1)) 1) *
        (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ k)) * hu
  set S := H * PowerSeries.rescale Q Ei with hS
  have hquot : (1 - PowerSeries.X) * S = 1 - PowerSeries.C (PowerSeries.C Polynomial.X) *
      PowerSeries.X := by
    rw [hS, ← mul_assoc, hfun, mul_assoc, ← map_mul, hinv, map_one, mul_one]
  have hco : ∀ k, PowerSeries.coeff (k + 1) S = 1 - PowerSeries.C Polynomial.X := fun k => by
    have h := congrArg (PowerSeries.coeff (k + 1)) hquot
    rw [sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg k.succ_ne_zero] at h
    induction k with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) hquot
      simp [PowerSeries.coeff_mul] at h0
      simp [PowerSeries.coeff_X, h0] at h
      linear_combination h
    | succ k ih =>
      have h' := congrArg (PowerSeries.coeff (k + 1)) hquot
      rw [sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg k.succ_ne_zero] at h'
      rw [PowerSeries.coeff_X, if_neg (by omega), mul_zero, sub_zero, ih h'] at h
      linear_combination h
  rw [shrink, MvPolynomial.eval₂Hom_X', map_sum,
    show (PowerSeries.C (1 - Polynomial.X) : PowerSeries (Polynomial ℤ)) =
      1 - PowerSeries.C Polynomial.X by rw [map_sub, map_one], ← hco m, hS, mul_comm H,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (PowerSeries.rescale Q Ei) * PowerSeries.coeff b H)]
  refine sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m + 1 := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [map_mul, map_pow, map_neg, evalSeriesHom_C, evalSeriesHom_X, map_mul,
    show ((m : ℤ) + 1 - j) = ((m + 1 - j : ℕ) : ℤ) by omega, PowerSeries.coeff_rescale]
  simp only [H, Ei, Q, PowerSeries.coeff_mk]
  rw [neg_pow]
  ring

/-- The shrunk series specialises coefficient by coefficient. -/
theorem coeff_evalSeries_shrinkSeries (G : PowerSeries (MvPolynomial ℕ ℤ)) (l : ℕ) :
    PowerSeries.coeff l (evalSeries (shrinkSeries G)) = oneSubEval (PowerSeries.coeff l G) := by
  have hhom : evalSeriesHom.comp shrink = PowerSeries.C.comp oneSubEval := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun m => ?_
    · exact DFunLike.congr_fun (RingHom.ext_int ((evalSeriesHom.comp shrink).comp MvPolynomial.C)
        ((PowerSeries.C.comp oneSubEval).comp MvPolynomial.C)) r
    · rw [RingHom.comp_apply, RingHom.comp_apply, evalSeriesHom_shrink_X, oneSubEval,
        MvPolynomial.eval₂Hom_X']
  rw [coeff_evalSeries_congr (G' := ∑ j ∈ range (l + 1),
    PowerSeries.X ^ j * shrink (PowerSeries.coeff j G)) fun i hi => ?_]
  · show PowerSeries.coeff l (evalSeriesHom _) = _
    rw [map_sum, map_sum, sum_eq_single l, map_mul, map_pow, evalSeriesHom_X,
      PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← RingHom.comp_apply, hhom,
      RingHom.comp_apply, PowerSeries.coeff_zero_C]
    · intro j hj hjl
      rw [map_mul, map_pow, evalSeriesHom_X, ← RingHom.comp_apply, hhom, RingHom.comp_apply,
        PowerSeries.coeff_X_pow_mul']
      split_ifs with h
      · rw [PowerSeries.coeff_C, if_neg (by omega)]
      · rfl
    · simp
  · simp only [shrinkSeries, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_X_pow_mul']
    rw [← sum_filter]
    refine sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_range]
    omega

end SkeinStructure.PlaneCurve

end
