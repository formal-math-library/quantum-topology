/-
One-parameter groups of power series.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log

/-!
# One-parameter groups of power series

A one-parameter group of real power series `e t` has a generator `g`, with `de/dt = g e` in every
coefficient.  Examples are the powers `(1 + X) ^ t`, with the generator `log (1 + X)`, and the
exponentials `exp (t X)`, with the generator `X`.

## Main definitions

* `Supplements.IsSeriesGroup`: one-parameter groups of series and their generators.

## Main results

* `Supplements.isSeriesGroup_binomialSeries`, `Supplements.isSeriesGroup_exp`
* `Supplements.IsSeriesGroup.exists_integral`: the integral of the inverses.

This file contains lemmas and auxiliary definitions only.
-/

open Finset PowerSeries

noncomputable section

namespace Supplements

/-- The series `e t` are a one-parameter group with the generator `g`, a series without constant
term. -/
structure IsSeriesGroup (e : ℝ → PowerSeries ℝ) (g : PowerSeries ℝ) : Prop where
  zero : e 0 = 1
  add : ∀ s t, e (s + t) = e s * e t
  hasDerivAt : ∀ n t, HasDerivAt (fun s => coeff n (e s)) (coeff n (g * e t)) t
  constantCoeff : g.constantCoeff = 0

namespace IsSeriesGroup

variable {e : ℝ → PowerSeries ℝ} {g : PowerSeries ℝ} (h : IsSeriesGroup e g)

include h

theorem mul_neg (t : ℝ) : e t * e (-t) = 1 := by
  rw [← h.add, add_neg_cancel, h.zero]

theorem hasDerivAt_neg (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => coeff n (e (-s))) (coeff n (-g * e (-t))) t :=
  ((h.hasDerivAt n (-t)).scomp t (_root_.hasDerivAt_neg t)).congr_deriv (by simp)

theorem constantCoeff_eq_one (t : ℝ) : (e t).constantCoeff = 1 := by
  have h1 : ∀ s, HasDerivAt (fun s => coeff 0 (e s)) 0 s := fun s =>
    (h.hasDerivAt 0 s).congr_deriv (by simp [h.constantCoeff])
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) t 0
  simpa [h.zero] using h2

/-- **The integral of the inverses** of the group from zero to one has an inverse. -/
theorem exists_integral : ∃ j : ℝ → PowerSeries ℝ, j 0 = 0 ∧ IsUnit (j 1) ∧
    ∀ n t, HasDerivAt (fun s => coeff n (j s)) (coeff n (e (-t))) t := by
  have hc : ∀ n, Continuous fun s => coeff n (e (-s)) := fun n =>
    continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_neg n t).continuousAt
  refine ⟨fun t => .mk fun n => ∫ s in (0 : ℝ)..t, coeff n (e (-s)), ext fun n => by simp,
    isUnit_iff_constantCoeff.2 ?_, fun n t => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp [h.constantCoeff_eq_one]
  · simpa using ((hc n).integral_hasStrictDerivAt 0 t).hasDerivAt

end IsSeriesGroup

/-- **The exponentials** `exp (t X)`. -/
theorem isSeriesGroup_exp : IsSeriesGroup (fun t => rescale t (exp ℝ)) X where
  zero := ext fun n => by simp
  add s t := (exp_mul_exp_eq_exp_add s t).symm
  hasDerivAt n t := by
    cases n with
    | zero => simpa using hasDerivAt_const t (1 : ℝ)
    | succ n =>
      rw [coeff_succ_X_mul]
      simp only [coeff_rescale, coeff_exp]
      refine ((hasDerivAt_pow (n + 1) t).mul_const _).congr_deriv ?_
      simp [Nat.factorial_succ]
      field_simp
  constantCoeff := constantCoeff_X

section Binomial

theorem succ_mul_choose_succ (s : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.choose s (n + 1) = s * Ring.choose (s - 1) n := by
  have h := Ring.choose_smul_choose s (n := n + 1) (k := 1) (by omega)
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel] at h
  exact_mod_cast h

theorem choose_succ_eq (n : ℕ) : (fun s : ℝ => Ring.choose s (n + 1)) =
    fun s => ((n : ℝ) + 1)⁻¹ * (s * Ring.choose (s - 1) n) :=
  funext fun s => by rw [← succ_mul_choose_succ, inv_mul_cancel_left₀ (by positivity)]

theorem differentiable_choose (n : ℕ) : Differentiable ℝ fun s : ℝ => Ring.choose s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ_eq]
    exact (differentiable_id.mul (ih.comp (differentiable_id.sub_const 1))).const_mul _

theorem choose_neg_one (n : ℕ) : Ring.choose (-1 : ℝ) n = (-1) ^ n := by
  rw [Ring.choose_neg, add_sub_cancel_left, Ring.choose_natCast, Nat.choose_self, Nat.cast_one,
    Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul, mul_one]
  push_cast
  rfl

theorem hasDerivAt_choose_zero (n : ℕ) : HasDerivAt (fun s : ℝ => Ring.choose s n)
    (coeff n (log ℝ)) 0 := by
  cases n with
  | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | succ n =>
    rw [choose_succ_eq]
    refine (((hasDerivAt_id (0 : ℝ)).mul ((differentiable_choose n).comp
      (differentiable_id.sub_const 1) 0).hasDerivAt).const_mul ((n : ℝ) + 1)⁻¹).congr_deriv ?_
    simp [choose_neg_one]
    ring

/-- **The powers** `(1 + X) ^ t`. -/
theorem isSeriesGroup_binomialSeries :
    IsSeriesGroup (fun t => binomialSeries ℝ t) (log ℝ) where
  zero := binomialSeries_zero
  add := binomialSeries_add
  hasDerivAt n t := by
    have h : HasDerivAt (fun s : ℝ => ∑ p ∈ antidiagonal n, Ring.choose s p.1 * Ring.choose t p.2)
        (∑ p ∈ antidiagonal n, coeff p.1 (log ℝ) * Ring.choose t p.2) (t - t) := by
      rw [sub_self]
      exact HasDerivAt.fun_sum fun p _ => (hasDerivAt_choose_zero p.1).mul_const _
    refine ((h.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · have h1 := Ring.add_choose_eq n (Commute.all (s - t) t)
      rw [sub_add_cancel] at h1
      simpa using h1
    · simp [coeff_mul]
  constantCoeff := by simp [← coeff_zero_eq_constantCoeff_apply]

end Binomial

end Supplements
