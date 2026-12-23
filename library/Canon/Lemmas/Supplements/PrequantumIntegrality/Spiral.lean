/-
Products of smooth functions that vanish to infinite order at a point with functions that oscillate
there.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth spirals

A smooth function `f` on the line that vanishes on the negative half vanishes to infinite order at
the origin.  So the products `exp(iλ/s) s⁻ᵐ f(s)` are smooth too, although they may wind around the
origin infinitely often.

## Main results

* `Supplements.PrequantumIntegrality.contDiff_exp_inv_mul`: these products are smooth.
* `Supplements.PrequantumIntegrality.exists_hasDerivAt_div_sq`: a primitive of `f(s) / s²`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Supplements.PrequantumIntegrality

variable {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ s ≤ 0, f s = 0)
include hf hf0

/-- The derivative vanishes on the negative half of the line too. -/
theorem deriv_eq_zero_of_nonpos : ∀ s ≤ 0, deriv f s = 0 := by
  have h1 : EqOn (deriv f) 0 (Iio 0) := fun s hs => by
    have h2 : f =ᶠ[𝓝 s] fun _ => 0 := eventually_of_mem (Iio_mem_nhds hs) fun x hx => hf0 x hx.le
    rw [h2.deriv_eq, deriv_const]
    rfl
  intro s hs
  exact h1.closure (hf.continuous_deriv (by simp)) continuous_const (closure_Iio (0 : ℝ) ▸ hs)

/-- The function vanishes to infinite order. -/
theorem exists_norm_le_pow (N : ℕ) : ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ C * s ^ N := by
  induction N generalizing f with
  | zero =>
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuous.continuousOn (s := Icc (0 : ℝ) 1))
    exact ⟨C, fun s hs => by simpa using hC s hs⟩
  | succ N ih =>
    obtain ⟨C, hC⟩ := ih (contDiff_infty_iff_deriv.1 hf).2 (deriv_eq_zero_of_nonpos hf hf0)
    refine ⟨C, fun s hs => ?_⟩
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1 (by simp))
    have h1 := (convex_Icc 0 s).norm_image_sub_le_of_norm_deriv_le (f := f) (C := C * s ^ N)
      (fun x _ => hf.differentiable (by simp) x) (fun x hx => (hC x ⟨hx.1, hx.2.trans hs.2⟩).trans
        (by gcongr; exacts [hx.1, hx.2])) (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1)
    rwa [hf0 0 le_rfl, sub_zero, sub_zero, Real.norm_of_nonneg hs.1, mul_assoc, ← pow_succ] at h1

/-- The derivatives of the products are combinations of such products. -/
theorem hasDerivAt_exp_inv_mul (l : ℝ) (m : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((l * s⁻¹ : ℝ) * Complex.I) * (s⁻¹ ^ m : ℝ) * f s)
      (Complex.exp ((l * s⁻¹ : ℝ) * Complex.I) * (s⁻¹ ^ m : ℝ) * deriv f s -
        m * (Complex.exp ((l * s⁻¹ : ℝ) * Complex.I) * (s⁻¹ ^ (m + 1) : ℝ) * f s) -
        l * Complex.I * (Complex.exp ((l * s⁻¹ : ℝ) * Complex.I) * (s⁻¹ ^ (m + 2) : ℝ) * f s))
      s := by
  rcases le_or_gt s 0 with hs | hs
  · rw [hf0 s hs, deriv_eq_zero_of_nonpos hf hf0 s hs]
    simp only [mul_zero, sub_zero]
    rcases hs.lt_or_eq with hs | rfl
    · refine (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq (eventually_of_mem
        (Iio_mem_nhds hs) fun x hx => ?_)
      simp [hf0 x (mem_Iio.1 hx).le]
    · obtain ⟨C, hC⟩ := exists_norm_le_pow hf hf0 (m + 2)
      have h1 := (Asymptotics.IsBigO.of_bound C (f := fun s : ℝ =>
        Complex.exp ((l * s⁻¹ : ℝ) * Complex.I) * (s⁻¹ ^ m : ℝ) * f s)
        (g := fun s : ℝ => ‖s - 0‖ ^ 2) (l := 𝓝 0) (by
          filter_upwards [Iio_mem_nhds one_pos] with x hx
          rcases le_or_gt x 0 with hx0 | hx0
          · have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1 (by simp))
            simp only [hf0 x hx0, mul_zero, norm_zero]
            positivity
          · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            refine (mul_le_mul_of_nonneg_left (hC x ⟨hx0.le, (mem_Iio.1 hx).le⟩)
              (by positivity)).trans_eq ?_
            rw [sub_zero, norm_pow, norm_norm, Real.norm_of_nonneg hx0.le, inv_pow, pow_add]
            field_simp)).hasFDerivAt (𝕜 := ℝ) one_lt_two
      simpa using h1.hasDerivAt
  · have h1 := hasDerivAt_inv hs.ne'
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp ((l * s⁻¹ : ℝ) * Complex.I))
        (Complex.exp ((l * s⁻¹ : ℝ) * Complex.I) * ((l * -(s ^ 2)⁻¹ : ℝ) * Complex.I)) s :=
      ((h1.const_mul l).ofReal_comp.mul_const Complex.I).cexp
    have h3 : HasDerivAt (fun s : ℝ => ((s⁻¹ ^ m : ℝ) : ℂ)) ((-m * s⁻¹ ^ (m + 1) : ℝ) : ℂ) s := by
      refine HasDerivAt.ofReal_comp ((h1.fun_pow m).congr_deriv ?_)
      rcases m with _ | m
      · simp
      · rw [Nat.add_sub_cancel, ← inv_pow]
        ring
    refine ((h2.fun_mul h3).fun_mul (hf.differentiable (by simp) s).hasDerivAt).congr_deriv ?_
    push_cast
    ring

/-- **Smooth spirals**: the product of a smooth function that vanishes on the negative half of the
line with a power of `1 / s` and with `exp(iλ / s)` is smooth. -/
theorem contDiff_exp_inv_mul (l : ℝ) (m : ℕ) : ContDiff ℝ ∞ fun s : ℝ =>
    Complex.exp ((l * s⁻¹ : ℝ) * Complex.I) * (s⁻¹ ^ m : ℝ) * f s := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing f m with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_exp_inv_mul hf hf0 l m s).continuousAt)
  | succ n ih =>
    refine (contDiff_succ_iff_deriv (n := n)).2
      ⟨fun s => (hasDerivAt_exp_inv_mul hf hf0 l m s).differentiableAt, by simp, ?_⟩
    rw [funext fun s => (hasDerivAt_exp_inv_mul hf hf0 l m s).deriv]
    exact ((ih (contDiff_infty_iff_deriv.1 hf).2 (deriv_eq_zero_of_nonpos hf hf0) m).sub
      (contDiff_const.mul (ih hf hf0 (m + 1)))).sub (contDiff_const.mul (ih hf hf0 (m + 2)))

omit hf hf0 in
/-- A primitive of `f(s) / s²`, for a smooth function that vanishes on the negative half of the
line. -/
theorem exists_hasDerivAt_div_sq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ s ≤ 0, f s = 0) :
    ∃ A : ℝ → ℝ, ∀ s, HasDerivAt A (f s / s ^ 2) s := by
  have h1 : Continuous fun s => f s / s ^ 2 := by
    have h2 := (contDiff_exp_inv_mul (f := fun s => (f s : ℂ))
      (Complex.ofRealCLM.contDiff.comp hf) (fun s hs => by simp [hf0 s hs]) 0 2).continuous
    refine (Complex.continuous_re.comp h2).congr fun s => ?_
    rw [Function.comp_apply, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re, inv_pow, mul_comm, div_eq_mul_inv]
  exact ⟨fun s => ∫ x in (0 : ℝ)..s, f x / x ^ 2, fun s =>
    intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable _ _)
      h1.aestronglyMeasurable.stronglyMeasurableAtFilter h1.continuousAt⟩

end Supplements.PrequantumIntegrality
