/-
Laplace's method for a sequence of integrands with a Gaussian limit.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Laplace's method

If `G k`, rescaled by `√k` about `0`, tends to `exp (-β s² / 2)` and is dominated by
`C exp (-c k t²)`, then `√k ∫_{-w}^{w} G k` tends to `√(2π / β)`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real

namespace SixJ

/-- **Laplace's method** for a sequence of integrands with a Gaussian limit.  The integrand may
depend on the index in any way, so that centres and parameters may move. -/
theorem tendsto_laplace {G : ℕ → ℝ → ℂ} {β : ℂ} (hβ : 0 < β.re) {w C c : ℝ} (hw : 0 < w)
    (hC : 0 ≤ C) (hc : 0 < c) (hcont : ∀ᶠ k in atTop, ContinuousOn (G k) (Icc (-w) w))
    (hdom : ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-w) w, ‖G k t‖ ≤ C * Real.exp (-(c * k * t ^ 2)))
    (hlim : ∀ s : ℝ,
      Tendsto (fun k : ℕ => G k (s / √k)) atTop (𝓝 (Complex.exp (-(β / 2) * s ^ 2)))) :
    Tendsto (fun k : ℕ => (√k : ℂ) * ∫ t in -w..w, G k t) atTop
      (𝓝 ((2 * π / β) ^ (1 / 2 : ℂ))) := by
  have hsub : ∀ᶠ k : ℕ in atTop, (√k : ℂ) * ∫ t in -w..w, G k t =
      ∫ s, (Ioc (-(w * √k)) (w * √k)).indicator (fun s => G k (s / √k)) s := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hs : (0 : ℝ) < √k := Real.sqrt_pos.2 (Nat.cast_pos.2 hk)
    rw [integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by nlinarith : -(w * √k) ≤ w * √k),
      intervalIntegral.integral_comp_div _ hs.ne', Complex.real_smul]
    congr 2 <;> field_simp
  refine Tendsto.congr' (hsub.mono fun k hk => hk.symm) ?_
  have hg : (2 * (π : ℂ) / β) ^ (1 / 2 : ℂ) = ∫ s : ℝ, Complex.exp (-(β / 2) * s ^ 2) := by
    rw [integral_gaussian_complex (by simpa using hβ)]
    congr 1
    have : β ≠ 0 := fun h => by simp [h] at hβ
    field_simp
  rw [hg]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => C * Real.exp (-c * s ^ 2)) ?_ ?_ ((integrable_exp_neg_mul_sq hc).const_mul C) ?_
  · filter_upwards [hcont, eventually_gt_atTop 0] with k hk hk0
    have hs : (0 : ℝ) < √k := Real.sqrt_pos.2 (Nat.cast_pos.2 hk0)
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2 ?_
    exact (ContinuousOn.comp hk ((continuous_id.div_const _).continuousOn) fun s hs' =>
      ⟨(le_div_iff₀ hs).2 (by simp only [id_eq]; linarith [hs'.1]),
        (div_le_iff₀ hs).2 (by simp only [id_eq]; linarith [hs'.2])⟩
      ).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hdom, eventually_gt_atTop 0] with k hk hk0
    refine Eventually.of_forall fun s => ?_
    have hs : (0 : ℝ) < √k := Real.sqrt_pos.2 (Nat.cast_pos.2 hk0)
    by_cases hsI : s ∈ Ioc (-(w * √k)) (w * √k)
    · rw [indicator_of_mem hsI]
      refine (hk (s / √k) ⟨?_, ?_⟩).trans_eq ?_
      · rw [le_div_iff₀ hs]; linarith [hsI.1]
      · rw [div_le_iff₀ hs]; linarith [hsI.2]
      · rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k), mul_assoc c,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk0.ne'), neg_mul]
    · rw [indicator_of_notMem hsI, norm_zero]
      positivity
  · refine Eventually.of_forall fun s => (hlim s).congr' ?_
    have ht : Tendsto (fun k : ℕ => w * √k) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hw
    filter_upwards [ht.eventually_gt_atTop |s|] with k hk
    rw [indicator_of_mem]
    exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩

end SixJ
