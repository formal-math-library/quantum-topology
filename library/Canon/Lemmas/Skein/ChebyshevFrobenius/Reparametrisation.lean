/-
The reparametrisation of a band that runs through the window of a ball at a given speed.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Reparametrisation of a band through a window

A band of a framed link runs through the strip window of a ball at the speed `c₀`, with
`6 |c₀| < 1`.  This file gives the change of parameter of the band that is used by the tube
adapted to the ball: a smooth function `S` with nowhere vanishing derivative, with
`S (x + 1) = S x ± 1`, which is affine of slope `8 c₀` on the window `|x - 1/2| ≤ 1/3`.

## Main results

* `Skein.KCF.plateauBump`: a smooth function of period `1` with values in `[0, 1]`, equal to `1`
  on `|x| ≤ 1/8` and to `0` on `[1/6, 5/6]`.
* `Skein.KCF.exists_reparametrisation`: the reparametrisation.

The function `S` is `t₀ ± ∫ 1/2..x, (κ + (1 - κ) β / ι₀)` with `κ = 8 |c₀| < 4/3`, `β` the bump and
`ι₀ ≥ 1/4` its integral over a period: the integrand is `κ` on the window, it has integral `1`
over a period, and it is positive because `ι₀ ≥ 1/4 > 1 - 1/κ`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.KCF

/-- A smooth function of period `1` with values in `[0, 1]`: it is `1` at distance at most `1/8`
from the integers and `0` at distance at least `1/6` from them. -/
def plateauBump (x : ℝ) : ℝ :=
  Real.smoothTransition (5 * Real.cos (2 * Real.pi * x) - 5 / 2)

/-- The plateau bump is smooth. -/
theorem contDiff_plateauBump : ContDiff ℝ ∞ plateauBump :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).sub
      contDiff_const)

/-- The plateau bump has period `1`. -/
theorem plateauBump_add_one (x : ℝ) : plateauBump (x + 1) = plateauBump x := by
  unfold plateauBump
  rw [mul_add, mul_one, Real.cos_add_two_pi]

/-- The plateau bump is nonnegative. -/
theorem plateauBump_nonneg (x : ℝ) : 0 ≤ plateauBump x :=
  Real.smoothTransition.nonneg _

/-- The plateau bump is at most `1`. -/
theorem plateauBump_le_one (x : ℝ) : plateauBump x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The plateau bump vanishes on `[1/6, 5/6]`. -/
theorem plateauBump_eq_zero {x : ℝ} (h₁ : 1 / 6 ≤ x) (h₂ : x ≤ 5 / 6) : plateauBump x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hcos : Real.cos (2 * Real.pi * x) ≤ 1 / 2 := by
    rcases le_total x (1 / 2) with hx | hx
    · rw [← Real.cos_pi_div_three]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    · rw [← Real.cos_two_pi_sub (2 * Real.pi * x), ← Real.cos_pi_div_three]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
  linarith

/-- The plateau bump is `1` on `|x| ≤ 1/8`. -/
theorem plateauBump_eq_one {x : ℝ} (h : |x| ≤ 1 / 8) : plateauBump x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hcos : Real.sqrt 2 / 2 ≤ Real.cos (2 * Real.pi * x) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_abs (2 * Real.pi * x)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hs : (7 : ℝ) / 5 ≤ Real.sqrt 2 := (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  linarith

/-- The integral of the plateau bump over a period is at least `1/4`. -/
theorem quarter_le_integral_plateauBump : 1 / 4 ≤ ∫ x in (0 : ℝ)..1, plateauBump x := by
  have hper : Function.Periodic plateauBump 1 := plateauBump_add_one
  have hc : Continuous plateauBump := contDiff_plateauBump.continuous
  have h1 : ∫ x in (0 : ℝ)..1, plateauBump x = ∫ x in (-1 / 2 : ℝ)..1 / 2, plateauBump x := by
    have h := hper.intervalIntegral_add_eq 0 (-1 / 2)
    rw [zero_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
    exact h
  have hA : 0 ≤ ∫ x in (-1 / 2 : ℝ)..-1 / 8, plateauBump x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => plateauBump_nonneg x
  have hC : 0 ≤ ∫ x in (1 / 8 : ℝ)..1 / 2, plateauBump x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => plateauBump_nonneg x
  have hB : ∫ x in (-1 / 8 : ℝ)..1 / 8, plateauBump x = 1 / 4 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · rw [intervalIntegral.integral_const]
      norm_num
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact plateauBump_eq_one (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (b := -1 / 8)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := -1 / 8) (b := 1 / 8)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), hB]
  linarith

/-- **The reparametrisation of a band through a window.**  For a speed `c₀ ≠ 0` with
`6 |c₀| < 1` there is a smooth function `S` with nowhere vanishing derivative, with
`S (x + 1) = S x + m` for a sign `m = ±1`, which on the window `|x - 1/2| ≤ 1/3` is the affine
function `t₀ + c₀ (8 (x - 1/2))`. -/
theorem exists_reparametrisation {t₀ c₀ : ℝ} (hc₀ : c₀ ≠ 0) (h : 6 * |c₀| < 1) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ (∀ x, deriv S x ≠ 0) ∧
      (∃ m : ℤ, |m| = 1 ∧ ∀ x, S (x + 1) = S x + m) ∧
      ∀ x, |x - 1 / 2| ≤ 1 / 3 → S x = t₀ + c₀ * (8 * (x - 1 / 2)) := by
  obtain ⟨ι₀, hι₀⟩ : ∃ ι₀ : ℝ, ι₀ = ∫ x in (0 : ℝ)..1, plateauBump x := ⟨_, rfl⟩
  have hι : 1 / 4 ≤ ι₀ := hι₀ ▸ quarter_le_integral_plateauBump
  have hιpos : 0 < ι₀ := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 8 * |c₀| := ⟨_, rfl⟩
  have hκpos : 0 < κ := by
    rw [hκ]
    have := abs_pos.2 hc₀
    positivity
  have hκlt : κ < 4 / 3 := by linarith
  -- the derivative of the reparametrisation, up to sign
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun x => κ + (1 - κ) / ι₀ * plateauBump x := ⟨_, rfl⟩
  have hg : ContDiff ℝ ∞ g := by
    rw [hgdef]
    exact contDiff_const.add (contDiff_const.mul contDiff_plateauBump)
  have hgc : Continuous g := hg.continuous
  have hgper : Function.Periodic g 1 := fun x => by
    rw [hgdef]
    simp only [plateauBump_add_one]
  have hgpos : ∀ x, 0 < g x := by
    intro x
    have h0 := plateauBump_nonneg x
    have h1 := plateauBump_le_one x
    rw [hgdef]
    rcases le_total κ 1 with hk | hk
    · have : 0 ≤ (1 - κ) / ι₀ * plateauBump x :=
        mul_nonneg (div_nonneg (by linarith) hιpos.le) h0
      simp only
      linarith
    · have h2 : (1 - κ) * 4 ≤ (1 - κ) / ι₀ := by
        rw [le_div_iff₀ hιpos]
        nlinarith [mul_nonneg (sub_nonneg.2 hk) (by linarith : (0 : ℝ) ≤ 4 * ι₀ - 1)]
      have h3 : (1 - κ) / ι₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hιpos.le
      have h4 : (1 - κ) / ι₀ ≤ (1 - κ) / ι₀ * plateauBump x := by
        nlinarith [mul_nonneg (neg_nonneg.2 h3) (sub_nonneg.2 h1)]
      simp only
      linarith
  have hgwin : ∀ x, 1 / 6 ≤ x → x ≤ 5 / 6 → g x = κ := by
    intro x h1 h2
    rw [hgdef]
    simp only [plateauBump_eq_zero h1 h2, mul_zero, add_zero]
  have hgint : ∫ x in (0 : ℝ)..1, g x = 1 := by
    have hpc : Continuous plateauBump := contDiff_plateauBump.continuous
    have h1 : ∫ x in (0 : ℝ)..1, g x =
        (∫ _ in (0 : ℝ)..1, κ) + ∫ x in (0 : ℝ)..1, (1 - κ) / ι₀ * plateauBump x := by
      rw [hgdef]
      exact intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        ((continuous_const.mul hpc).intervalIntegrable _ _)
    rw [h1, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, ← hι₀,
      smul_eq_mul, div_mul_cancel₀ _ hιpos.ne']
    ring
  -- its primitive
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → ℝ, A = fun x => ∫ t in (1 / 2 : ℝ)..x, g t := ⟨_, rfl⟩
  have hAderiv : ∀ x, HasDerivAt A (g x) x := fun x => by
    rw [hAdef]
    exact (hgc.integral_hasStrictDerivAt (1 / 2) x).hasDerivAt
  have hA : ContDiff ℝ ∞ A := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hAderiv x).differentiableAt, ?_⟩
    have : deriv A = g := funext fun x => (hAderiv x).deriv
    rw [this]
    exact hg
  have hAshift : ∀ x, A (x + 1) = A x + 1 := by
    intro x
    have h1 : ∫ t in x..x + 1, g t = 1 := by
      rw [hgper.intervalIntegral_add_eq x 0, zero_add, hgint]
    rw [hAdef]
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := x)
      (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _), h1]
  have hAwin : ∀ x, |x - 1 / 2| ≤ 1 / 3 → A x = κ * (x - 1 / 2) := by
    intro x hx
    rw [abs_le] at hx
    rw [hAdef]
    simp only
    rw [intervalIntegral.integral_congr (g := fun _ => κ)]
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    · intro t ht
      rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hgwin t (by linarith) (by linarith [hx.2])
      · exact hgwin t (by linarith [hx.1]) (by linarith)
  -- the sign of the speed
  obtain ⟨m, hm, hmc⟩ : ∃ m : ℤ, |m| = 1 ∧ (m : ℝ) * |c₀| = c₀ := by
    rcases lt_or_gt_of_ne hc₀ with hneg | hpos
    · exact ⟨-1, by simp, by rw [abs_of_neg hneg]; push_cast; ring⟩
    · exact ⟨1, by simp, by rw [abs_of_pos hpos]; push_cast; ring⟩
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0
    have hm' : m = 0 := by exact_mod_cast h0
    rw [hm'] at hm
    simp at hm
  refine ⟨fun x => t₀ + m * A x, contDiff_const.add (contDiff_const.mul hA), fun x => ?_,
    ⟨m, hm, fun x => ?_⟩, fun x hx => ?_⟩
  · have hd : HasDerivAt (fun x => t₀ + (m : ℝ) * A x) ((m : ℝ) * g x) x :=
      ((hAderiv x).const_mul (m : ℝ)).const_add t₀
    rw [hd.deriv]
    exact mul_ne_zero hm0 (hgpos x).ne'
  · simp only
    rw [hAshift]
    ring
  · simp only
    rw [hAwin x hx, hκ]
    linear_combination (8 * (x - 1 / 2)) * hmc

end Skein.KCF
