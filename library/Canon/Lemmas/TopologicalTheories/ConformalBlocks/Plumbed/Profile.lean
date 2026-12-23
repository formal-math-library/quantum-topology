/-
The radial profile of the band of a plumbing, and radial maps of the plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant

/-!
# The profile of a plumbing band

The logarithm of the modulus of the coordinate on the band is `ℓ / 2 + ρ` near the seam `ρ = 0`,
is `log ρ` for `ρ ≥ 2 κ` and `ℓ - log (λ |ρ|)` for `ρ ≤ -2 κ`, and is increasing when `ℓ`, the
logarithm of the parameter, is small enough.  A radial map of the plane multiplies each direction
by the exponential of a function of the modulus.

## Main definitions

* `FarTopology.ConformalBlocks.bandStep`, `FarTopology.ConformalBlocks.logModulus`: the profile.
* `FarTopology.ConformalBlocks.radialMap`: the radial maps.

## Main results

* `FarTopology.ConformalBlocks.bijOn_logModulus`: the profile maps the band to its annulus.
* `FarTopology.ConformalBlocks.det_fderiv_radialMap`: the Jacobian of a radial map.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace FarTopology.ConformalBlocks

variable {κ lam ℓ ρ : ℝ}

/-- The step from `0` below `κ` to `1` above `2 κ`. -/
def bandStep (κ ρ : ℝ) : ℝ :=
  Real.smoothTransition (ρ / κ - 1)

/-- The step is smooth. -/
theorem contDiff_bandStep (κ : ℝ) : ContDiff ℝ ∞ (bandStep κ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const κ).sub contDiff_const)

/-- The step vanishes up to `κ`. -/
theorem bandStep_eq_zero (hκ : 0 < κ) (h : ρ ≤ κ) : bandStep κ ρ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hκ]; exact h)

/-- The step is one from `2 κ` on. -/
theorem bandStep_eq_one (hκ : 0 < κ) (h : 2 * κ ≤ ρ) : bandStep κ ρ = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hκ]; linarith)

/-- The step is monotone. -/
theorem monotone_bandStep (hκ : 0 < κ) : Monotone (bandStep κ) := fun _ _ h =>
  Real.smoothTransition.monotone (by gcongr)

/-- The logarithm of the modulus of the coordinate on the band, for the logarithm `ℓ` of the
parameter and the ratio `lam` of the scales at the two sides. -/
def logModulus (κ lam ℓ ρ : ℝ) : ℝ :=
  ℓ / 2 + ρ + bandStep κ ρ * (Real.log ρ - ℓ / 2 - ρ) +
    bandStep κ (-ρ) * (ℓ / 2 - Real.log lam - Real.log ρ - ρ)

/-- Near the seam the profile is linear. -/
theorem logModulus_of_abs_le (hκ : 0 < κ) (h : |ρ| ≤ κ) :
    logModulus κ lam ℓ ρ = ℓ / 2 + ρ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [logModulus, bandStep_eq_zero hκ h2, bandStep_eq_zero hκ (show -ρ ≤ κ by linarith)]

/-- On the outer collar of the first side the profile is the logarithm. -/
theorem logModulus_of_two_mul_le (hκ : 0 < κ) (h : 2 * κ ≤ ρ) :
    logModulus κ lam ℓ ρ = Real.log ρ := by
  simp [logModulus, bandStep_eq_one hκ h, bandStep_eq_zero hκ (show -ρ ≤ κ by linarith)]

/-- On the outer collar of the second side the profile is the logarithm of `t / (λ |ρ|)`. -/
theorem logModulus_of_le_neg (hκ : 0 < κ) (h : ρ ≤ -(2 * κ)) :
    logModulus κ lam ℓ ρ = ℓ - Real.log lam - Real.log ρ := by
  rw [logModulus, bandStep_eq_zero hκ (show ρ ≤ κ by linarith),
    bandStep_eq_one hκ (show 2 * κ ≤ -ρ by linarith)]
  ring

/-- The profile is smooth in the scale, the parameter and the radius. -/
theorem contDiffAt_logModulus (hκ : 0 < κ) {a : ℝ × ℝ × ℝ} (ha : 0 < a.1) :
    ContDiffAt ℝ ∞ (fun b : ℝ × ℝ × ℝ => logModulus κ b.1 b.2.1 b.2.2) a := by
  by_cases hρ : a.2.2 = 0
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun b : ℝ × ℝ × ℝ => b.2.1 / 2 + b.2.2)
      (((contDiffAt_fst.comp a contDiffAt_snd).div_const 2).add
        (contDiffAt_snd.comp a contDiffAt_snd)) ?_
    have h : ∀ᶠ b : ℝ × ℝ × ℝ in 𝓝 a, |b.2.2| < κ :=
      (isOpen_lt (continuous_snd.snd.abs) continuous_const).mem_nhds (by simpa [hρ] using hκ)
    exact h.mono fun b hb => logModulus_of_abs_le hκ hb.le
  · have h1 : ContDiffAt ℝ ∞ (fun b : ℝ × ℝ × ℝ => b.2.1 / 2) a :=
      (contDiffAt_fst.comp a contDiffAt_snd).div_const 2
    have h2 : ContDiffAt ℝ ∞ (fun b : ℝ × ℝ × ℝ => b.2.2) a :=
      contDiffAt_snd.comp a contDiffAt_snd
    have h3 := (contDiff_bandStep κ).contDiffAt.comp a h2
    have h4 := (contDiff_bandStep κ).contDiffAt.comp a h2.neg
    have hl := h2.log hρ
    exact ((h1.add h2).add (h3.mul ((hl.sub h1).sub h2))).add
      (h4.mul (((h1.sub (contDiffAt_fst.log ha.ne')).sub hl).sub h2))

/-- The bound on the logarithm of the parameter below which the profile is increasing. -/
def logParameterBound (κ lam : ℝ) : ℝ :=
  min (2 * (Real.log κ - 2 * κ)) (2 * (Real.log lam + Real.log κ - 2 * κ))

/-- A derivative of the step is not negative, and vanishes outside `[κ, 2 κ]`. -/
theorem deriv_bandStep_nonneg (hκ : 0 < κ) (ρ : ℝ) :
    0 ≤ deriv (bandStep κ) ρ ∧ (deriv (bandStep κ) ρ ≠ 0 → κ ≤ ρ ∧ ρ ≤ 2 * κ) := by
  refine ⟨(monotone_bandStep hκ).deriv_nonneg, fun h => ⟨?_, ?_⟩⟩ <;> by_contra hc <;>
    refine h ?_
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_, deriv_const]
    filter_upwards [Iio_mem_nhds (not_le.1 hc)] with x hx using bandStep_eq_zero hκ hx.le
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_, deriv_const]
    filter_upwards [Ioi_mem_nhds (not_le.1 hc)] with x hx using bandStep_eq_one hκ hx.le

/-- The derivative of the profile is positive. -/
theorem deriv_logModulus_pos (hκ : 0 < κ) (hℓ : ℓ ≤ logParameterBound κ lam) (ρ : ℝ) :
    0 < deriv (logModulus κ lam ℓ) ρ := by
  obtain ⟨hℓ₁, hℓ₂⟩ := le_min_iff.1 hℓ
  by_cases hρ : |ρ| < κ
  · rw [Filter.EventuallyEq.deriv_eq (f := fun x => ℓ / 2 + x)
      ((continuous_abs.continuousAt.eventually_lt continuousAt_const hρ).mono fun x hx =>
        logModulus_of_abs_le hκ hx.le)]
    simp
  have hρ0 : ρ ≠ 0 := fun h => hρ (by simpa [h] using hκ)
  have hd : ∀ x, HasDerivAt (bandStep κ) (deriv (bandStep κ) x) x := fun x =>
    ((contDiff_bandStep κ).differentiable (by simp) x).hasDerivAt
  have hl := Real.hasDerivAt_log hρ0
  have hA := ((hl.sub_const (ℓ / 2)).sub (hasDerivAt_id' ρ))
  have hB := (((hasDerivAt_const ρ (ℓ / 2 - Real.log lam)).sub hl).sub (hasDerivAt_id' ρ))
  have hneg := (hd (-ρ)).comp ρ (hasDerivAt_neg ρ)
  have key := (((hasDerivAt_id' ρ).const_add (ℓ / 2)).add ((hd ρ).mul hA)).add (hneg.mul hB)
  rw [show deriv (logModulus κ lam ℓ) ρ = _ from key.deriv]
  simp only [Function.comp_apply, Pi.sub_apply]
  obtain ⟨hT, hTs⟩ := deriv_bandStep_nonneg hκ ρ
  obtain ⟨hU, hUs⟩ := deriv_bandStep_nonneg hκ (-ρ)
  have hT1 : bandStep κ ρ ≤ 1 := Real.smoothTransition.le_one _
  have hU1 : bandStep κ (-ρ) ≤ 1 := Real.smoothTransition.le_one _
  have hT0 : 0 ≤ bandStep κ ρ := Real.smoothTransition.nonneg _
  have hU0 : 0 ≤ bandStep κ (-ρ) := Real.smoothTransition.nonneg _
  have hTA : 0 ≤ deriv (bandStep κ) ρ * (Real.log ρ - ℓ / 2 - ρ) := by
    by_cases h : deriv (bandStep κ) ρ = 0
    · simp [h]
    obtain ⟨ha, hb⟩ := hTs h
    have := Real.log_le_log hκ ha
    exact mul_nonneg hT (by linarith)
  have hUB : deriv (bandStep κ) (-ρ) * (ℓ / 2 - Real.log lam - Real.log ρ - ρ) ≤ 0 := by
    by_cases h : deriv (bandStep κ) (-ρ) = 0
    · simp [h]
    obtain ⟨ha, hb⟩ := hUs h
    have hlog := Real.log_le_log hκ ha
    rw [Real.log_neg_eq_log] at hlog
    exact mul_nonpos_of_nonneg_of_nonpos hU (by linarith)
  rcases lt_or_gt_of_ne hρ0 with h | h
  · rw [bandStep_eq_zero hκ (show ρ ≤ κ by linarith)] at hT0 hT1 ⊢
    have hp : 0 < -ρ⁻¹ := by
      rw [← inv_neg]
      exact inv_pos.2 (by linarith)
    rcases hU1.lt_or_eq with h' | h'
    · nlinarith [mul_nonneg hU0 hp.le]
    · rw [h']
      nlinarith
  · rw [bandStep_eq_zero hκ (show -ρ ≤ κ by linarith)] at hU0 hU1 ⊢
    have hp : 0 < ρ⁻¹ := inv_pos.2 h
    rcases hT1.lt_or_eq with h' | h'
    · nlinarith [mul_nonneg hT0 hp.le]
    · rw [h']
      nlinarith

/-- The profile is increasing. -/
theorem strictMono_logModulus (hκ : 0 < κ) (hℓ : ℓ ≤ logParameterBound κ lam) :
    StrictMono (logModulus κ lam ℓ) :=
  strictMono_of_deriv_pos (deriv_logModulus_pos hκ hℓ)

/-- The profile is continuous in the radius. -/
theorem continuous_logModulus (hκ : 0 < κ) (hℓ : ℓ ≤ logParameterBound κ lam) :
    Continuous (logModulus κ lam ℓ) :=
  continuous_iff_continuousAt.2 fun ρ =>
    (differentiableAt_of_deriv_ne_zero (deriv_logModulus_pos hκ hℓ ρ).ne').continuousAt

/-- **The profile maps an interval over the band onto the logarithms of the annulus.** -/
theorem bijOn_logModulus {δ : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hℓ : ℓ ≤ logParameterBound κ lam) (hδ : 2 * κ ≤ δ) (hδ' : 2 * κ * lam ≤ δ) :
    BijOn (logModulus κ lam ℓ) (Ioo (-(δ / lam)) δ) (Ioo (ℓ - Real.log δ) (Real.log δ)) := by
  have hδ0 : 0 < δ := by linarith
  have h1 : logModulus κ lam ℓ δ = Real.log δ := logModulus_of_two_mul_le hκ hδ
  have h2 : logModulus κ lam ℓ (-(δ / lam)) = ℓ - Real.log δ := by
    rw [logModulus_of_le_neg hκ (neg_le_neg ((le_div_iff₀ hlam).2 hδ')), Real.log_neg_eq_log,
      Real.log_div hδ0.ne' hlam.ne']
    ring
  have hm := strictMono_logModulus hκ hℓ
  rw [← h2, ← h1]
  refine ⟨fun x hx => ⟨hm hx.1, hm hx.2⟩, hm.injective.injOn, ?_⟩
  exact intermediate_value_Ioo (by linarith [div_pos hδ0 hlam])
    (continuous_logModulus hκ hℓ).continuousOn

/-- The map of the punctured plane which keeps directions and has modulus `exp (k ‖ζ‖)`. -/
def radialMap (k : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  (Real.exp (k ‖ζ‖) * ‖ζ‖⁻¹ : ℝ) * ζ

/-- The modulus of a radial map. -/
theorem norm_radialMap (k : ℝ → ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ‖radialMap k ζ‖ = Real.exp (k ‖ζ‖) := by
  rw [radialMap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hζ), mul_one]

/-- **The derivative of a radial map has the Jacobian `k' exp (2 k) / ρ`.** -/
theorem det_fderiv_radialMap {k : ℝ → ℝ} {ζ : ℂ} {k' : ℝ} (hζ : ζ ≠ 0)
    (hk : HasDerivAt k k' ‖ζ‖) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (radialMap k) D ζ ∧
      D.det = k' * Real.exp (k ‖ζ‖) ^ 2 / ‖ζ‖ := by
  have hn0 : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.2 hζ
  have hn : HasFDerivAt (fun z : ℂ => ‖z‖) ((‖ζ‖⁻¹) • innerSL ℝ ζ) ζ := by
    have h := (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt.sqrt (pow_ne_zero _ hn0)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num
  have hcoef := (hk.exp.comp_hasFDerivAt ζ hn).mul ((hasDerivAt_inv hn0).comp_hasFDerivAt ζ hn)
  refine ⟨_, (Complex.ofRealCLM.hasFDerivAt.comp ζ hcoef).mul (hasFDerivAt_id ζ), ?_⟩
  show LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have hsq : ‖ζ‖ ^ 2 = ζ.re * ζ.re + ζ.im * ζ.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply, Complex.exp_ofReal_re, -Complex.ofReal_pow]
  field_simp
  linear_combination (‖ζ‖ ^ 2 * (1 - k' * ‖ζ‖)) * hsq

end FarTopology.ConformalBlocks

end
