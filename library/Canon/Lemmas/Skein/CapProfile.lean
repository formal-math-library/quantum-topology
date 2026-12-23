/-
The profile of the standard cap of the boundary relations, and a smooth parametrisation of it.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The profile of the standard cap

The standard cap of the boundary relations of stated skein modules lies over the curve
`x₁² + 2 * smoothTransition (2 - x₀) = 1` of the half-plane, that is `x₁² = Q (x₀ - 3/2)` for the
function `Q δ = 1 - 2 * smoothTransition (1/2 - δ)`.  This function is smooth, equal to `1`
for `δ ≥ 1/2`, and for `|δ| < 1/2` it is `(exp a - 1) / (exp a + 1)` with `a = 2 δ / (1/4 - δ²)`.
So `Q δ = δ * R δ` for a smooth positive function `R`, and the curve `x₁² = Q (x₀ - c)` is
parametrised, smoothly and with nonzero velocity, by `p ↦ (c + p², p * √(R (p²)))`.

## Main definitions and statements

* `Skein.expSlope`: the smooth positive function `(exp a - 1) / a`.
* `Skein.capProfile`: the function `Q`.
* `Skein.capSlope`: the function `R`, smooth and positive, with `δ * R δ = Q δ`.
* `Skein.capCoord`: the function `p ↦ p * √(R (p²))`, smooth, odd, with square `Q (p²)`, equal to
  `1` where `p > 0` and `p² ≥ 1/2`, and with derivative `2` at `0`.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein

/-! ### The slope of the exponential function -/

/-- The function `a ↦ (exp a - 1) / a`, with the value `1` at `0`. -/
def expSlope : ℝ → ℝ :=
  dslope Real.exp 0

theorem mul_expSlope (a : ℝ) : a * expSlope a = Real.exp a - 1 := by
  have h := sub_smul_dslope Real.exp 0 a
  simpa [expSlope] using h

theorem expSlope_zero : expSlope 0 = 1 := by
  simp [expSlope, dslope_same]

theorem expSlope_pos (a : ℝ) : 0 < expSlope a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · have h1 := mul_expSlope a
    have h2 : Real.exp a < 1 := Real.exp_lt_one_iff.2 h
    by_contra hE
    have h3 : 0 ≤ a * expSlope a := mul_nonneg_of_nonpos_of_nonpos h.le (not_lt.1 hE)
    linarith
  · rw [expSlope_zero]
    exact one_pos
  · have h1 := mul_expSlope a
    have h2 : 1 < Real.exp a := Real.one_lt_exp_iff.2 h
    by_contra hE
    have h3 : a * expSlope a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.le (not_lt.1 hE)
    linarith

theorem contDiff_expSlope : ContDiff ℝ ∞ expSlope := by
  rw [contDiff_iff_contDiffAt]
  intro b
  by_cases hb : b = 0
  · subst hb
    obtain ⟨p, hp⟩ := (analyticAt_rexp : AnalyticAt ℝ Real.exp 0)
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · have h1 : expSlope =ᶠ[𝓝 b] fun x => (Real.exp x - 1) / x := by
      filter_upwards [isOpen_ne.mem_nhds hb] with x hx
      simp [expSlope, dslope_of_ne _ hx, slope_def_field]
    refine ContDiffAt.congr_of_eventuallyEq ?_ h1
    exact (Real.contDiff_exp.contDiffAt.sub contDiffAt_const).div contDiffAt_id hb

/-! ### The profile of the cap -/

/-- The function `Q δ = 1 - 2 * smoothTransition (1/2 - δ)`: the standard cap lies over the curve
`x₁² = Q (x₀ - 3/2)`. -/
def capProfile (δ : ℝ) : ℝ :=
  1 - 2 * Real.smoothTransition (1 / 2 - δ)

theorem contDiff_capProfile : ContDiff ℝ ∞ capProfile :=
  contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))

theorem capProfile_of_le {δ : ℝ} (h : 1 / 2 ≤ δ) : capProfile δ = 1 := by
  rw [capProfile, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem capProfile_of_le_neg {δ : ℝ} (h : δ ≤ -(1 / 2)) : capProfile δ = -1 := by
  rw [capProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem capProfile_le_one (δ : ℝ) : capProfile δ ≤ 1 := by
  have := Real.smoothTransition.nonneg (1 / 2 - δ)
  rw [capProfile]
  linarith

theorem neg_one_le_capProfile (δ : ℝ) : -1 ≤ capProfile δ := by
  have := Real.smoothTransition.le_one (1 / 2 - δ)
  rw [capProfile]
  linarith

/-- For `|δ| < 1/2` the profile is `(exp a - 1) / (exp a + 1)` with `a = 2 δ / (1/4 - δ²)`. -/
theorem capProfile_eq {δ : ℝ} (h : |δ| < 1 / 2) :
    capProfile δ = (Real.exp (2 * δ / (1 / 4 - δ ^ 2)) - 1) /
      (Real.exp (2 * δ / (1 / 4 - δ ^ 2)) + 1) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have ht : 0 < 1 / 2 - δ := by linarith
  have ht' : 0 < 1 - (1 / 2 - δ) := by linarith
  have hd : (1 : ℝ) / 4 - δ ^ 2 ≠ 0 := by nlinarith
  have ha : Real.exp (2 * δ / (1 / 4 - δ ^ 2)) =
      Real.exp (-(1 - (1 / 2 - δ))⁻¹) / Real.exp (-(1 / 2 - δ)⁻¹) := by
    have key : ∀ u v : ℝ, u ≠ 0 → v ≠ 0 → (v - u) / (u * v) = -v⁻¹ - -u⁻¹ := by
      intro u v hu hv
      field_simp
      ring
    have e : 2 * δ / (1 / 4 - δ ^ 2) =
        (1 - (1 / 2 - δ) - (1 / 2 - δ)) / ((1 / 2 - δ) * (1 - (1 / 2 - δ))) := by
      congr 1 <;> ring
    rw [← Real.exp_sub, e, key _ _ ht.ne' ht'.ne']
  have hu := Real.exp_pos (-(1 / 2 - δ)⁻¹)
  have hv := Real.exp_pos (-(1 - (1 / 2 - δ))⁻¹)
  rw [ha, capProfile, Real.smoothTransition, expNegInvGlue, expNegInvGlue, if_neg (not_le.2 ht),
    if_neg (not_le.2 ht')]
  field_simp
  ring

theorem capProfile_zero : capProfile 0 = 0 := by
  rw [capProfile_eq (by norm_num)]
  simp

/-! ### The slope of the profile -/

/-- The function `R` with `δ * R δ = Q δ`: it is `Q δ / δ` for `δ ≠ 0` and `4` at `0`. -/
def capSlope (δ : ℝ) : ℝ :=
  if δ = 0 then 4 else capProfile δ / δ

theorem mul_capSlope (δ : ℝ) : δ * capSlope δ = capProfile δ := by
  by_cases h : δ = 0
  · subst h
    simp [capProfile_zero]
  · rw [capSlope, if_neg h]
    field_simp

theorem capSlope_of_le {δ : ℝ} (h : 1 / 2 ≤ δ) : capSlope δ = δ⁻¹ := by
  rw [capSlope, if_neg (by linarith), capProfile_of_le h, one_div]

/-- For `|δ| < 1/2` the slope of the profile is given by the slope of the exponential. -/
theorem capSlope_eq {δ : ℝ} (h : |δ| < 1 / 2) :
    capSlope δ = 2 / (1 / 4 - δ ^ 2) * expSlope (2 * δ / (1 / 4 - δ ^ 2)) /
      (Real.exp (2 * δ / (1 / 4 - δ ^ 2)) + 1) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hd : (1 : ℝ) / 4 - δ ^ 2 ≠ 0 := by nlinarith
  by_cases h0 : δ = 0
  · subst h0
    simp [capSlope, expSlope_zero]
    norm_num
  · have hpos : 0 < Real.exp (2 * δ / (1 / 4 - δ ^ 2)) + 1 := by positivity
    rw [capSlope, if_neg h0, capProfile_eq h, ← mul_expSlope]
    field_simp

theorem contDiff_capSlope : ContDiff ℝ ∞ capSlope := by
  rw [contDiff_iff_contDiffAt]
  intro b
  by_cases hb : |b| < 1 / 2
  · have h1 : capSlope =ᶠ[𝓝 b] fun δ => 2 / (1 / 4 - δ ^ 2) *
        expSlope (2 * δ / (1 / 4 - δ ^ 2)) / (Real.exp (2 * δ / (1 / 4 - δ ^ 2)) + 1) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hb] with δ hδ
      exact capSlope_eq hδ
    refine ContDiffAt.congr_of_eventuallyEq ?_ h1
    obtain ⟨h2, h3⟩ := abs_lt.1 hb
    have hd : (1 : ℝ) / 4 - b ^ 2 ≠ 0 := by nlinarith
    have hden : ContDiffAt ℝ ∞ (fun δ : ℝ => (1 : ℝ) / 4 - δ ^ 2) b := by fun_prop
    have ha : ContDiffAt ℝ ∞ (fun δ : ℝ => 2 * δ / (1 / 4 - δ ^ 2)) b :=
      ContDiffAt.div (by fun_prop) hden hd
    have hE : ContDiffAt ℝ ∞ (fun δ : ℝ => expSlope (2 * δ / (1 / 4 - δ ^ 2))) b :=
      contDiff_expSlope.contDiffAt.comp b ha
    have hexp : ContDiffAt ℝ ∞ (fun δ : ℝ => Real.exp (2 * δ / (1 / 4 - δ ^ 2))) b :=
      Real.contDiff_exp.contDiffAt.comp b ha
    exact ((ContDiffAt.div contDiffAt_const hden hd).mul hE).div (hexp.add contDiffAt_const)
      (by positivity)
  · have hb0 : b ≠ 0 := by
      rintro rfl
      exact hb (by norm_num)
    have h1 : capSlope =ᶠ[𝓝 b] fun δ => capProfile δ / δ := by
      filter_upwards [isOpen_ne.mem_nhds hb0] with δ hδ
      simp [capSlope, hδ]
    refine ContDiffAt.congr_of_eventuallyEq ?_ h1
    exact contDiff_capProfile.contDiffAt.div contDiffAt_id hb0

theorem capSlope_pos (δ : ℝ) : 0 < capSlope δ := by
  by_cases h : |δ| < 1 / 2
  · obtain ⟨h1, h2⟩ := abs_lt.1 h
    have hd : 0 < (1 : ℝ) / 4 - δ ^ 2 := by nlinarith
    have hE := expSlope_pos (2 * δ / (1 / 4 - δ ^ 2))
    rw [capSlope_eq h]
    positivity
  · rcases le_abs.1 (not_lt.1 h) with h1 | h1
    · rw [capSlope_of_le h1]
      exact inv_pos.2 (by linarith)
    · have h0 : δ < 0 := by linarith
      rw [capSlope, if_neg h0.ne, capProfile_of_le_neg (by linarith)]
      exact div_pos_of_neg_of_neg (by norm_num) h0

theorem capProfile_pos {δ : ℝ} (h : 0 < δ) : 0 < capProfile δ := by
  rw [← mul_capSlope]
  exact mul_pos h (capSlope_pos δ)

theorem capProfile_neg {δ : ℝ} (h : δ < 0) : capProfile δ < 0 := by
  rw [← mul_capSlope]
  exact mul_neg_of_neg_of_pos h (capSlope_pos δ)

/-! ### The parametrisation of the cap -/

/-- The function `p ↦ p * √(R (p²))`: the point `(c + p², capCoord p)` runs through the curve
`x₁² = Q (x₀ - c)`. -/
def capCoord (p : ℝ) : ℝ :=
  p * Real.sqrt (capSlope (p ^ 2))

theorem contDiff_capCoord : ContDiff ℝ ∞ capCoord :=
  contDiff_id.mul ((contDiff_capSlope.comp (contDiff_id.pow 2)).sqrt fun _ => (capSlope_pos _).ne')

theorem capCoord_sq (p : ℝ) : capCoord p ^ 2 = capProfile (p ^ 2) := by
  rw [capCoord, mul_pow, Real.sq_sqrt (capSlope_pos _).le, mul_capSlope]

theorem capCoord_zero : capCoord 0 = 0 := by
  simp [capCoord]

theorem capCoord_neg (p : ℝ) : capCoord (-p) = -capCoord p := by
  simp [capCoord]

theorem capCoord_pos {p : ℝ} (hp : 0 < p) : 0 < capCoord p :=
  mul_pos hp (Real.sqrt_pos.2 (capSlope_pos _))

theorem capCoord_neg_of_neg {p : ℝ} (hp : p < 0) : capCoord p < 0 :=
  mul_neg_of_neg_of_pos hp (Real.sqrt_pos.2 (capSlope_pos _))

theorem capCoord_eq_zero_iff {p : ℝ} : capCoord p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    rcases lt_or_gt_of_ne hp with h1 | h1
    · exact (capCoord_neg_of_neg h1).ne h
    · exact (capCoord_pos h1).ne' h
  · rintro rfl
    exact capCoord_zero

theorem capCoord_eq_one {p : ℝ} (hp : 0 < p) (h : 1 / 2 ≤ p ^ 2) : capCoord p = 1 := by
  rw [capCoord, capSlope_of_le h, Real.sqrt_inv, Real.sqrt_sq hp.le, mul_inv_cancel₀ hp.ne']

theorem capCoord_eq_neg_one {p : ℝ} (hp : p < 0) (h : 1 / 2 ≤ p ^ 2) : capCoord p = -1 := by
  have h1 := capCoord_eq_one (neg_pos.2 hp) (by simpa using h)
  rw [capCoord_neg] at h1
  linarith

theorem deriv_capCoord_zero : deriv capCoord 0 = 2 := by
  have hs : DifferentiableAt ℝ (fun p : ℝ => Real.sqrt (capSlope (p ^ 2))) 0 :=
    (((contDiff_capSlope.comp (contDiff_id.pow 2)).sqrt
      fun p => (capSlope_pos _).ne').differentiable (by simp)) 0
  have h1 : HasDerivAt capCoord
      (1 * Real.sqrt (capSlope ((0 : ℝ) ^ 2)) +
        0 * deriv (fun p : ℝ => Real.sqrt (capSlope (p ^ 2))) 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul hs.hasDerivAt
  rw [h1.deriv]
  have h4 : capSlope ((0 : ℝ) ^ 2) = 4 := by simp [capSlope]
  have h2 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, h2]
  ring

end Skein
