/-
A family of functions on the sphere and the points at which they keep their values.
-/
import Canon.Lemmas.FurtherTheory.ArctanCurve.Forms
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.Deformation
import Canon.Lemmas.FurtherNotions.ArctanSegment

/-!
# An example of special geometry

On the curve with `u = i arctan s²` and `v = -2i arctan s` the function `m²` is multiplied by
`e^(kt)`.

## Main definitions

* `RefinedNotions.ArctanFamily.turn`: the functions `e^(kt) m²`.
* `RefinedNotions.ArctanFamily.flow`: the points at which they have the same value.

## Main results

* `RefinedNotions.ArctanFamily.isDeformation_turn`: this is a family of spectral curves.
* `RefinedNotions.ArctanFamily.hasDerivAt_bergman_flow`: the derivative of the Bergman kernel.
* `RefinedNotions.ArctanFamily.integralAlong_form_zero_three`: its value.
-/

noncomputable section

open Filter Set TopologicalRecursion RefinedNotions.TopologicalRecursion FurtherTheory
open scoped Topology Manifold OnePoint

namespace RefinedNotions.ArctanFamily

open Canon.Models.RiemannSphereOnePoint FurtherNotions.ArctanSegment

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The functions `e^(kt) m²`. -/
def turn (k t : ℂ) (p : OnePoint ℂ) : ℂ := Complex.exp (k * t) * ArctanCurve.x p

/-- The family starts with `m²`. -/
theorem turn_zero (k : ℂ) : turn k 0 = ArctanCurve.x := funext fun p => by simp [turn]

/-- It is holomorphic. -/
theorem isFamily_turn (k : ℂ) : IsFamily (turn k) := fun q hq => by
  have h1 : AnalyticAt ℂ (fun y : ℂ × ℂ => Complex.exp (k * y.1)) (0, extChartAt 𝓘(ℂ) q q) :=
    (analyticAt_const.mul analyticAt_fst).cexp
  rw [turn_zero] at hq
  exact h1.mul (AnalyticAt.comp (f := Prod.snd) (x := ((0 : ℂ), extChartAt 𝓘(ℂ) q q)) hq
    analyticAt_snd)

/-- The quotient of the squares of the points at which `e^(kt) m²` has the value that `m²` has at
`s`, and of `s`. -/
def ratio (k : ℂ) (y : ℂ × ℂ) : ℂ :=
  (1 + Complex.exp (-(k * y.1)) + Complex.I * (1 - Complex.exp (-(k * y.1))) / y.2 ^ 2) /
    (1 + Complex.exp (-(k * y.1)) - Complex.I * (1 - Complex.exp (-(k * y.1))) * y.2 ^ 2)

/-- The point near `s` at which `e^(kt) m²` has the value that `m²` has at `s`. -/
def flow (k : ℂ) (y : ℂ × ℂ) : ℂ := y.2 * Complex.exp (Complex.log (ratio k y) / 2)

/-- At the time `0` the quotient is `1`. -/
theorem ratio_zero (k z : ℂ) : ratio k (0, z) = 1 := by
  simp [ratio]

/-- It is holomorphic. -/
theorem analyticAt_ratio (k : ℂ) {s : ℂ} (hs : s ≠ 0) : AnalyticAt ℂ (ratio k) (0, s) := by
  have h1 : AnalyticAt ℂ (fun y : ℂ × ℂ => Complex.exp (-(k * y.1))) (0, s) :=
    (analyticAt_const.mul analyticAt_fst).neg.cexp
  have h2 : AnalyticAt ℂ (fun y : ℂ × ℂ => y.2 ^ 2) (0, s) := analyticAt_snd.pow 2
  have h3 := analyticAt_const (v := Complex.I).mul ((analyticAt_const (v := (1 : ℂ))).sub h1)
  have h4 := (analyticAt_const (v := (1 : ℂ))).add h1
  exact (h4.add (h3.div h2 (pow_ne_zero 2 hs))).div (h4.sub (h3.mul h2)) (by simp)

/-- At these points `e^(kt) m²` has the same value. -/
theorem turn_flow (k : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∀ᶠ t in 𝓝 0, turn k t (flow k (t, z) : ℂ) = turn k 0 (z : ℂ) := by
  have hc := (analyticAt_ratio k hz).continuousAt
  have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ratio k (t, z) ≠ 0 :=
    ((show ContinuousAt (fun t : ℂ => (t, z)) 0 by fun_prop).tendsto.eventually
      (hc.eventually_ne (by simp [ratio_zero])))
  filter_upwards [h1] with t ht
  set q := Complex.exp (-(k * t)) with hq
  have h2 : 1 + q - Complex.I * (1 - q) * z ^ 2 ≠ 0 := fun h => ht (by
    show _ / (1 + q - Complex.I * (1 - q) * z ^ 2) = 0
    rw [h, div_zero])
  have h3 : flow k (t, z) ^ 2 = (z ^ 2 * (1 + q) + Complex.I * (1 - q)) /
      (1 + q - Complex.I * (1 - q) * z ^ 2) := by
    show (z * Complex.exp (Complex.log (ratio k (t, z)) / 2)) ^ 2 = _
    rw [mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Complex.exp_log ht]
    show z ^ 2 * ((1 + q + Complex.I * (1 - q) / z ^ 2) / (1 + q - Complex.I * (1 - q) * z ^ 2)) = _
    field_simp
  show Complex.exp (k * t) * ((flow k (t, z) ^ 2 - Complex.I) /
    (1 - Complex.I * flow k (t, z) ^ 2)) = Complex.exp (k * 0) * ((z ^ 2 - Complex.I) /
    (1 - Complex.I * z ^ 2))
  have h4 : flow k (t, z) ^ 2 - Complex.I =
      2 * q * (z ^ 2 - Complex.I) / (1 + q - Complex.I * (1 - q) * z ^ 2) := by
    rw [h3, eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
    linear_combination (z ^ 2 * (1 - q)) * Complex.I_sq
  have h5 : 1 - Complex.I * flow k (t, z) ^ 2 =
      2 * (1 - Complex.I * z ^ 2) / (1 + q - Complex.I * (1 - q) * z ^ 2) := by
    rw [h3, eq_div_iff h2, sub_mul, mul_assoc Complex.I (_ / _), div_mul_cancel₀ _ h2]
    linear_combination (-(1 - q)) * Complex.I_sq
  rw [h4, h5, div_div_div_cancel_right₀ h2, mul_assoc, mul_div_mul_left _ _ two_ne_zero,
    mul_div_assoc, ← mul_assoc, hq, ← Complex.exp_add]
  simp

/-- The points move along this flow. -/
theorem isFlow_flow (k : ℂ) {s : ℂ} (hs : s ≠ 0) : IsFlow (turn k) (s : OnePoint ℂ) (flow k) where
  analyticAt := by
    rw [SphereForms.extChartAt_coe]
    refine analyticAt_snd.mul (AnalyticAt.cexp (AnalyticAt.div ((analyticAt_ratio k hs).clog ?_)
      analyticAt_const two_ne_zero))
    rw [ratio_zero]
    exact Complex.one_mem_slitPlane
  map_zero := .of_forall fun z => by simp [flow, ratio_zero]
  map_eq := by
    rw [SphereForms.extChartAt_coe]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hs)] with z hz
    exact turn_flow k hz

/-- The path between two numbers is smooth. -/
theorem contMDiff_segment (a b : ℝ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (segment a b) := fun t =>
  contMDiffAt_iff.2 ⟨(OnePoint.continuous_coe.comp (by fun_prop :
    Continuous fun t : ℝ => ((a + t * (b - a) : ℝ) : ℂ))).continuousAt, by
    have h : extChartAt 𝓘(ℝ, ℂ) (segment a b t) ∘ segment a b ∘ (extChartAt 𝓘(ℝ) t).symm =
        fun t : ℝ => ((a + t * (b - a) : ℝ) : ℂ) := funext fun r => chartZero_coe _
    rw [h]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.add
      (contDiff_id.mul contDiff_const))).contDiffWithinAt⟩

/-- The Bergman kernel at the ramification points along the path. -/
theorem integralAlong_bergman {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    integralAlong (SphereForms.bergman (0 : ℂ)) (segment a b) = (a⁻¹ - b⁻¹ : ℝ) ∧
      integralAlong (SphereForms.bergman ∞) (segment a b) = (a - b : ℝ) := by
  have h0 (t : ℝ) : SphereForms.bergman (0 : ℂ) (segment a b t) = power (-2) (segment a b t) := by
    show 1 / (0 - ((a + t * (b - a) : ℝ) : ℂ)) ^ 2 = ((a + t * (b - a) : ℝ) : ℂ) ^ (-2 : ℤ)
    rw [zero_sub, neg_sq, one_div]
    rfl
  have h1 (t : ℝ) : SphereForms.bergman ∞ (segment a b t) = -power 0 (segment a b t) := by
    show (-1 : ℂ) = -((a + t * (b - a) : ℝ) : ℂ) ^ (0 : ℤ)
    rw [zpow_zero]
  have h2 := integral_power (k := -2) (by norm_num) ha hb
  have h3 := integral_power (k := 0) (by norm_num) ha hb
  constructor
  · refine (intervalIntegral.integral_congr fun t _ => ?_).trans (h2.trans ?_)
    · simp only [h0]
      rfl
    · norm_num
      ring
  · refine (intervalIntegral.integral_congr (g := fun t => -(power 0 (segment a b t) *
      velocity (segment a b) t)) fun t _ => ?_).trans ?_
    · simp only [h1, neg_mul]
      rfl
    · rw [intervalIntegral.integral_neg, h3]
      norm_num

/-- The integral of `ω^0_3` in one of its points over the path from `a` to `1/a`. -/
theorem integralAlong_form_zero_three {a : ℝ} (ha : 0 < a) {s s' : ℂ} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    integralAlong (fun r => ArctanCurve.curve.form 0 3 ![r, (s : OnePoint ℂ), (s' : OnePoint ℂ)])
      (segment a a⁻¹) = (a⁻¹ - a) * (((s * s') ^ 2)⁻¹ - 1) / 4 := by
  have h2 := integral_power (k := -2) (by norm_num) ha (inv_pos.2 ha)
  have h3 := integral_power (k := 0) (by norm_num) ha (inv_pos.2 ha)
  have h4 := intervalIntegrable_power (-2) ha (inv_pos.2 ha)
  have h5 := intervalIntegrable_power 0 ha (inv_pos.2 ha)
  refine (intervalIntegral.integral_congr (g := fun t => ((s * s') ^ 2)⁻¹ / 4 *
    (power (-2) (segment a a⁻¹ t) * velocity (segment a a⁻¹) t) - 1 / 4 *
    (power 0 (segment a a⁻¹ t) * velocity (segment a a⁻¹) t)) fun t ht => ?_).trans ?_
  · rw [uIcc_of_le zero_le_one] at ht
    have h6 : ((a + t * (a⁻¹ - a) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (segment_pos ha (inv_pos.2 ha) ht).ne'
    have h7 := form_zero_three (q := ![segment a a⁻¹ t, (s : OnePoint ℂ), (s' : OnePoint ℂ)])
      (Fin.forall_fin_succ.2 ⟨⟨_, h6, rfl⟩, Fin.forall_fin_two.2 ⟨⟨s, hs, rfl⟩, ⟨s', hs', rfl⟩⟩⟩)
    refine (congrArg (· * velocity (segment a a⁻¹) t) h7).trans ?_
    have h8 (k : ℤ) (r : ℂ) : power k (r : OnePoint ℂ) = r ^ k := rfl
    simp only [Fin.prod_univ_three, Matrix.cons_val, h8, zpow_zero, zpow_neg]
    norm_cast
    field_simp
  · rw [intervalIntegral.integral_sub (h4.const_mul _) (h5.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h2, h3]
    norm_num
    ring

/-- The ramification points are `0` and `∞`. -/
theorem coe_notMem_ramification {r : ℂ} (h : r ≠ 0) :
    (r : OnePoint ℂ) ∉ ArctanCurve.curve.ramification := by
  simp [ArctanCurve.mem_ramification, h]

/-- Turning `m²` changes `v du` by a form that has at the ramification points the same values as the
integral of the Bergman kernel from `a` to `1/a`. -/
theorem isDeformation_turn {a : ℝ} (ha : 0 < a) : IsDeformation ArctanCurve.curve
    (turn ((a - a⁻¹ : ℝ) * Complex.I)) (fun _ => ArctanCurve.ℓ) ![segment a a⁻¹] where
  x_zero := turn_zero _
  ℓ_zero := rfl
  isFamily := isFamily_turn _
  exists_isFlow r h := by
    rw [ArctanCurve.mem_ramification, not_or] at h
    induction r using OnePoint.rec with
    | infty => exact absurd rfl h.2
    | coe r => exact ⟨_, isFlow_flow _ fun e => h.1 (congrArg _ e)⟩
  regular b hb := by
    have h2 : AnalyticAt ℂ (fun s : ℂ => ArctanCurve.x s) 0 :=
      AnalyticAt.div (f := fun s : ℂ => s ^ 2 - Complex.I) (g := fun s : ℂ => 1 - Complex.I * s ^ 2)
        (by fun_prop) (by fun_prop) (by simp)
    rw [ArctanCurve.curve_dv]
    rcases ArctanCurve.mem_ramification.1 hb with rfl | rfl
    · rw [SphereForms.extChartAt_coe]
      exact ⟨h2, by simp [ArctanCurve.x], by simp [ArctanCurve.dy]⟩
    · rw [ArctanCurve.comp_extChartAt_infty ArctanCurve.x_sphereInv, SphereForms.extChartAt_infty]
      exact ⟨h2.inv (by simp [ArctanCurve.x]), by simp [ArctanCurve.x], by simp [ArctanCurve.dy]⟩
  contMDiff := Fin.forall_fin_one.2 (contMDiff_segment a a⁻¹)
  notMem := Fin.forall_fin_one.2 fun t ht => coe_notMem_ramification <| by
    exact_mod_cast (segment_pos ha (inv_pos.2 ha) ht).ne'
  form_eq b hb := by
    have hB := integralAlong_bergman ha (inv_pos.2 ha)
    have h2 (k c : ℂ) (hc : c ≠ 0) : logDeriv (fun t => Complex.exp (k * t) * c) 0 = k := by
      have h3 : HasDerivAt (fun t => Complex.exp (k * t) * c) (k * c) 0 :=
        ((((hasDerivAt_id (0 : ℂ)).const_mul k).cexp).mul_const c).congr_deriv (by simp)
      rw [logDeriv_apply, h3.deriv]
      simp [hc]
    rw [ArctanCurve.curve_dv, Fin.sum_univ_one]
    rcases ArctanCurve.mem_ramification.1 hb with rfl | rfl
    · refine Eq.trans ?_ hB.1.symm
      simp only [turn]
      rw [h2 _ _ (by simp [ArctanCurve.x])]
      simp [ArctanCurve.dy]
      linear_combination ((a : ℂ) - (a : ℂ)⁻¹) * Complex.I_sq
    · refine Eq.trans ?_ hB.2.symm
      simp only [turn]
      rw [h2 _ _ (by simp [ArctanCurve.x])]
      simp [ArctanCurve.dy]
      linear_combination ((a : ℂ)⁻¹ - (a : ℂ)) * Complex.I_sq

/-- **An example of special geometry.**  In this family the Bergman kernel changes at fixed values
of `m²` by minus the integral of `ω^0_3` over the path from `a` to `1/a`. -/
theorem hasDerivAt_bergman_flow {a : ℝ} (ha : 0 < a) {s s' : ℂ} (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : s ≠ s') :
    let k : ℂ := (a - a⁻¹ : ℝ) * Complex.I
    HasDerivAt (fun t => 1 / (flow k (t, s) - flow k (t, s')) ^ 2 *
        deriv (fun z => flow k (t, z)) s * deriv (fun z => flow k (t, z)) s')
      (-integralAlong (fun r => ArctanCurve.curve.form 0 3
        ![r, (s : OnePoint ℂ), (s' : OnePoint ℂ)]) (segment a a⁻¹)) 0 := by
  intro k
  have h1 := (isDeformation_turn ha).hasDerivAt (by simpa using h) (coe_notMem_ramification hs)
    (coe_notMem_ramification hs') (isFlow_flow k hs) (isFlow_flow k hs')
  rw [Fin.sum_univ_one] at h1
  unfold movedBergman at h1
  simp only [SphereForms.chartCoeff_coe, SphereForms.extChartAt_coe] at h1
  exact h1

end RefinedNotions.ArctanFamily

end
