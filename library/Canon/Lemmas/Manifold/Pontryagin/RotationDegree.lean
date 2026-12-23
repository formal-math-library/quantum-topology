/-
The three-form of a degree-one map of three-space into rotations.
-/
import Canon.Lemmas.Manifold.TranslationFilling
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.MaurerCartan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The three-form of a degree-one map into rotations

The unit quaternion `cos θ + sin θ x / |x|`, for a step `θ` from `0` to `π` in the distance, acts
by conjugation as a rotation of three-space which is the identity off the unit ball.  The
three-form `tr (a ∧ a ∧ a)` of `a = g⁻¹ dg` has integral `-96π²`.

* `Manifold.twistRotation`: the map.
* `Manifold.integral_cubeTraceForm_twistRotation`: the integral.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold

open TranslationFilling Manifold3.KKT

/-- The angle, a step from `0` to `π` between the radii `1 / 2` and `1`. -/
def twistAngle (r : ℝ) : ℝ := Real.pi * Real.smoothTransition (2 * r - 1)

/-- The derivative of the angle. -/
def twistSpeed (r : ℝ) : ℝ := Real.pi * (deriv Real.smoothTransition (2 * r - 1) * 2)

/-- The real part of the quaternion. -/
def twistScalar (x : E3) : ℝ := Real.cos (twistAngle ‖x‖)

/-- The factor of the vector part of the quaternion. -/
def twistFactor (x : E3) : ℝ := Real.sin (twistAngle ‖x‖) / ‖x‖

/-- The rotation. -/
def twistRotation (x : E3) : EndThree :=
  LinearMap.toContinuousLinearMap (-turn (twistScalar x) (twistFactor x • x))

/-- The cross product with a vector, as an endomorphism. -/
def crossMap (w : E3) : EndThree :=
  LinearMap.toContinuousLinearMap
    { toFun := cross w
      map_add' := fun u v => by ext i; fin_cases i <;> simp [cross] <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [cross] <;> ring }

/-- The value of the cross product endomorphism. -/
theorem crossMap_apply (w v : E3) : crossMap w v = cross w v := rfl

/-- The quaternion identity behind `g⁻¹ dg`: for `R v = -turn a u v`, `N = a² + |u|²`,
`S = a b + ⟨u, w⟩` and `ξ = a w - b u - u × w`, the derivative `dR` along `(b, w)` has
`N dR = R (2 S + 2 ξ ×)`. -/
theorem turn_derivative (a b : ℝ) (u w v : E3) :
    (a ^ 2 + ‖u‖ ^ 2) • ((2 * a * b - 2 * ⟪u, w⟫) • v + (2 * ⟪w, v⟫) • u + (2 * ⟪u, v⟫) • w +
        (2 * b) • cross u v + (2 * a) • cross w v) =
      -turn a u ((2 * (a * b + ⟪u, w⟫)) • v +
        (2 : ℝ) • cross (a • w - b • u - cross u w) v) := by
  ext i
  fin_cases i <;> simp [turn_apply, cross, inner_three, norm_sq_three] <;> ring

/-- The derivative of `t ↦ -turn (a t) (u t) z`. -/
theorem hasDerivAt_neg_turn {a : ℝ → ℝ} {u : ℝ → E3} {a' : ℝ} {u' : E3} {t : ℝ}
    (ha : HasDerivAt a a' t) (hu : HasDerivAt u u' t) (z : E3) :
    HasDerivAt (fun s => -turn (a s) (u s) z)
      ((2 * a t * a' - 2 * ⟪u t, u'⟫) • z + (2 * ⟪u', z⟫) • u t + (2 * ⟪u t, z⟫) • u' +
        (2 * a') • cross (u t) z + (2 * a t) • cross u' z) t := by
  have hc : HasDerivAt (fun s => cross (u s) z) (cross u' z) t := by
    have h := (-crossMap z).hasFDerivAt.comp_hasDerivAt t hu
    have he : ∀ y, cross y z = (-crossMap z) y := fun y => by
      show cross y z = -cross z y
      ext i
      fin_cases i <;> simp [cross] <;> ring
    simp only [Function.comp_def, ← he] at h
    exact h
  refine ((((hu.norm_sq.sub (ha.pow 2)).smul_const z).sub
    (((hu.inner ℝ (hasDerivAt_const t z)).const_mul 2).smul hu)).sub
      ((ha.const_mul 2).smul hc)).neg.congr_deriv ?_
  simp only [inner_zero_right, zero_add]
  module

/-- The value of `tr ([w₀][w₁][w₂])`. -/
theorem traceThree_crossMap (p q s : E3) :
    traceThree (crossMap p * crossMap q * crossMap s) = -⟪p, cross q s⟫ := by
  rw [clmTrace_apply, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, LinearMap.toMatrix_apply, crossMap_apply,
    cross, inner_three]
  ring

/-- The alternating sum of `tr ([w][w][w])`. -/
theorem sum_traceThree_crossMap (w : Fin 3 → E3) :
    ∑ e : Equiv.Perm (Fin 3), ((Equiv.Perm.sign e : ℤ) : ℝ) *
      traceThree (crossMap (w (e 0)) * crossMap (w (e 1)) * crossMap (w (e 2))) =
      -6 * ⟪w 0, cross (w 1) (w 2)⟫ := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2,
      Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    decide
  simp only [traceThree_crossMap]
  rw [h]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Equiv.swap_apply_def, cross, inner_three]
  ring

/-- The determinant of `v ↦ α ⟨x, v⟩ x + s v - m x × v`. -/
theorem inner_cross_radial (x : E3) (α s m : ℝ) :
    let ξ := fun v : E3 => (α * ⟪x, v⟫) • x + s • v - m • cross x v
    ⟪ξ (EuclideanSpace.single 0 1), cross (ξ (EuclideanSpace.single 1 1))
        (ξ (EuclideanSpace.single 2 1))⟫ =
      (s + α * ‖x‖ ^ 2) * (s ^ 2 + m ^ 2 * ‖x‖ ^ 2) := by
  simp [cross, inner_three, norm_sq_three]
  ring

/-- The step is smooth and constant near zero, so the quaternion is smooth. -/
theorem contDiff_twistScalar_twistFactor :
    ContDiff ℝ ∞ twistScalar ∧ ContDiff ℝ ∞ twistFactor := by
  have hθ : ContDiff ℝ ∞ twistAngle :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hzero : ∀ᶠ z in 𝓝 (0 : E3), twistAngle ‖z‖ = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : E3) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
    rw [mem_ball_zero_iff] at hz
    rw [twistAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, contDiff_iff_contDiffAt.2 fun x => ?_⟩ <;>
    by_cases hx : x = 0
  · subst hx
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hzero] with z hz
    rw [twistScalar, hz, Real.cos_zero]
  · exact Real.contDiff_cos.contDiffAt.comp x (hθ.contDiffAt.comp x (contDiffAt_norm ℝ hx))
  · subst hx
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hzero] with z hz
    rw [twistFactor, hz, Real.sin_zero, zero_div]
  · exact (Real.contDiff_sin.contDiffAt.comp x
      (hθ.contDiffAt.comp x (contDiffAt_norm ℝ hx))).div (contDiffAt_norm ℝ hx)
        (norm_ne_zero_iff.2 hx)

/-- The value of the rotation. -/
theorem twistRotation_apply (x v : E3) :
    twistRotation x v = -turn (twistScalar x) (twistFactor x • x) v := rfl

/-- The rotation is smooth. -/
theorem contDiff_twistRotation : ContDiff ℝ ∞ twistRotation := by
  obtain ⟨ha, hk⟩ := contDiff_twistScalar_twistFactor
  have hu : ContDiff ℝ ∞ fun x => twistFactor x • x := hk.smul contDiff_id
  refine contDiff_clm_apply_iff.2 fun v => ?_
  simp only [twistRotation_apply, turn_apply]
  have hcross : ContDiff ℝ ∞ fun u : E3 => cross u v :=
    contDiff_piLp' 2 fun i => by fin_cases i <;> simp [cross] <;> fun_prop
  exact ((((((hu.norm_sq ℝ).sub (ha.pow 2)).smul contDiff_const).sub
    ((contDiff_const.mul (hu.inner ℝ contDiff_const)).smul hu)).sub
      ((contDiff_const.mul ha).smul (hcross.comp hu)))).neg

/-- The quaternion is a unit. -/
theorem twistScalar_sq_add (x : E3) : twistScalar x ^ 2 + ‖twistFactor x • x‖ ^ 2 = 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [twistScalar, twistAngle, Real.smoothTransition.zero_of_nonpos]
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, twistFactor, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)), twistScalar,
      Real.cos_sq_add_sin_sq]

/-- The rotation has determinant one. -/
theorem det_twistRotation (x : E3) : LinearMap.det (twistRotation x : E3 →ₗ[ℝ] E3) = 1 := by
  show LinearMap.det (-turn (twistScalar x) (twistFactor x • x)) = 1
  rw [← neg_one_smul ℝ (turn _ _), LinearMap.det_smul, det_turn, twistScalar_sq_add,
    finrank_euclideanSpace_fin]
  norm_num

/-- The rotation is invertible. -/
theorem bijective_twistRotation (x : E3) : Function.Bijective (twistRotation x) := by
  exact (LinearMap.equivOfDetNeZero (twistRotation x : E3 →ₗ[ℝ] E3)
    (by rw [det_twistRotation]; exact one_ne_zero)).bijective

/-- Off the unit ball the rotation is the identity. -/
theorem twistRotation_eq_one {x : E3} (hx : 1 ≤ ‖x‖) : twistRotation x = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h : twistAngle ‖x‖ = Real.pi := by
    rw [twistAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  show twistRotation x v = v
  rw [twistRotation_apply, twistScalar, twistFactor, h]
  ext i
  simp [turn_apply, cross]
  fin_cases i <;> simp

/-- **`g⁻¹ dg` of the rotation.** -/
theorem maurerCartan_twistRotation {x : E3} (hx : x ≠ 0) (v : E3) :
    maurerCartan twistRotation x v = crossMap ((2 : ℝ) •
      (((twistSpeed ‖x‖ - twistScalar x * twistFactor x) / ‖x‖ ^ 2 * ⟪x, v⟫) • x +
        (twistScalar x * twistFactor x) • v - twistFactor x ^ 2 • cross x v)) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  set a := twistScalar x with ha_def
  set k := twistFactor x with hk_def
  have hn : HasFDerivAt (fun z : E3 => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hr)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    rw [two_smul, ← two_smul ℝ, smul_smul]
    congr 1
    field_simp
  have hθ : HasDerivAt twistAngle (twistSpeed ‖x‖) ‖x‖ := by
    refine ((((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      _).hasDerivAt.comp ‖x‖ (((hasDerivAt_id ‖x‖).const_mul 2).sub_const 1)).const_mul
        Real.pi).congr_deriv ?_
    simp [twistSpeed]
  have ha : HasFDerivAt twistScalar
      ((-Real.sin (twistAngle ‖x‖) * twistSpeed ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hθ.cos.comp_hasFDerivAt x hn
  have hk : HasFDerivAt twistFactor
      (((Real.cos (twistAngle ‖x‖) * twistSpeed ‖x‖ * ‖x‖ - Real.sin (twistAngle ‖x‖)) /
        ‖x‖ ^ 2) • (‖x‖⁻¹ • innerSL ℝ x)) x := by
    refine ((hθ.sin.div (hasDerivAt_id ‖x‖) hr).comp_hasFDerivAt x hn).congr_fderiv ?_
    simp
  have hu := hk.smul (hasFDerivAt_id x)
  set b := -Real.sin (twistAngle ‖x‖) * twistSpeed ‖x‖ * (‖x‖⁻¹ * ⟪x, v⟫) with hb
  set d := (Real.cos (twistAngle ‖x‖) * twistSpeed ‖x‖ * ‖x‖ - Real.sin (twistAngle ‖x‖)) /
        ‖x‖ ^ 2 * (‖x‖⁻¹ * ⟪x, v⟫) with hd
  set u := k • x with hu_def
  set w := k • v + d • x with hw
  have hval : mvfderiv (𝓡 3) twistRotation x v = twistRotation x * crossMap ((2 : ℝ) •
      (a • w - b • u - cross u w)) := by
    have hS : a * b + ⟪u, w⟫ = 0 := by
      rw [hu_def, hw, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_smul_right, real_inner_self_eq_norm_sq, hb, hd, ha_def, hk_def, twistScalar,
        twistFactor]
      simp only [RCLike.conj_to_real]
      field_simp
      ring
    refine ContinuousLinearMap.ext fun z => ?_
    have h0 : mvfderiv (𝓡 3) twistRotation x v = fderiv ℝ twistRotation x v := by
      show (mfderiv (𝓡 3) 𝓘(ℝ, EndThree) twistRotation x) v = _
      rw [mfderiv_eq_fderiv]
      rfl
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hx0 : x = x + (0 : ℝ) • v := by simp
    rw [hx0] at ha hk hu
    have hat : HasDerivAt (fun t : ℝ => twistScalar (x + t • v)) b 0 := by
      refine (ha.comp_hasDerivAt 0 hl).congr_deriv ?_
      simp [hb, innerSL_apply_apply]
    have hut : HasDerivAt (fun t : ℝ => twistFactor (x + t • v) • (x + t • v)) w 0 := by
      refine (hu.comp_hasDerivAt 0 hl).congr_deriv ?_
      simp [hw, hd, hk_def, innerSL_apply_apply]
    have hG : HasFDerivAt (fun y => twistRotation y z)
        ((fderiv ℝ twistRotation x).flip z) (x + (0 : ℝ) • v) := by
      rw [← hx0]
      simpa using (contDiff_twistRotation.differentiable (by simp) x).hasFDerivAt.clm_apply
        (hasFDerivAt_const z x)
    have hc := hG.comp_hasDerivAt 0 hl
    simp only [Function.comp_def, twistRotation_apply] at hc
    have hh := hc.unique (hasDerivAt_neg_turn hat hut z)
    simp only [zero_smul, add_zero, ContinuousLinearMap.flip_apply, ← ha_def, ← hk_def,
      ← hu_def] at hh
    rw [h0, hh]
    have key := turn_derivative a b u w z
    rw [twistScalar_sq_add, one_smul, hS, mul_zero, zero_smul, zero_add] at key
    rw [mul_apply_eq_comp, twistRotation_apply, crossMap_apply]
    have hc2 : cross ((2 : ℝ) • (a • w - b • u - cross u w)) z =
        (2 : ℝ) • cross (a • w - b • u - cross u w) z := by
      ext i
      fin_cases i <;> simp [cross] <;> ring
    rw [hc2, ← key]
  refine (maurerCartan_apply twistRotation x v).trans ?_
  rw [hval, ← mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_of_bijective (bijective_twistRotation x)), one_mul]
  congr 2
  rw [hu_def, hw, hb, hd, ha_def, hk_def, twistScalar, twistFactor]
  ext i
  fin_cases i <;> simp [cross] <;> field_simp <;> ring_nf
  · linear_combination (‖x‖ ^ 2 * x 0 * ⟪x, v⟫ * twistSpeed ‖x‖) *
      Real.cos_sq_add_sin_sq (twistAngle ‖x‖)
  · linear_combination (‖x‖ ^ 2 * x 1 * ⟪x, v⟫ * twistSpeed ‖x‖) *
      Real.cos_sq_add_sin_sq (twistAngle ‖x‖)
  · linear_combination (‖x‖ ^ 2 * x 2 * ⟪x, v⟫ * twistSpeed ‖x‖) *
      Real.cos_sq_add_sin_sq (twistAngle ‖x‖)

/-- The three-form of the rotation on the standard basis. -/
theorem cubeTraceForm_twistRotation (x : E3) :
    cubeTraceForm twistRotation x (fun i => EuclideanSpace.single i 1) =
      -48 * (twistSpeed ‖x‖ * Real.sin (twistAngle ‖x‖) ^ 2 / ‖x‖ ^ 2) := by
  by_cases hx : x = 0
  · subst hx
    have h : twistRotation =ᶠ[𝓝 0] fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
      rw [mem_ball_zero_iff] at hz
      refine ContinuousLinearMap.ext fun v => ?_
      show twistRotation z v = v
      rw [twistRotation_apply, twistScalar, twistFactor, twistAngle,
        Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
      ext i
      simp [turn_apply, cross]
      fin_cases i <;> simp
    rw [cubeTraceForm_eventually_one h]
    simp [twistAngle, Real.smoothTransition.zero_of_nonpos]
    rfl
  · refine (cubeTraceForm_apply twistRotation x _).trans ?_
    simp only [maurerCartan_twistRotation hx]
    rw [sum_traceThree_crossMap fun i : Fin 3 => (2 : ℝ) •
      (((twistSpeed ‖x‖ - twistScalar x * twistFactor x) / ‖x‖ ^ 2 *
        ⟪x, EuclideanSpace.single i 1⟫) • x +
        (twistScalar x * twistFactor x) • EuclideanSpace.single i 1 -
          twistFactor x ^ 2 • cross x (EuclideanSpace.single i 1))]
    have h2 : ∀ p q s : E3, ⟪(2 : ℝ) • p, cross ((2 : ℝ) • q) ((2 : ℝ) • s)⟫ =
        8 * ⟪p, cross q s⟫ := fun p q s => by
      simp [inner_three, cross]
      ring
    rw [h2, inner_cross_radial x]
    have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [twistScalar, twistFactor]
    field_simp
    linear_combination (-48 * ‖x‖ * twistSpeed ‖x‖ * Real.sin (twistAngle ‖x‖) ^ 2) *
      Real.cos_sq_add_sin_sq (twistAngle ‖x‖)

/-- **The integral of the three-form of the rotation.** -/
theorem integral_cubeTraceForm_twistRotation :
    ∫ x : E3, cubeTraceForm twistRotation x (fun i => EuclideanSpace.single i 1) =
      -96 * Real.pi ^ 2 := by
  simp only [cubeTraceForm_twistRotation]
  let P : ℝ → ℝ := fun r =>
    (twistAngle r - Real.sin (twistAngle r) * Real.cos (twistAngle r)) / 2
  have hθ : ∀ r, HasDerivAt twistAngle (twistSpeed r) r := fun r => by
    refine ((((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      _).hasDerivAt.comp r (((hasDerivAt_id r).const_mul 2).sub_const 1)).const_mul
        Real.pi).congr_deriv ?_
    simp [twistSpeed]
  have hd : ∀ r, HasDerivAt P (twistSpeed r * Real.sin (twistAngle r) ^ 2) r := fun r => by
    refine (((hθ r).sub ((hθ r).sin.mul (hθ r).cos)).div_const 2).congr_deriv ?_
    linear_combination (-(twistSpeed r) / 2) * Real.cos_sq_add_sin_sq (twistAngle r)
  have hP : ∀ r, 1 ≤ r → P r = Real.pi / 2 := fun r hr => by
    simp [P, twistAngle, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * r - 1)]
  have hball : (volume (Metric.ball (0 : E3) 1)).toReal = Real.pi * 4 / 3 := by
    rw [EuclideanSpace.volume_ball_fin_three]
    simp
    positivity
  have hcont : Continuous fun r => twistSpeed r * Real.sin (twistAngle r) ^ 2 := by
    have h1 : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
    unfold twistSpeed twistAngle
    exact (continuous_const.mul ((h1.comp (by fun_prop)).mul continuous_const)).mul
      ((Real.continuous_sin.comp (continuous_const.mul
        (Real.smoothTransition.continuous.comp (by fun_prop)))).pow 2)
  have hint : ∫ r in Ioi (0 : ℝ), twistSpeed r * Real.sin (twistAngle r) ^ 2 = Real.pi / 2 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0) fun r hr => ?_,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
        (hcont.intervalIntegrable _ _), hP 1 le_rfl]
    · simp [P, twistAngle, Real.smoothTransition.zero_of_nonpos]
    · have hr1 : 1 < r := not_le.1 fun h => hr.2 ⟨hr.1, h⟩
      exact (hd r).unique ((hasDerivAt_const r (Real.pi / 2)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds hr1) fun s hs => hP s (le_of_lt hs)))
  rw [integral_fun_norm_addHaar volume
    (fun r => -48 * (twistSpeed r * Real.sin (twistAngle r) ^ 2 / r ^ 2)),
    finrank_euclideanSpace_fin]
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) •
      (-48 * (twistSpeed r * Real.sin (twistAngle r) ^ 2 / r ^ 2)) =
      -48 * ∫ r in Ioi (0 : ℝ), twistSpeed r * Real.sin (twistAngle r) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have : r ≠ 0 := ne_of_gt hr
    simp only [smul_eq_mul, show (3 : ℕ) - 1 = 2 from rfl]
    field_simp
  rw [hcongr, hint]
  simp only [Measure.real, hball, nsmul_eq_mul, smul_eq_mul]
  ring

end Manifold

end
