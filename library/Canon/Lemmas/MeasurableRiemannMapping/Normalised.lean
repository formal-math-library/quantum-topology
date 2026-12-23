/-
Normalised quasiconformal diffeomorphisms of the plane.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Normalised quasiconformal diffeomorphisms

A normalised map is a continuously differentiable homeomorphism `e` of the plane fixing `0` and
`1` with `|∂̄e| ≤ k |∂e|` and `∂e` nowhere zero.  Its inverse is again one, with the same `k`, and
the area formula bounds the integral of the square of the operator bound `|∂e| + |∂̄e|`, with or
without the weight of the sphere, by `(1 + k) / (1 - k)` times an area.

## Main definitions

* `MeasurableRiemann.IsNormalised`: the maps considered.
* `MeasurableRiemann.dilatation`: the constant `(1 + k) / (1 - k)`.
* `MeasurableRiemann.sphericalDensity`: the density of the spherical length of images of curves.

## Main results

* `MeasurableRiemann.IsNormalised.symm`: the inverse.
* `MeasurableRiemann.IsNormalised.setLIntegral_sq_le`: the energy of a set.
* `MeasurableRiemann.IsNormalised.lintegral_sphericalDensity_sq_le`: the spherical energy.
-/

open Complex MeasureTheory Set Function
open scoped ComplexConjugate ENNReal
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ} {e : ℂ ≃ₜ ℂ}

/-- A continuously differentiable homeomorphism of the plane of dilatation at most `k`, with
nonvanishing `∂`, which fixes `0` and `1`. -/
structure IsNormalised (k : ℝ) (e : ℂ ≃ₜ ℂ) : Prop where
  contDiff : ContDiff ℝ 1 e
  norm_wirtingerBar_le : ∀ z, ‖wirtingerBar e z‖ ≤ k * ‖wirtinger e z‖
  wirtinger_ne_zero : ∀ z, wirtinger e z ≠ 0
  map_zero : e 0 = 0
  map_one : e 1 = 1

/-- The factor between the square of the length bound and the Jacobian. -/
def dilatation (k : ℝ) : ℝ := (1 + k) / (1 - k)

/-- The factor is nonnegative for `0 ≤ k < 1`. -/
theorem dilatation_nonneg (h₀ : 0 ≤ k) (h₁ : k < 1) : 0 ≤ dilatation k :=
  div_nonneg (add_nonneg zero_le_one h₀) (sub_nonneg.2 h₁.le)

/-- The density of the spherical length of images of curves. -/
def sphericalDensity (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (‖wirtinger f z‖ + ‖wirtingerBar f z‖) / (1 + ‖f z‖ ^ 2)

/-- The derivative is bounded by the sum of the Wirtinger derivatives. -/
theorem norm_fderiv_apply_le (f : ℂ → ℂ) (z v : ℂ) :
    ‖fderiv ℝ f z v‖ ≤ (‖wirtinger f z‖ + ‖wirtingerBar f z‖) * ‖v‖ := by
  rw [fderiv_apply_eq, add_mul]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, norm_conj])

namespace IsNormalised

/-- The Wirtinger derivatives are continuous. -/
theorem continuous_wirtinger (h : IsNormalised k e) :
    Continuous (wirtinger e) ∧ Continuous (wirtingerBar e) := by
  simpa using continuousOn_wirtinger isOpen_univ h.contDiff.contDiffOn

/-- The spherical density is continuous. -/
theorem continuous_sphericalDensity (h : IsNormalised k e) : Continuous (sphericalDensity e) :=
  ((h.continuous_wirtinger.1.norm).add h.continuous_wirtinger.2.norm).div₀
    (continuous_const.add (e.continuous.norm.pow 2)) fun _ => by positivity

/-- The Jacobian is positive. -/
theorem det_pos (h : IsNormalised k e) (h₁ : k < 1) (z : ℂ) : 0 < (fderiv ℝ e z).det := by
  rw [det_fderiv, normSq_eq_norm_sq, normSq_eq_norm_sq, sub_pos]
  have ha := norm_pos_iff.2 (h.wirtinger_ne_zero z)
  refine pow_lt_pow_left₀ ((h.norm_wirtingerBar_le z).trans_lt ?_) (norm_nonneg _) two_ne_zero
  exact mul_lt_of_lt_one_left ha h₁

/-- The square of the length bound is at most a multiple of the Jacobian. -/
theorem sq_le_mul_det (h : IsNormalised k e) (h₁ : k < 1) (z : ℂ) :
    (‖wirtinger e z‖ + ‖wirtingerBar e z‖) ^ 2 ≤ dilatation k * (fderiv ℝ e z).det := by
  rw [det_fderiv, normSq_eq_norm_sq, normSq_eq_norm_sq, dilatation, div_mul_eq_mul_div,
    le_div_iff₀ (sub_pos.2 h₁)]
  have := h.norm_wirtingerBar_le z
  have := norm_nonneg (wirtinger e z)
  have := norm_nonneg (wirtingerBar e z)
  nlinarith

/-- The inverse is normalised. -/
protected theorem symm (h : IsNormalised k e) (h₁ : k < 1) : IsNormalised k e.symm := by
  have hbij : ∀ z, Function.Bijective (fderiv ℝ e z) := fun z =>
    (LinearMap.equivOfDetNeZero (fderiv ℝ e z : ℂ →ₗ[ℝ] ℂ) (h.det_pos h₁ z).ne').bijective
  have hg : ContDiff ℝ 1 e.symm := by
    refine e.contDiff_symm (f₀' := fun z => ContinuousLinearEquiv.ofBijective (fderiv ℝ e z)
      (LinearMap.ker_eq_bot.2 (hbij z).1) (LinearMap.range_eq_top.2 (hbij z).2)) (fun z => ?_)
      h.contDiff
    exact (h.contDiff.differentiable one_ne_zero z).hasFDerivAt
  have key : ∀ w,
      wirtinger e.symm w * wirtinger e (e.symm w) +
          wirtingerBar e.symm w * conj (wirtingerBar e (e.symm w)) = 1 ∧
        wirtinger e.symm w * wirtingerBar e (e.symm w) +
          wirtingerBar e.symm w * conj (wirtinger e (e.symm w)) = 0 := fun w => by
    have hid : (e.symm : ℂ → ℂ) ∘ e = id := funext e.symm_apply_apply
    have hi := wirtinger_of_differentiableAt (differentiableAt_id (𝕜 := ℂ) (x := e.symm w))
    have hc := wirtinger_comp (f := e.symm) (g := e) (z := e.symm w)
      (hg.differentiable one_ne_zero _) (h.contDiff.differentiable one_ne_zero _)
    simp only [hid, hi, deriv_id, e.apply_symm_apply] at hc
    exact ⟨hc.1.symm, hc.2.symm⟩
  refine ⟨hg, fun w => ?_, fun w hw => ?_, e.injective (by simp [h.map_zero]),
    e.injective (by simp [h.map_one])⟩
  · set z := e.symm w
    have ha := norm_pos_iff.2 (h.wirtinger_ne_zero z)
    have h2 := congrArg norm (eq_neg_of_add_eq_zero_left (key w).2)
    rw [norm_neg, norm_mul, norm_mul, norm_conj] at h2
    refine le_of_mul_le_mul_right ?_ ha
    rw [← h2, mul_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.norm_wirtingerBar_le z) (norm_nonneg _)
  · obtain ⟨k1, k2⟩ := key w
    rw [hw, zero_mul, zero_add, mul_eq_zero, map_eq_zero] at k2
    rcases k2 with k2 | k2
    · simp [hw, k2] at k1
    · exact h.wirtinger_ne_zero _ k2

/-- The area formula on a measurable set. -/
theorem setLIntegral_det_mul (h : IsNormalised k e) (h₁ : k < 1) {S : Set ℂ}
    (hS : MeasurableSet S) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in S, ENNReal.ofReal (fderiv ℝ e z).det * g (e z) = ∫⁻ w in e '' S, g w := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun z _ => (h.contDiff.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    e.injective.injOn g]
  exact lintegral_congr fun z => by rw [abs_of_pos (h.det_pos h₁ z)]

/-- **The energy** of a set is at most the dilatation times the area of the image. -/
theorem setLIntegral_sq_le (h : IsNormalised k e) (h₀ : 0 ≤ k) (h₁ : k < 1) {S : Set ℂ}
    (hS : MeasurableSet S) :
    ∫⁻ z in S, ENNReal.ofReal ((‖wirtinger e z‖ + ‖wirtingerBar e z‖) ^ 2) ≤
      ENNReal.ofReal (dilatation k) * volume (e '' S) := by
  refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (h.sq_le_mul_det h₁ z)).trans_eq ?_
  simp only [ENNReal.ofReal_mul (dilatation_nonneg h₀ h₁)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have := h.setLIntegral_det_mul h₁ hS 1
  simp only [Pi.one_apply, mul_one, setLIntegral_one] at this
  rw [this]

end IsNormalised

/-- The total area of the sphere in this normalisation. -/
def sphereArea : ℝ :=
  (∫⁻ w : ℂ, ENNReal.ofReal ((1 + ‖w‖ ^ 2) ^ 2)⁻¹).toReal

/-- The area of the sphere is finite. -/
theorem lintegral_sphere_lt_top : ∫⁻ w : ℂ, ENNReal.ofReal ((1 + ‖w‖ ^ 2) ^ 2)⁻¹ < ⊤ := by
  have h : Integrable fun w : ℂ => ((1 : ℝ) + ‖w‖ ^ 2) ^ (-(4 : ℝ) / 2) :=
    integrable_rpow_neg_one_add_norm_sq (by simp [Complex.finrank_real_complex]; norm_num)
  refine lt_of_eq_of_lt (lintegral_congr fun w => ?_) h.lintegral_lt_top
  congr 1
  rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast]

/-- The area of the sphere is nonnegative. -/
theorem sphereArea_nonneg : 0 ≤ sphereArea := ENNReal.toReal_nonneg

/-- **The spherical energy** is bounded by the dilatation alone. -/
theorem IsNormalised.lintegral_sphericalDensity_sq_le (h : IsNormalised k e) (h₀ : 0 ≤ k)
    (h₁ : k < 1) : ∫⁻ z, ENNReal.ofReal (sphericalDensity e z ^ 2) ≤
      ENNReal.ofReal (dilatation k * sphereArea) := by
  have harea := h.setLIntegral_det_mul h₁ MeasurableSet.univ
    fun w => ENNReal.ofReal ((1 + ‖w‖ ^ 2) ^ 2)⁻¹
  rw [image_univ, e.surjective.range_eq, setLIntegral_univ, setLIntegral_univ] at harea
  rw [ENNReal.ofReal_mul (dilatation_nonneg h₀ h₁), sphereArea,
    ENNReal.ofReal_toReal lintegral_sphere_lt_top.ne, ← harea,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (dilatation_nonneg h₀ h₁),
    ← ENNReal.ofReal_mul' (by positivity), sphericalDensity, div_pow, div_eq_mul_inv]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (h.sq_le_mul_det h₁ z) (by positivity))

end MeasurableRiemann
