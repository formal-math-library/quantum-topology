/-
The core of a deformed cusp in the model cone.
-/
import Canon.Lemmas.Hyperbolic.ConeHolonomy
import Canon.Lemmas.Hyperbolic.CuspDeformation
import Canon.Lemmas.RefinedNotions.DeformedVolume.ConeTopology

/-!
# The core of a deformed cusp

A deformed cusp whose meridian is a rotation is closed up by a core.  This file has the coordinates
of a model cone around the core.

## Main definitions

* `RefinedNotions.core`: the tube about the core as a model cone.

## Main results

* `RefinedNotions.dist_core`: it is locally isometric to the developed cusp.
-/

open Set Metric Topology Filter Real
open Hyperbolic Hyperbolic.ConeModel

noncomputable section

namespace RefinedNotions

/-- The map of the plane that changes the moduli by `f` and keeps the arguments. -/
def radial (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((f ‖z‖ / ‖z‖ : ℝ) : ℂ) * z

/-- The modulus of the image of a radial map. -/
theorem norm_radial {f : ℝ → ℝ} (h0 : f 0 = 0) (z : ℂ) : ‖radial f z‖ = |f ‖z‖| := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radial, h0]
  · rw [radial, norm_mul, Complex.norm_real, norm_eq_abs, abs_div, abs_norm,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

/-- Radial maps of continuous functions are continuous. -/
theorem continuous_radial {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) :
    Continuous (radial f) :=
  continuous_iff_continuousAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · have h : Tendsto (fun z : ℂ => |f ‖z‖|) (𝓝 0) (𝓝 |f ‖(0 : ℂ)‖|) :=
        (by fun_prop : Continuous fun z : ℂ => |f ‖z‖|).tendsto 0
      rw [ContinuousAt, show radial f 0 = 0 by simp [radial], tendsto_zero_iff_norm_tendsto_zero]
      simpa [norm_radial h0, h0] using h
    · have := norm_ne_zero_iff.2 hz
      unfold radial
      fun_prop (disch := assumption)

/-- The radial map of an inverse function. -/
theorem radial_radial {f g : ℝ → ℝ} (h0 : f 0 = 0) (hf : ∀ s, 0 ≤ s → 0 ≤ f s)
    (h : ∀ s, 0 ≤ s → g (f s) = s) (z : ℂ) : radial g (radial f z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radial]
  · have h1 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have h2 : f ‖z‖ ≠ 0 := fun h2 =>
      h1 ((h _ (norm_nonneg z)).symm.trans ((congrArg g (h2.trans h0.symm)).trans (h 0 le_rfl)))
    rw [radial, norm_radial h0, abs_of_nonneg (hf _ (norm_nonneg z)), h _ (norm_nonneg z), radial,
      ← mul_assoc, ← Complex.ofReal_mul]
    field_simp
    simp

variable {α : ℝ} [hα : Fact (0 < α)]

/-- **The tube about the core of a deformed cusp as a model cone.**  The meridian of the cusp is a
rotation through `α` and its other generator is the translation by `T`. -/
def core (α : ℝ) [hα : Fact (0 < α)] {T : ℂ} (hT : T.im ≠ 0) : ℂ × ℝ ≃ₜ ConeSpace α :=
  Homeomorph.trans
    { toFun := fun p => (radial (fun s => arsinh (s / α)) p.1 *
        Complex.exp ((2 * π * (p.2 * T.re) : ℝ) * Complex.I), -α * p.2 * T.im)
      invFun := fun q => (radial (fun s => α * sinh s)
        (q.1 * Complex.exp (-(2 * π * (-q.2 / (α * T.im) * T.re) : ℝ) * Complex.I)),
          -q.2 / (α * T.im))
      left_inv := fun p => by
        have h := hα.out.ne'
        have h1 : -(-α * p.2 * T.im) / (α * T.im) = p.2 := by field_simp
        refine Prod.ext ?_ h1
        simp only [h1]
        rw [mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]
        refine radial_radial (by simp) (fun s hs => ?_) (fun s hs => ?_) _
        · exact arsinh_nonneg_iff.2 (div_nonneg hs hα.out.le)
        · rw [sinh_arsinh, mul_div_cancel₀ _ h]
      right_inv := fun q => by
        have h := hα.out.ne'
        have h1 : -α * (-q.2 / (α * T.im)) * T.im = q.2 := by field_simp
        refine Prod.ext ?_ h1
        simp only
        rw [radial_radial (by simp) (fun s hs => ?_) fun s hs => ?_, mul_assoc, ← Complex.exp_add,
          neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
        · exact mul_nonneg hα.out.le (sinh_nonneg_iff.2 hs)
        · rw [mul_div_cancel_left₀ _ h, arsinh_sinh]
      continuous_toFun := by
        have := continuous_radial (f := fun s => arsinh (s / α))
          (continuous_arsinh.comp (continuous_id.div_const α)) (by simp)
        fun_prop
      continuous_invFun := by
        have := continuous_radial (f := fun s => α * sinh s) (by fun_prop) (by simp)
        fun_prop }
    (coneCoords α).symm

variable {T : ℂ} (hT : T.im ≠ 0)

/-- The core goes to the axis of the model cone. -/
theorem core_mem_axis_iff (p : ℂ × ℝ) : core α hT p ∈ ConeSpace.axis α ↔ p.1 = 0 := by
  have h : (core α hT p).coords.1 = radial (fun s => arsinh (s / α)) p.1 *
    Complex.exp ((2 * π * (p.2 * T.re) : ℝ) * Complex.I) := rfl
  rw [ConeSpace.mem_axis, h, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), ← norm_eq_zero,
    norm_radial (by simp), abs_eq_zero, arsinh_eq_zero_iff, div_eq_zero_iff, norm_eq_zero,
    or_iff_left hα.out.ne']

/-- The point of the model cone that belongs to a point of the cusp. -/
theorem core_eq_conePolar {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    core α hT (Complex.exp ((2 * π * x : ℝ) * Complex.I) / t, y) =
      ConeSpace.ofCoords α (conePolar α (arsinh (1 / (α * t))) (α * (x + y * T.re))
        (-α * y * T.im)) := by
  have h := hα.out.ne'
  have h1 : ‖Complex.exp ((2 * π * x : ℝ) * Complex.I) / t‖ = 1 / t := by
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, norm_of_nonneg ht.le]
  have h2 : 2 * π * (α * (x + y * T.re)) / α = 2 * π * x + 2 * π * (y * T.re) := by
    field_simp
  have h3 : 1 / t / α = 1 / (α * t) := by field_simp
  refine Prod.ext ?_ rfl
  show radial _ _ * _ = (_ : ℂ) * _
  have h4 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  rw [radial, h1, h2, h3, Complex.ofReal_add, add_mul, Complex.exp_add]
  push_cast
  field_simp

/-- The developed point of a deformed cusp in cylindrical coordinates. -/
theorem cuspDev_eq_smul_fermiPolar {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    cuspDev (α * Complex.I) (Hyperbolic.UpperHalfSpace.mk (x + y * T) t ht) =
      affineMatrix (-Complex.log (α * Complex.I)) (-1 / (α * Complex.I)) •
        fermiPolar (arsinh (1 / (α * t))) (α * (x + y * T.re)) (-α * y * T.im) := by
  have h := hα.out
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
  have hc : (α * Complex.I : ℂ) ≠ 0 := mul_ne_zero hα' Complex.I_ne_zero
  have hn : ‖(α * Complex.I : ℂ)‖ = α := by simp [abs_of_pos h]
  have hr : 0 < √(1 + α ^ 2 * t ^ 2) := sqrt_pos.2 (by positivity)
  have hcosh : cosh (arsinh (1 / (α * t))) = √(1 + α ^ 2 * t ^ 2) / (α * t) := by
    have h1 : 1 + α ^ 2 * t ^ 2 = (1 + (1 / (α * t)) ^ 2) * (α * t) ^ 2 := by
      field_simp
      ring
    rw [cosh_arsinh, h1, sqrt_mul (by positivity), sqrt_sq (by positivity),
      mul_div_cancel_right₀ _ (by positivity)]
  have htanh : tanh (arsinh (1 / (α * t))) = 1 / √(1 + α ^ 2 * t ^ 2) := by
    rw [tanh_eq_sinh_div_cosh, sinh_arsinh, hcosh]
    field_simp
  have hz : (α * Complex.I * (x + y * T) : ℂ) =
      ((-α * y * T.im : ℝ) : ℂ) + (α * (x + y * T.re) : ℝ) * Complex.I := by
    apply Complex.ext <;> simp
    ring
  refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
  · refine mul_left_cancel₀ hc (add_right_cancel (b := 1) ?_)
    rw [mul_cuspDev_z_add_one, affineMatrix_smul_z, Complex.exp_neg, Complex.exp_log hc, hn,
      Hyperbolic.UpperHalfSpace.mk_z, Hyperbolic.UpperHalfSpace.mk_t, fermiPolar_z, htanh, hz,
      Complex.exp_add]
    push_cast
    field_simp
    ring
  · rw [cuspDev_t, affineMatrix_smul_t, hn, Hyperbolic.UpperHalfSpace.mk_z,
      Hyperbolic.UpperHalfSpace.mk_t, fermiPolar_t,
      hcosh, hz, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.neg_re,
      Complex.log_re, hn, exp_neg, exp_log h, ← Complex.ofReal_exp, Complex.norm_real,
      norm_of_nonneg (exp_pos _).le]
    field_simp

/-- **The tube about the core is locally isometric to the developed cusp.** -/
theorem dist_core {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') {x y x' y' : ℝ}
    (h : |α * (x + y * T.re) - α * (x' + y' * T.re)| ≤ min (α / 2) π) :
    dist (core α hT (Complex.exp ((2 * π * x : ℝ) * Complex.I) / t, y))
        (core α hT (Complex.exp ((2 * π * x' : ℝ) * Complex.I) / t', y')) =
      dist (cuspDev (α * Complex.I) (Hyperbolic.UpperHalfSpace.mk (x + y * T) t ht))
        (cuspDev (α * Complex.I) (Hyperbolic.UpperHalfSpace.mk (x' + y' * T) t' ht')) := by
  have h0 := hα.out
  have h1 : ∀ {t : ℝ}, 0 < t → 0 ≤ arsinh (1 / (α * t)) := fun ht =>
    arsinh_nonneg_iff.2 (by positivity)
  rw [core_eq_conePolar hT ht, core_eq_conePolar hT ht', cuspDev_eq_smul_fermiPolar ht,
    cuspDev_eq_smul_fermiPolar ht', dist_smul]
  exact rawDist_conePolar h0 (h1 ht) (h1 ht') (h.trans (min_le_left _ _))
    (h.trans (min_le_right _ _)) _ _

end RefinedNotions
