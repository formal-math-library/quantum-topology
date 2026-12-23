import Canon.Other.Proofs.Lemmas.Analysis.HalfDiscMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Coordinates of the half disc

In the coordinates `x` and `y / √(1 - x²)` the half disc without its corners is the part
`0 ≤ η ≤ 1` of the strip `|x| < 1`. The map `exp (log ((1 + x) / (1 - x)) + π η i)` carries it to
the closed upper half plane without `0`.

## Main definitions

* `Canon.PlaneCurves.lensCoord`, `Canon.PlaneCurves.lensPoint`: the coordinates and their inverse.
* `Canon.PlaneCurves.lensPlane`, `Canon.PlaneCurves.lensPlaneInv`: the map to the half plane.
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Real

namespace Canon.PlaneCurves

/-- The abscissa and the height relative to that of the semicircle. -/
def lensCoord (z : ℂ) : ℂ := z.re + (z.im / √(1 - z.re ^ 2) : ℝ) * I

/-- The point with given abscissa and relative height. -/
def lensPoint (w : ℂ) : ℂ := w.re + (w.im * √(1 - w.re ^ 2) : ℝ) * I

@[simp]
theorem lensCoord_re (z : ℂ) : (lensCoord z).re = z.re := by simp [lensCoord]

@[simp]
theorem lensCoord_im (z : ℂ) : (lensCoord z).im = z.im / √(1 - z.re ^ 2) := by simp [lensCoord]

@[simp]
theorem lensPoint_re (w : ℂ) : (lensPoint w).re = w.re := by simp [lensPoint]

@[simp]
theorem lensPoint_im (w : ℂ) : (lensPoint w).im = w.im * √(1 - w.re ^ 2) := by simp [lensPoint]

variable {z w : ℂ}

/-- The width of the half disc is positive over the open interval. -/
theorem sqrt_one_sub_sq_pos {x : ℝ} (hx : |x| < 1) : 0 < √(1 - x ^ 2) :=
  Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one x).2 hx))

/-- The coordinates determine the point. -/
theorem lensPoint_lensCoord (hz : |z.re| < 1) : lensPoint (lensCoord z) = z :=
  Complex.ext (by simp) (by simp [div_mul_cancel₀ _ (sqrt_one_sub_sq_pos hz).ne'])

/-- Every pair of coordinates is taken. -/
theorem lensCoord_lensPoint (hw : |w.re| < 1) : lensCoord (lensPoint w) = w :=
  Complex.ext (by simp) (by simp [mul_div_cancel_right₀ _ (sqrt_one_sub_sq_pos hw).ne'])

/-- The coordinates are smooth on the strip. -/
theorem contDiffAt_lensCoord (hz : |z.re| < 1) : ContDiffAt ℝ ∞ lensCoord z :=
  (ofRealCLM.contDiff.comp reCLM.contDiff).contDiffAt.add
    ((ofRealCLM.contDiff.contDiffAt.comp z (imCLM.contDiff.contDiffAt.div
      ((contDiffAt_const.sub (reCLM.contDiff.pow 2).contDiffAt).sqrt
        (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hz)).ne')
      (sqrt_one_sub_sq_pos hz).ne')).mul contDiffAt_const)

/-- The point is smooth in its coordinates. -/
theorem contDiffAt_lensPoint (hw : |w.re| < 1) : ContDiffAt ℝ ∞ lensPoint w :=
  (ofRealCLM.contDiff.comp reCLM.contDiff).contDiffAt.add
    ((ofRealCLM.contDiff.contDiffAt.comp w (imCLM.contDiff.contDiffAt.mul
      ((contDiffAt_const.sub (reCLM.contDiff.pow 2).contDiffAt).sqrt
        (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hw)).ne'))).mul contDiffAt_const)

/-- The half disc in the coordinates. -/
theorem mem_upperHalfBall_iff (hz : |z.re| < 1) :
    z ∈ upperHalfBall ↔ (lensCoord z).im ∈ Icc (0 : ℝ) 1 := by
  have hs := sqrt_one_sub_sq_pos hz
  rw [upperHalfBall, mem_inter_iff, mem_closedBall_zero_iff, Complex.norm_def,
    Real.sqrt_le_one, normSq_apply, lensCoord_im, mem_Icc, le_div_iff₀ hs, zero_mul,
    div_le_one hs]
  show _ ∧ 0 ≤ z.im ↔ _
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [Real.le_sqrt h (sub_nonneg.2 ((sq_lt_one_iff_abs_lt_one _).2 hz).le)]
  constructor <;> intro <;> nlinarith

/-- The open half disc. -/
def openLens : Set ℂ := {z | 0 < z.im ∧ ‖z‖ < 1}

/-- The open half disc is open. -/
theorem isOpen_openLens : IsOpen openLens :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_norm continuous_const)

/-- The open half disc lies in the strip. -/
theorem abs_re_lt_one (hz : z ∈ openLens) : |z.re| < 1 := (abs_re_le_norm z).trans_lt hz.2

/-- The open half disc in the coordinates. -/
theorem mem_openLens_iff (hz : |z.re| < 1) :
    z ∈ openLens ↔ (lensCoord z).im ∈ Ioo (0 : ℝ) 1 := by
  have hs := sqrt_one_sub_sq_pos hz
  rw [lensCoord_im, mem_Ioo, lt_div_iff₀ hs, zero_mul, div_lt_one hs]
  show 0 < z.im ∧ ‖z‖ < 1 ↔ _
  refine and_congr_right fun h => ?_
  rw [Real.lt_sqrt h.le, Complex.norm_def, Real.sqrt_lt' one_pos, normSq_apply]
  constructor <;> intro <;> nlinarith

/-- The open half disc lies in the closed one. -/
theorem openLens_subset : openLens ⊆ upperHalfBall := fun _ hz =>
  ⟨mem_closedBall_zero_iff.2 hz.2.le, hz.1.le⟩

/-- On the axis the relative height changes as the height. -/
theorem fderiv_lensCoord_im_axis (hz : |z.re| < 1) (h0 : z.im = 0) :
    fderiv ℝ (fun w => (lensCoord w).im) z = (√(1 - z.re ^ 2))⁻¹ • imCLM := by
  have hd := ((contDiffAt_const.sub (reCLM.contDiff.pow 2).contDiffAt).sqrt
    (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hz)).ne' |>.inv
      (sqrt_one_sub_sq_pos hz).ne' |>.differentiableAt (n := ∞) (by simp) :
    DifferentiableAt ℝ (fun w : ℂ => (√(1 - w.re ^ 2))⁻¹) z).hasFDerivAt
  exact (HasFDerivAt.congr_of_eventuallyEq ((imCLM.hasFDerivAt.mul hd).congr_fderiv (by simp [h0]))
    (.of_forall fun w => by simp [div_eq_mul_inv])).fderiv

/-- On the semicircle the relative height changes as the distance from the circle. -/
theorem fderiv_lensCoord_im_semicircle (hz : |z.re| < 1) (h1 : (lensCoord z).im = 1) :
    fderiv ℝ (fun w => (lensCoord w).im) z =
      (-(2 * (1 - z.re ^ 2))⁻¹) • fderiv ℝ (fun w => 1 - normSq w) z := by
  have hv : (1 - z.re ^ 2) ≠ 0 := (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hz)).ne'
  set η : ℂ → ℝ := fun w => (lensCoord w).im
  have hη : HasFDerivAt η (fderiv ℝ η z) z :=
    ((imCLM.contDiff.contDiffAt.comp z (contDiffAt_lensCoord hz)).differentiableAt
      (by simp)).hasFDerivAt
  have hN : HasFDerivAt (fun w : ℂ => 1 - normSq w) (fderiv ℝ (fun w => 1 - normSq w) z) z :=
    ((contDiff_const.sub ((reCLM.contDiff.mul reCLM.contDiff).add
      (imCLM.contDiff.mul imCLM.contDiff)) : ContDiff ℝ ∞ fun w : ℂ => 1 - normSq w).differentiable
        (by simp) z).hasFDerivAt
  have hV : HasFDerivAt (fun w : ℂ => 1 - w.re ^ 2) (fderiv ℝ (fun w : ℂ => 1 - w.re ^ 2) z) z :=
    ((contDiff_const.sub (reCLM.contDiff.pow 2) : ContDiff ℝ ∞ fun w : ℂ => 1 - w.re ^ 2)
      |>.differentiable (by simp) z).hasFDerivAt
  have heq : (fun w : ℂ => 1 - normSq w) =ᶠ[𝓝 z] fun w => (1 - w.re ^ 2) * (1 - η w * η w) := by
    filter_upwards [continuous_re.abs.continuousAt.eventually_lt_const hz] with w hw
    have hs := Real.mul_self_sqrt (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hw)).le
    simp only [η, lensCoord_im, div_mul_div_comm, hs, normSq_apply]
    field_simp [(sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hw)).ne']
    ring
  have h := ((hV.mul ((hasFDerivAt_const (1 : ℝ) z).sub (hη.mul hη))).congr_of_eventuallyEq
    heq).unique hN
  rw [← h]
  simp only [Pi.sub_apply, Pi.mul_apply, show η z = 1 from h1]
  ext v
  simp only [smul_eq_mul, smul_apply, add_apply, sub_apply, zero_apply]
  field_simp
  ring

/-- Coordinates of the strip over the logarithm of the half plane. -/
def lensLog (w : ℂ) : ℂ := (Real.log (1 + w.re) - Real.log (1 - w.re) : ℝ) + (π * w.im : ℝ) * I

/-- The map of the half disc without its corners to the half plane. -/
def lensPlane (z : ℂ) : ℂ := exp (lensLog (lensCoord z))

/-- The inverse of `lensPlane`. -/
def lensPlaneInv (u : ℂ) : ℂ :=
  lensPoint (((‖u‖ - 1) / (‖u‖ + 1) : ℝ) + (arg u / π : ℝ) * I)

/-- The map to the half plane is smooth on the strip. -/
theorem contDiffAt_lensPlane (hz : |z.re| < 1) : ContDiffAt ℝ ∞ lensPlane z := by
  have h := abs_lt.1 hz
  have hl : ContDiffAt ℝ ∞ lensLog (lensCoord z) :=
    ((ofRealCLM.contDiff.contDiffAt.comp _
      (((contDiffAt_const.add reCLM.contDiff.contDiffAt).log
          (show 1 + (lensCoord z).re ≠ 0 by rw [lensCoord_re]; linarith)).sub
        ((contDiffAt_const.sub reCLM.contDiff.contDiffAt).log
          (show 1 - (lensCoord z).re ≠ 0 by rw [lensCoord_re]; linarith)))).add
      ((ofRealCLM.contDiff.contDiffAt.comp _
        (contDiffAt_const.mul imCLM.contDiff.contDiffAt)).mul contDiffAt_const))
  exact Complex.contDiff_exp.contDiffAt.comp z (hl.comp z (contDiffAt_lensCoord hz))

/-- The distance from the origin of an image. -/
theorem norm_lensPlane (hz : |z.re| < 1) : ‖lensPlane z‖ = (1 + z.re) / (1 - z.re) := by
  have h := abs_lt.1 hz
  rw [lensPlane, norm_exp, show (lensLog (lensCoord z)).re =
    Real.log (1 + z.re) - Real.log (1 - z.re) by simp [lensLog], Real.exp_sub,
    Real.exp_log (by linarith), Real.exp_log (by linarith)]

/-- The argument of an image. -/
theorem arg_lensPlane (h : (lensCoord z).im ∈ Ioc (-1 : ℝ) 1) :
    arg (lensPlane z) = π * (lensCoord z).im := by
  have hη : (lensLog (lensCoord z)).im = π * (lensCoord z).im := by simp [lensLog, -lensCoord_im]
  rw [lensPlane, ← log_im, log_exp ?_ ?_, hη] <;>
    rw [hη] <;> nlinarith [Real.pi_pos, h.1, h.2]

/-- The point is recovered from its image. -/
theorem lensPlaneInv_lensPlane (hz : |z.re| < 1) (h : (lensCoord z).im ∈ Ioc (-1 : ℝ) 1) :
    lensPlaneInv (lensPlane z) = z := by
  have hx := abs_lt.1 hz
  rw [lensPlaneInv, arg_lensPlane h, norm_lensPlane hz, mul_div_cancel_left₀ _ Real.pi_pos.ne',
    show ((1 + z.re) / (1 - z.re) - 1) / ((1 + z.re) / (1 - z.re) + 1) = (lensCoord z).re by
      rw [lensCoord_re]
      field_simp [show 1 - z.re ≠ 0 by linarith]
      ring,
    re_add_im, lensPoint_lensCoord hz]

/-- The open half disc goes into the open half plane. -/
theorem im_lensPlane_pos (hz : z ∈ openLens) : 0 < (lensPlane z).im := by
  have h := (mem_openLens_iff (abs_re_lt_one hz)).1 hz
  rw [lensPlane, exp_im]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) <;>
    simp [lensLog, -lensCoord_im] <;> nlinarith [Real.pi_pos, h.1, h.2]

/-- The axis and the semicircle go to the axis. -/
theorem im_lensPlane_eq_zero (h : (lensCoord z).im = 0 ∨ (lensCoord z).im = 1) :
    (lensPlane z).im = 0 := by
  rw [lensPlane, exp_im]
  rcases h with h | h <;> simp [lensLog, -lensCoord_im, h]

/-- The inverse map is smooth on the open half plane. -/
theorem contDiffAt_lensPlaneInv {u : ℂ} (hu : 0 < u.im) : ContDiffAt ℝ ∞ lensPlaneInv u := by
  have hu0 : u ≠ 0 := fun e => by simp [e] at hu
  have harg : ContDiffAt ℝ ∞ arg u :=
    ((imCLM.contDiff.contDiffAt.comp u ((contDiffAt_log (.inr hu.ne')).restrict_scalars ℝ))
      |>.congr_of_eventuallyEq (.of_forall fun w => (log_im w).symm))
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) u := contDiffAt_id.norm ℝ hu0
  refine (contDiffAt_lensPoint ?_).comp u
    ((ofRealCLM.contDiff.contDiffAt.comp u ((hn.sub contDiffAt_const).div
      (hn.add contDiffAt_const) (by positivity))).add
      ((ofRealCLM.contDiff.contDiffAt.comp u (harg.div_const π)).mul contDiffAt_const))
  simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_self,
    add_zero]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖u‖ + 1), div_lt_one (by positivity),
    abs_lt]
  constructor <;> linarith [norm_pos_iff.2 hu0]

/-- The open half plane comes back into the open half disc. -/
theorem lensPlaneInv_mem {u : ℂ} (hu : 0 < u.im) :
    lensPlaneInv u ∈ openLens ∧ lensPlane (lensPlaneInv u) = u := by
  have hu0 : u ≠ 0 := fun e => by simp [e] at hu
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set x := (‖u‖ - 1) / (‖u‖ + 1)
  have hx : |x| < 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖u‖ + 1), div_lt_one (by positivity),
      abs_lt]
    constructor <;> linarith
  set w : ℂ := (x : ℝ) + (arg u / π : ℝ) * I with hw
  have hwr : w.re = x := by simp [hw]
  have hwi : w.im = arg u / π := by simp [hw]
  have hlc : lensCoord (lensPlaneInv u) = w := lensCoord_lensPoint (by rwa [hwr])
  have hre : |(lensPlaneInv u).re| < 1 := by rw [← lensCoord_re, hlc, hwr]; exact hx
  have ha : arg u ∈ Ioo 0 π := by
    refine ⟨(arg_nonneg_iff.2 hu.le).lt_of_ne fun e => ?_, arg_lt_pi_iff.2 (.inr hu.ne')⟩
    exact hu.ne' (arg_eq_zero_iff.1 e.symm).2
  refine ⟨(mem_openLens_iff hre).2 ?_, ?_⟩
  · rw [hlc, hwi]
    exact ⟨div_pos ha.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 ha.2⟩
  · rw [lensPlane, hlc, lensLog, hwr, hwi, mul_div_cancel₀ _ Real.pi_pos.ne']
    have h1 : 1 + x = 2 * ‖u‖ / (‖u‖ + 1) := by simp only [x]; field_simp; ring
    have h2 : 1 - x = 2 / (‖u‖ + 1) := by simp only [x]; field_simp; ring
    rw [← Real.log_div (by rw [h1]; positivity) (by rw [h2]; positivity), h1, h2,
      show 2 * ‖u‖ / (‖u‖ + 1) / (2 / (‖u‖ + 1)) = ‖u‖ by field_simp, exp_add, ← ofReal_exp,
      Real.exp_log hn, norm_mul_exp_arg_mul_I]

end Canon.PlaneCurves

end
