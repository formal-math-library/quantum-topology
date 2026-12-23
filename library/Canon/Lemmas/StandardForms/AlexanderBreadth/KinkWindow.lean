/-
The window of Seifert's algorithm on the figure-eight curve, and the knot below it.
-/
import Canon.Diagram.Projection
import Canon.Knot.StateSurface
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Knot.KinkKnot
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The figure-eight curve under Seifert's algorithm

The diagram `t ↦ (sin t, sin t cos t)` has one crossing, run through upwards by both branches.
Its window is the curved square about the crossing with these branches for diagonals.  The knot
lies in the plane outside the window and below it inside, the over strand less deep.

## Main results

* `StandardForms.AlexanderBreadth.SeifertKink.window`, `SeifertKink.link`: the window, the knot.
* `StandardForms.AlexanderBreadth.SeifertKink.isProjectionOf`: the diagram is its projection.
-/

open scoped Manifold ContDiff
open Set Diagram
open Diagram.PlaneDiagram (lift square)

noncomputable section

namespace StandardForms.AlexanderBreadth.SeifertKink

/-- The window about the crossing, whose two diagonals are the two branches. -/
def window (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin (p.1 / 4), Real.sin (p.2 / 4) * Real.cos (p.2 / 4)]

/-- How deep the overcrossing strand hangs, as a function of the cosine of the parameter. -/
def depth (x : ℝ) : ℝ := -expNegInvGlue (x - Real.cos (1 / 4)) - 2 *
  expNegInvGlue (-x - Real.cos (1 / 4))

/-- The cosine of the half width of the window is positive. -/
theorem cos_quarter_pos : 0 < Real.cos (1 / 4) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

/-- Near the over and the under strand the depth is one bump and two bumps. -/
theorem depth_of_le {x : ℝ} (h : Real.cos (1 / 4) ≤ x) :
    depth x = -expNegInvGlue (x - Real.cos (1 / 4)) ∧
      depth (-x) = -(2 * expNegInvGlue (x - Real.cos (1 / 4))) := by
  have := cos_quarter_pos
  simp only [depth, neg_neg, expNegInvGlue.zero_of_nonpos (show -x - Real.cos (1 / 4) ≤ 0 by linarith)]
  constructor <;> ring

/-- Off the window the depth is zero. -/
theorem depth_eq_zero {x : ℝ} (h : |x| ≤ Real.cos (1 / 4)) : depth x = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp only [depth, expNegInvGlue.zero_of_nonpos (show x - Real.cos (1 / 4) ≤ 0 by linarith),
    expNegInvGlue.zero_of_nonpos (show -x - Real.cos (1 / 4) ≤ 0 by linarith)]
  ring

/-- The depth is smooth. -/
theorem contDiff_depth : ContDiff ℝ ∞ depth :=
  ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).neg).sub
    (contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.neg.sub contDiff_const)))

/-- The knot over the figure-eight curve. -/
def curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  lift (Example.kinkPlane 0 t) (depth (Real.cos t))

/-- The knot in coordinates. -/
theorem curve_apply (t : ℝ) :
    curve t = !₂[Real.sin t, Real.sin t * Real.cos t, depth (Real.cos t)] := by
  ext i
  fin_cases i <;> simp [curve, lift, Example.kinkPlane_apply, kinkCurve]

/-- The knot is smooth. -/
theorem contDiff_curve : ContDiff ℝ ∞ curve := by
  rw [funext curve_apply, contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using Real.contDiff_sin
  · simpa using Real.contDiff_sin.mul Real.contDiff_cos
  · exact contDiff_depth.comp Real.contDiff_cos

/-- The knot lies over the figure-eight curve. -/
theorem vertProj_curve (t : ℝ) : vertProj (curve t) = Example.kinkPlane 0 t := by
  ext i
  fin_cases i <;> simp [vertProj, curve, lift]

/-- The velocity of the knot vanishes nowhere. -/
theorem deriv_curve_ne_zero (t : ℝ) : deriv curve t ≠ 0 := by
  intro h
  have hd := ((contDiff_curve.differentiable (by simp)) t).hasDerivAt
  rw [h, Knot.hasDerivAt_euclidean_iff] at hd
  have h0 : Real.cos t = 0 := (Real.hasDerivAt_sin t).unique
    (by simpa [curve_apply] using hd 0)
  have h1 : Real.cos t * Real.cos t + Real.sin t * -Real.sin t = 0 :=
    ((Real.hasDerivAt_sin t).fun_mul (Real.hasDerivAt_cos t)).unique
      (by simpa [curve_apply] using hd 1)
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The over strand is higher than the under strand. -/
theorem depth_one_neg_one : depth (-1) < depth 1 := by
  have hC : Real.cos (1 / 4) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 1 / 4) le_rfl
      (by linarith [Real.pi_gt_three]) (by norm_num)
  obtain ⟨h1, h2⟩ := depth_of_le hC.le
  linarith [expNegInvGlue.pos_of_pos (sub_pos.2 hC)]

/-- The knot does not meet itself. -/
theorem curve_injective {s t : ℝ} (h : curve s = curve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rw [curve_apply, curve_apply] at h
  have h0 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s * Real.cos s = Real.sin t * Real.cos t :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : depth (Real.cos s) = depth (Real.cos t) := congrFun (congrArg WithLp.ofLp h) 2
  refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ h0
  by_cases hs : Real.sin s = 0
  · have := depth_one_neg_one
    rcases Real.sin_eq_zero_iff_cos_eq.1 hs with a | a <;>
      rcases Real.sin_eq_zero_iff_cos_eq.1 (h0 ▸ hs) with b | b <;> rw [a, b] at h2 ⊢ <;> linarith
  · rw [← h0] at h1
    exact mul_left_cancel₀ hs h1

/-- The knot, below the plane over the window. -/
def link : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => curve) (fun _ => contDiff_curve)
    (fun _ t => by simp [curve_apply]) (fun _ => deriv_curve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, curve_injective h⟩)

/-- The points of the knot. -/
theorem carrier_link : link.carrier = range curve := iUnion_const (ι := Fin 1) (range curve)

/-- The figure-eight diagram, with its over and under branch, is the projection of the knot. -/
theorem isProjectionOf : Example.kinkPlane.IsProjectionOf link := by
  refine ⟨fun i t => ?_, fun i j s t h hne => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact (vertProj_curve t).symm
  · rw [Example.kinkPlane_isOver_iff, show link j t = curve t from rfl,
      show link i s = curve s from rfl, curve_apply, curve_apply]
    obtain ⟨-, -, hc, hor⟩ := kinkCurve_double_point h
      fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    change Real.cos s = 1 ↔ depth (Real.cos t) < depth (Real.cos s)
    have := depth_one_neg_one
    rcases hor with h1 | h1
    · rw [show Real.cos t = -1 by linarith, h1]
      exact iff_of_true rfl (by linarith)
    · rw [show Real.cos t = 1 by linarith, h1]
      exact iff_of_false (by norm_num) (by linarith)

end StandardForms.AlexanderBreadth.SeifertKink
