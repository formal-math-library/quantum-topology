/-
Twists of the plane about a centre with a prescribed angle at every distance.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Twists of the plane

A twist turns every circle about its centre by an angle that depends smoothly on the square of
the radius.  The angles used for arcs are ramps: flat up to one end and of nonzero slope at the
other, so that a twisted segment leaves that end in another direction.

## Main definitions

* `ShortProofs.TuraevViroExtended.planeTwist c f`: the twist about `c` by the angles `f`.
* `ShortProofs.TuraevViroExtended.ramp a b`: the ramp from `0` at `a` to `1` at `b`.
-/

open scoped ContDiff Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The twist about `c`: the circle of square radius `t` is turned by the angle `f t`. -/
def planeTwist (c : ℂ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  c + Complex.exp ((f (‖z - c‖ ^ 2) : ℝ) * Complex.I) * (z - c)

/-- A twist keeps the distance to its centre. -/
theorem norm_planeTwist_sub (c : ℂ) (f : ℝ → ℝ) (z : ℂ) : ‖planeTwist c f z - c‖ = ‖z - c‖ := by
  rw [planeTwist, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A twist turns a point by the value of the angle at its distance. -/
theorem planeTwist_of_eq {c : ℂ} {f : ℝ → ℝ} {z : ℂ} {θ : ℝ} (h : f (‖z - c‖ ^ 2) = θ) :
    planeTwist c f z = c + Complex.exp ((θ : ℂ) * Complex.I) * (z - c) := by
  rw [planeTwist, h]

/-- A point at a distance with angle zero stays. -/
theorem planeTwist_of_eq_zero {c : ℂ} {f : ℝ → ℝ} {z : ℂ} (h : f (‖z - c‖ ^ 2) = 0) :
    planeTwist c f z = z := by
  simp [planeTwist_of_eq h]

/-- The twist by the opposite angles is the inverse. -/
theorem planeTwist_neg (c : ℂ) (f : ℝ → ℝ) (z : ℂ) :
    planeTwist c (-f) (planeTwist c f z) = z := by
  rw [planeTwist_of_eq (f := -f) (θ := -f (‖z - c‖ ^ 2))
    (by rw [norm_planeTwist_sub]; rfl), planeTwist, add_sub_cancel_left, ← mul_assoc,
    ← Complex.exp_add]
  simp

/-- A twist is a twist by the opposite of the opposite angles. -/
theorem planeTwist_neg' (c : ℂ) (f : ℝ → ℝ) (z : ℂ) :
    planeTwist c f (planeTwist c (-f) z) = z := by
  simpa using planeTwist_neg c (-f) z

/-- A family of twists by multiples of one angle is smooth in the factor and the point. -/
theorem contDiff_planeTwist_smul (c : ℂ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => planeTwist c (p.1 • f) p.2 := by
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 - c := contDiff_snd.sub contDiff_const
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.1 * f (‖p.2 - c‖ ^ 2) :=
    contDiff_fst.mul (hf.comp ((contDiff_norm_sq ℝ).comp h2))
  exact contDiff_const.add
    ((Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const)).mul h2)

/-- The ramp from `0` at `a` to `1` at `b`, flat up to `a` and of slope `1 / (b - a)` at `b`. -/
def ramp (a b t : ℝ) : ℝ :=
  (t - a) / (b - a) * Real.smoothTransition ((t - a) / (b - a))

/-- A ramp is smooth. -/
theorem contDiff_ramp (a b : ℝ) : ContDiff ℝ ∞ (ramp a b) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (t - a) / (b - a) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact h.mul (Real.smoothTransition.contDiff.comp h)

/-- A ramp is zero before its first end. -/
theorem ramp_of_nonpos {a b t : ℝ} (h : (t - a) / (b - a) ≤ 0) : ramp a b t = 0 := by
  rw [ramp, Real.smoothTransition.zero_of_nonpos h, mul_zero]

/-- A ramp is `1` at its second end. -/
theorem ramp_right {a b : ℝ} (h : a ≠ b) : ramp a b b = 1 := by
  rw [ramp, div_self (sub_ne_zero.2 h.symm), Real.smoothTransition.one_of_one_le le_rfl, one_mul]

/-- Between its ends a ramp is positive, below `1` and below the linear ramp. -/
theorem ramp_mem {a b t : ℝ} (h0 : 0 < (t - a) / (b - a)) :
    0 < ramp a b t ∧ ramp a b t ≤ (t - a) / (b - a) :=
  ⟨mul_pos h0 (Real.smoothTransition.pos_of_pos h0),
    mul_le_of_le_one_right h0.le (Real.smoothTransition.le_one _)⟩

/-- Up to its second end a ramp is at least zero and at most the linear ramp, cut off at zero. -/
theorem ramp_le {a b t : ℝ} : 0 ≤ ramp a b t ∧ ramp a b t ≤ max 0 ((t - a) / (b - a)) := by
  rcases le_or_gt ((t - a) / (b - a)) 0 with h | h
  · rw [ramp_of_nonpos h]
    exact ⟨le_rfl, le_max_left _ _⟩
  · exact ⟨(ramp_mem h).1.le, (ramp_mem h).2.trans (le_max_right _ _)⟩

/-- The slope of a ramp at its second end. -/
theorem hasDerivAt_ramp {a b : ℝ} (h : a ≠ b) : HasDerivAt (ramp a b) (b - a)⁻¹ b := by
  have h1 : HasDerivAt Real.smoothTransition 0 1 := by
    have hd : DifferentiableAt ℝ Real.smoothTransition 1 :=
      (Real.smoothTransition.contDiff (n := 1)).contDiffAt.differentiableAt one_ne_zero
    have hmax : IsLocalMax Real.smoothTransition 1 := Filter.Eventually.of_forall fun x =>
      (Real.smoothTransition.le_one x).trans_eq
        (Real.smoothTransition.one_of_one_le (le_refl (1 : ℝ))).symm
    exact hmax.deriv_eq_zero ▸ hd.hasDerivAt
  have hx : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (b - a)⁻¹ b := by
    simpa using ((hasDerivAt_id b).sub_const a).div_const (b - a)
  have e : (b - a) / (b - a) = 1 := div_self (sub_ne_zero.2 h.symm)
  have := hx.mul (HasDerivAt.comp b (e.symm ▸ h1) hx)
  simp only [Function.comp_apply, e, zero_mul, mul_zero, add_zero,
    Real.smoothTransition.one_of_one_le le_rfl, mul_one] at this
  exact this

end ShortProofs.TuraevViroExtended
