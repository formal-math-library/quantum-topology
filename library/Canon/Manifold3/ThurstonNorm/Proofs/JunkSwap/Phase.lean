/-
The phase of a map to the circle.
-/
import Canon.Lemmas.CircleFibration.PeriodicLift
import Canon.Other.Proofs.Lemmas.Analysis.Turn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The phase of a map to the circle

The phase is the argument in full turns, in `(-1/2, 1/2]`.  Its absolute value is continuous, it
is smooth off the value `-1/2`, and it moves at the angular speed divided by `2 π`.

## Main definitions

* `Circle.phase`

## Main results

* `Circle.continuous_abs_phase`, `Circle.contMDiffAt_phase`
* `Circle.angularSpeed_of_eventuallyEq_exp`, `Circle.realDifferential_phase`
-/

open scoped Topology Manifold ContDiff Real
open Filter Set

noncomputable section

namespace Circle

/-- The argument of a map to the circle in full turns. -/
def phase {X : Type*} (f : X → Circle) (x : X) : ℝ := Canon.turn (f x : ℂ)

variable {X : Type*} {f : X → Circle} {x : X}

/-- The exponential of the phase is the value of the map. -/
theorem exp_phase (f : X → Circle) (x : X) : Circle.exp (2 * π * phase f x) = f x :=
  Circle.coe_injective (Canon.exp_turn (norm_coe _))

/-- The phase lies in `(-1/2, 1/2]`. -/
theorem phase_mem_Ioc (f : X → Circle) (x : X) : phase f x ∈ Ioc (-1 / 2 : ℝ) (1 / 2) :=
  Canon.turn_mem_Ioc _

/-- The phase has absolute value at most one half. -/
theorem abs_phase_le (f : X → Circle) (x : X) : |phase f x| ≤ 1 / 2 :=
  abs_le.2 ⟨by linarith [(phase_mem_Ioc f x).1], (phase_mem_Ioc f x).2⟩

/-- A number of absolute value less than one half with the same exponential is the phase. -/
theorem phase_eq_of_exp {θ : ℝ} (hθ : |θ| < 1 / 2) (h : Circle.exp (2 * π * θ) = f x) :
    phase f x = θ :=
  Canon.turn_eq_of_abs_lt (coe_ne_zero _) hθ (by rw [norm_coe, Complex.ofReal_one, one_mul, h])

/-- The phase vanishes exactly where the map is one. -/
theorem phase_eq_zero_iff : phase f x = 0 ↔ f x = 1 := by
  refine ⟨fun h => ?_, fun h => phase_eq_of_exp (by norm_num) (by simp [h])⟩
  rw [← exp_phase f x, h, mul_zero, Circle.exp_zero]

/-- The sign of the phase is that of the imaginary part. -/
theorem im_pos_iff (h : |phase f x| < 1 / 2) : 0 < (f x : ℂ).im ↔ 0 < phase f x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [← exp_phase f x, coe_exp, Complex.exp_ofReal_mul_I_im]
  refine ⟨fun hs => ?_, fun hp => Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])⟩
  by_contra hc
  refine hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
  · nlinarith [Real.pi_pos, not_lt.1 hc]
  · nlinarith [Real.pi_pos]

/-- The absolute value of the phase is the arccosine of the real part, in full turns. -/
theorem abs_phase_eq_arccos (f : X → Circle) (x : X) :
    |phase f x| = Real.arccos (f x : ℂ).re / (2 * π) := by
  conv_rhs => rw [← exp_phase f x, coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs]
  rw [Real.arccos_cos (abs_nonneg _), abs_mul, abs_of_pos Real.two_pi_pos,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [abs_phase_le f x, Real.pi_pos]

/-- The absolute value of the phase is continuous. -/
theorem continuous_abs_phase [TopologicalSpace X] (hf : Continuous f) :
    Continuous fun x => |phase f x| := by
  simp only [abs_phase_eq_arccos]
  exact (Real.continuous_arccos.comp
    (Complex.continuous_re.comp (continuous_subtype_val.comp hf))).div_const _

/-- Off the phase `1/2` the value is off the negative real axis. -/
theorem coe_mem_slitPlane_of_abs_phase (h : |phase f x| < 1 / 2) :
    (f x : ℂ) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun harg => ?_, coe_ne_zero _⟩
  rw [phase, Canon.turn, harg, show π / (2 * π) = 1 / 2 by field_simp] at h
  norm_num at h

/-- The phase is continuous where it is not one half in absolute value. -/
theorem continuousAt_phase [TopologicalSpace X] (hf : Continuous f) (h : |phase f x| < 1 / 2) :
    ContinuousAt (phase f) x :=
  ContinuousAt.comp (f := fun y => (f y : ℂ))
    (Canon.contDiffAt_turn (coe_mem_slitPlane_of_abs_phase h)).continuousAt
    (continuous_subtype_val.comp hf).continuousAt

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {g : M → Circle} {n : WithTop ℕ∞}

/-- The phase is smooth where it is not one half in absolute value. -/
theorem contMDiffAt_phase (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) {x : M}
    (h : |phase g x| < 1 / 2) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (phase g) x :=
  ContDiffAt.comp_contMDiffAt (f := fun y => (g y : ℂ))
    (Canon.contDiffAt_turn (coe_mem_slitPlane_of_abs_phase h)) (hg x)

/-- A map that is near a point the exponential of a real function turns at the speed of the
function there. -/
theorem angularSpeed_of_eventuallyEq_exp {θ : M → ℝ} {x : M}
    (hθ : MDifferentiableAt I 𝓘(ℝ, ℝ) θ x) (h : g =ᶠ[𝓝 x] fun y => Circle.exp (θ y)) (v : E) :
    angularSpeed I g x v = realDifferential I θ x v := by
  have hd := hθ.hasMFDerivAt
  have h1 := ((Real.hasDerivAt_cos (θ x)).hasFDerivAt.hasMFDerivAt.comp x hd).mfderiv
  have h2 := ((Real.hasDerivAt_sin (θ x)).hasFDerivAt.hasMFDerivAt.comp x hd).mfderiv
  have e1 : (fun y => (g y : ℂ).re) =ᶠ[𝓝 x] Real.cos ∘ θ := h.mono fun y hy => by
    simp only [hy, coe_exp, Complex.exp_ofReal_mul_I_re, Function.comp_apply]
  have e2 : (fun y => (g y : ℂ).im) =ᶠ[𝓝 x] Real.sin ∘ θ := h.mono fun y hy => by
    simp only [hy, coe_exp, Complex.exp_ofReal_mul_I_im, Function.comp_apply]
  have e1x := e1.self_of_nhds
  have e2x := e2.self_of_nhds
  simp only [Function.comp_apply] at e1x e2x
  simp only [angularSpeed, realDifferential]
  rw [e1.mfderiv_eq, e2.mfderiv_eq, h1, h2, e1x, e2x]
  show Real.cos (θ x) * ((show ℝ from mfderiv I 𝓘(ℝ, ℝ) θ x v) * Real.cos (θ x)) -
    Real.sin (θ x) * ((show ℝ from mfderiv I 𝓘(ℝ, ℝ) θ x v) * -Real.sin (θ x)) =
      (show ℝ from mfderiv I 𝓘(ℝ, ℝ) θ x v)
  linear_combination (show ℝ from mfderiv I 𝓘(ℝ, ℝ) θ x v) * Real.cos_sq_add_sin_sq (θ x)

/-- The phase moves at the angular speed in full turns. -/
theorem realDifferential_phase (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) {x : M}
    (h : |phase g x| < 1 / 2) (v : E) :
    realDifferential I (phase g) x v = angularSpeed I g x v / (2 * π) := by
  have hd := (contMDiffAt_phase hg h).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => 2 * π * phase g y) x := hd.const_smul (2 * π)
  rw [angularSpeed_of_eventuallyEq_exp hd' (Eventually.of_forall fun y => (exp_phase g y).symm)]
  have hsm : realDifferential I (fun y => 2 * π * phase g y) x v =
      2 * π * realDifferential I (phase g) x v :=
    DFunLike.congr_fun (hd.hasMFDerivAt.const_smul (2 * π)).mfderiv v
  rw [hsm, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- The angular speed is linear in the vector. -/
theorem angularSpeed_add (g : M → Circle) (x : M) (v w : E) :
    angularSpeed I g x (v + w) = angularSpeed I g x v + angularSpeed I g x w := by
  have h : ∀ L : E →L[ℝ] ℝ, L (v + w) = L v + L w := fun L => L.map_add v w
  simp only [angularSpeed, h]
  ring

end Manifold

end Circle
