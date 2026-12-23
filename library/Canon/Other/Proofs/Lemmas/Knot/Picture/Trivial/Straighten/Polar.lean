import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Motion
import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.Count
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar coordinates in the plane cut along a ray

A point of the plane off the ray of angle `α` from a centre has one angle in `(α, α + 2π)`, which
depends smoothly on it.

## Main definitions

* `Canon.rayAngle`: that angle;
* `Canon.IsOffRay`: being off the ray.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

variable {c : ℝ × ℝ} {R R' θ θ' α : ℝ} {P : ℝ × ℝ}

theorem sqDist_circlePlanePoint (c : ℝ × ℝ) (R θ : ℝ) :
    ((circlePlanePoint c R θ).1 - c.1) ^ 2 + ((circlePlanePoint c R θ).2 - c.2) ^ 2 = R ^ 2 := by
  simp only [circlePlanePoint, add_sub_cancel_left]
  linear_combination R ^ 2 * cos_sq_add_sin_sq θ

/-- Polar coordinates with angles less than a full turn apart are unique. -/
theorem circlePlanePoint_inj (hR : 0 < R) (hR' : 0 < R')
    (h : circlePlanePoint c R θ = circlePlanePoint c R' θ') (hlt : |θ - θ'| < 2 * π) :
    R = R' ∧ θ = θ' := by
  have hsq := sqDist_circlePlanePoint c R θ
  rw [h, sqDist_circlePlanePoint] at hsq
  obtain rfl : R = R' := ((pow_left_inj₀ hR'.le hR.le two_ne_zero).1 hsq).symm
  simp only [circlePlanePoint, Prod.mk.injEq, add_right_inj, mul_right_inj' hR.ne'] at h
  refine ⟨rfl, ?_⟩
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj h.1 h.2 : (θ : Real.Angle) = (θ' : Real.Angle))
  have hπ := Real.pi_pos
  rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hlt
  have : |(k : ℝ)| < 1 := by nlinarith
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hk0, Int.cast_zero, mul_zero] at hk
  linarith

/-- The velocity in polar coordinates. -/
theorem hasDerivAt_circlePlanePoint {R Θ : ℝ → ℝ} {R₁ Θ₁ s : ℝ} (hR : HasDerivAt R R₁ s)
    (hΘ : HasDerivAt Θ Θ₁ s) :
    HasDerivAt (fun u => circlePlanePoint c (R u) (Θ u))
      (R₁ * cos (Θ s) - R s * Θ₁ * sin (Θ s), R₁ * sin (Θ s) + R s * Θ₁ * cos (Θ s)) s := by
  refine ((hR.mul hΘ.cos).const_add c.1).prodMk ((hR.mul hΘ.sin).const_add c.2) |>.congr_deriv ?_
  ext <;> simp <;> ring

theorem contDiff_circlePlanePoint (c : ℝ × ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => circlePlanePoint c x.1 x.2 := by
  unfold circlePlanePoint
  fun_prop

/-- Two velocities at one point cross as the velocities of the coordinates do, times the radius. -/
theorem planeCross_radial (R θ x y x' y' : ℝ) :
    Link.planeCross (x * cos θ - R * y * sin θ, x * sin θ + R * y * cos θ)
      (x' * cos θ - R * y' * sin θ, x' * sin θ + R * y' * cos θ) = R * (x * y' - x' * y) := by
  simp only [Link.planeCross]
  linear_combination R * (x * y' - x' * y) * cos_sq_add_sin_sq θ

/-- A point minus the centre, turned so that the ray of angle `α` points along the negative
reals. -/
def rayTurn (c : ℝ × ℝ) (α : ℝ) (P : ℝ × ℝ) : ℂ :=
  ⟨-((P.1 - c.1) * cos α + (P.2 - c.2) * sin α), (P.1 - c.1) * sin α - (P.2 - c.2) * cos α⟩

/-- The point is not on the closed ray of angle `α` from the centre. -/
def IsOffRay (c : ℝ × ℝ) (α : ℝ) (P : ℝ × ℝ) : Prop :=
  rayTurn c α P ∈ Complex.slitPlane

/-- The angle in `(α, α + 2π)` of a point off the ray. -/
def rayAngle (c : ℝ × ℝ) (α : ℝ) (P : ℝ × ℝ) : ℝ :=
  α + π + Complex.arg (rayTurn c α P)

theorem continuous_rayTurn (c : ℝ × ℝ) (α : ℝ) : Continuous (rayTurn c α) := by
  have h : rayTurn c α = fun P => (-((P.1 - c.1) * cos α + (P.2 - c.2) * sin α) : ℝ) +
      ((P.1 - c.1) * sin α - (P.2 - c.2) * cos α : ℝ) * Complex.I := by
    funext P; apply Complex.ext <;> simp [rayTurn, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [h]; fun_prop

theorem contDiff_rayTurn (c : ℝ × ℝ) (α : ℝ) : ContDiff ℝ ∞ (rayTurn c α) := by
  have h : rayTurn c α = fun P => Complex.ofRealCLM (-((P.1 - c.1) * cos α + (P.2 - c.2) * sin α)) +
      Complex.ofRealCLM ((P.1 - c.1) * sin α - (P.2 - c.2) * cos α) * Complex.I := by
    funext P; apply Complex.ext <;> simp [rayTurn, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp (by fun_prop)).add
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop)).mul contDiff_const)

theorem isOpen_isOffRay (c : ℝ × ℝ) (α : ℝ) : IsOpen {P | IsOffRay c α P} :=
  Complex.isOpen_slitPlane.preimage (continuous_rayTurn c α)

theorem IsOffRay.contDiffAt (h : IsOffRay c α P) : ContDiffAt ℝ ∞ (rayAngle c α) P := by
  have hlog : ContDiffAt ℝ ∞ Complex.log (rayTurn c α P) :=
    (Complex.contDiffAt_log h).restrict_scalars ℝ
  have := (Complex.imCLM.contDiff.contDiffAt.comp _ hlog).comp P (contDiff_rayTurn c α).contDiffAt
  refine ((contDiffAt_const (c := α + π)).add this).congr_of_eventuallyEq (Eventually.of_forall
      fun Q => ?_)
  simp [rayAngle, Complex.log_im]

theorem IsOffRay.rayAngle_mem (h : IsOffRay c α P) :
    rayAngle c α P ∈ Ioo α (α + 2 * π) := by
  have h1 := Complex.neg_pi_lt_arg (rayTurn c α P)
  have h2 := (Complex.arg_le_pi (rayTurn c α P)).lt_of_ne (Complex.slitPlane_arg_ne_pi h)
  constructor <;> simp only [rayAngle] <;> linarith

theorem circlePlanePoint_rayAngle (c : ℝ × ℝ) (α : ℝ) (P : ℝ × ℝ) :
    circlePlanePoint c (√((P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2)) (rayAngle c α P) = P := by
  set z := rayTurn c α P with hz
  have hn : ‖z‖ = √((P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [hz, rayTurn]
    linear_combination ((P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2) * cos_sq_add_sin_sq α
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [hn] at hc hs
  simp only [hz, rayTurn] at hc hs
  have key := cos_sq_add_sin_sq α
  simp only [circlePlanePoint, rayAngle, ← hz, cos_add, sin_add, cos_pi, sin_pi]
  ext
  · simp only [hz, rayTurn] at *
    linear_combination (-cos α) * hc + sin α * hs + (P.1 - c.1) * key
  · simp only [hz, rayTurn] at *
    linear_combination (-sin α) * hc - cos α * hs + (P.2 - c.2) * key

/-- A point given in polar coordinates by an angle in `(α, α + 2π)` is off the ray and has that
angle. -/
theorem rayAngle_circlePlanePoint (hR : 0 < R) (hθ : θ ∈ Ioo α (α + 2 * π)) :
    IsOffRay c α (circlePlanePoint c R θ) ∧ rayAngle c α (circlePlanePoint c R θ) = θ := by
  have hc : cos (θ - α - π) = -(cos θ * cos α + sin θ * sin α) := by
    rw [cos_sub, cos_pi, sin_pi, cos_sub]; ring
  have hs : sin (θ - α - π) = -(sin θ * cos α - cos θ * sin α) := by
    rw [sin_sub, cos_pi, sin_pi, sin_sub]; ring
  have e : rayTurn c α (circlePlanePoint c R θ) =
      (R : ℂ) * (Complex.cos ↑(θ - α - π) + Complex.sin ↑(θ - α - π) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    apply Complex.ext <;> simp [rayTurn, circlePlanePoint, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;> ring
  have harg : Complex.arg (rayTurn c α (circlePlanePoint c R θ)) = θ - α - π := by
    rw [e]
    exact Complex.arg_mul_cos_add_sin_mul_I hR ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨by rw [harg]; linarith [hθ.2], fun h0 => ?_⟩,
    by rw [rayAngle, harg]; ring⟩
  have := congrArg (fun w : ℂ => ‖w‖) h0
  rw [e, norm_mul, Complex.norm_real, Complex.norm_cos_add_sin_mul_I, mul_one, norm_zero,
    norm_eq_zero] at this
  exact hR.ne' this

end Canon

end
