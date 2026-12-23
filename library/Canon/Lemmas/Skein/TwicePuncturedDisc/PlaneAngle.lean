/-
The angle of a plane curve about the origin.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The angle of a plane curve

## Main results

* `Skein.TwicePuncturedDisc.exists_angle`: the angle function of a plane curve avoiding the
  origin.
-/

open scoped Manifold ContDiff Topology
open Real Set MeasureTheory

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- **The angle function of a plane curve.**  A smooth plane curve `(X, Y)` which avoids the
origin has a smooth angle function `φ`: the point of parameter `t` is
`(ρ cos (φ t), ρ sin (φ t))` with `ρ = √(X² + Y²)`, and the derivative of `φ` is the angular
velocity `(X Y' - Y X') / (X² + Y²)`. -/
theorem exists_angle {X Y : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hN : ∀ t, 0 < X t ^ 2 + Y t ^ 2) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ t, HasDerivAt φ ((X t * deriv Y t - Y t * deriv X t) / (X t ^ 2 + Y t ^ 2)) t) ∧
      ∀ t, X t = √(X t ^ 2 + Y t ^ 2) * cos (φ t) ∧ Y t = √(X t ^ 2 + Y t ^ 2) * sin (φ t) := by
  have hX' : ContDiff ℝ ∞ (deriv X) := (contDiff_infty_iff_deriv.1 hX).2
  have hY' : ContDiff ℝ ∞ (deriv Y) := (contDiff_infty_iff_deriv.1 hY).2
  have hdX : ∀ t, HasDerivAt X (deriv X t) t := fun t =>
    ((contDiff_infty_iff_deriv.1 hX).1 t).hasDerivAt
  have hdY : ∀ t, HasDerivAt Y (deriv Y t) t := fun t =>
    ((contDiff_infty_iff_deriv.1 hY).1 t).hasDerivAt
  set w : ℝ → ℝ := fun t => (X t * deriv Y t - Y t * deriv X t) / (X t ^ 2 + Y t ^ 2) with hw
  have hws : ContDiff ℝ ∞ w :=
    ((hX.mul hY').sub (hY.mul hX')).div ((hX.pow 2).add (hY.pow 2)) fun t => (hN t).ne'
  have hwc : Continuous w := hws.continuous
  -- the initial angle
  have hρ0 : 0 < √(X 0 ^ 2 + Y 0 ^ 2) := Real.sqrt_pos.2 (hN 0)
  have hsq0 : √(X 0 ^ 2 + Y 0 ^ 2) ^ 2 = X 0 ^ 2 + Y 0 ^ 2 := Real.sq_sqrt (hN 0).le
  obtain ⟨τ, hτc, hτs⟩ := exists_cos_eq_sin_eq
    (a := X 0 / √(X 0 ^ 2 + Y 0 ^ 2)) (b := Y 0 / √(X 0 ^ 2 + Y 0 ^ 2)) (by
      rw [div_pow, div_pow, ← add_div, hsq0, div_self (hN 0).ne'])
  set φ : ℝ → ℝ := fun t => 2 * π * τ + ∫ s in (0 : ℝ)..t, w s with hφ
  have hφd : ∀ t, HasDerivAt φ (w t) t := fun t =>
    ((intervalIntegral.integral_hasStrictDerivAt_right (hwc.intervalIntegrable 0 t)
      (hwc.stronglyMeasurableAtFilter volume (𝓝 t)) hwc.continuousAt).hasDerivAt).const_add _
  have hφs : ContDiff ℝ ∞ φ := by
    refine contDiff_infty_iff_deriv.2 ⟨fun t => (hφd t).differentiableAt, ?_⟩
    have e : deriv φ = w := funext fun t => (hφd t).deriv
    rw [e]
    exact hws
  have hφ0 : φ 0 = 2 * π * τ := by simp [hφ]
  refine ⟨φ, hφs, hφd, ?_⟩
  -- the cross product with the direction of the angle vanishes
  have hN' : ∀ t, X t * X t + Y t * Y t ≠ 0 := fun t => by
    have := hN t
    rw [sq, sq] at this
    exact this.ne'
  have hBd : ∀ t, HasDerivAt (fun t => (X t * sin (φ t) - Y t * cos (φ t)) *
      (X t * sin (φ t) - Y t * cos (φ t)) / (X t * X t + Y t * Y t)) 0 t := by
    intro t
    have h1 := ((hdX t).mul (hφd t).sin).sub ((hdY t).mul (hφd t).cos)
    have h2 := ((hdX t).mul (hdX t)).add ((hdY t).mul (hdY t))
    have h3 : HasDerivAt (fun t => (X t * sin (φ t) - Y t * cos (φ t)) *
        (X t * sin (φ t) - Y t * cos (φ t)) / (X t * X t + Y t * Y t))
        ((((deriv X t * sin (φ t) + X t * (cos (φ t) * w t) -
              (deriv Y t * cos (φ t) + Y t * (-sin (φ t) * w t))) *
            (X t * sin (φ t) - Y t * cos (φ t)) +
          (X t * sin (φ t) - Y t * cos (φ t)) *
            (deriv X t * sin (φ t) + X t * (cos (φ t) * w t) -
              (deriv Y t * cos (φ t) + Y t * (-sin (φ t) * w t)))) *
          (X t * X t + Y t * Y t) -
            (X t * sin (φ t) - Y t * cos (φ t)) * (X t * sin (φ t) - Y t * cos (φ t)) *
              (deriv X t * X t + X t * deriv X t + (deriv Y t * Y t + Y t * deriv Y t))) /
          (X t * X t + Y t * Y t) ^ 2) t :=
      (h1.mul h1).div h2 (hN' t)
    have e : ((((deriv X t * sin (φ t) + X t * (cos (φ t) * w t) -
              (deriv Y t * cos (φ t) + Y t * (-sin (φ t) * w t))) *
            (X t * sin (φ t) - Y t * cos (φ t)) +
          (X t * sin (φ t) - Y t * cos (φ t)) *
            (deriv X t * sin (φ t) + X t * (cos (φ t) * w t) -
              (deriv Y t * cos (φ t) + Y t * (-sin (φ t) * w t)))) *
          (X t * X t + Y t * Y t) -
            (X t * sin (φ t) - Y t * cos (φ t)) * (X t * sin (φ t) - Y t * cos (φ t)) *
              (deriv X t * X t + X t * deriv X t + (deriv Y t * Y t + Y t * deriv Y t))) /
          (X t * X t + Y t * Y t) ^ 2) = 0 := by
      have hNt := (hN t).ne'
      have hNt' := hN' t
      simp only [hw]
      field_simp
      ring
    rw [e] at h3
    exact h3
  have hB : ∀ t, X t * sin (φ t) - Y t * cos (φ t) = 0 := by
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun t => (hBd t).differentiableAt)
      (fun t => (hBd t).deriv) t 0
    have h0 : X 0 * sin (φ 0) - Y 0 * cos (φ 0) = 0 := by
      rw [hφ0, hτc, hτs]
      ring
    rw [h0, mul_zero, zero_div, div_eq_zero_iff] at hconst
    exact mul_self_eq_zero.1 (hconst.resolve_right (hN' t))
  -- the scalar product with the direction of the angle is positive
  have hAsq : ∀ t, (X t * cos (φ t) + Y t * sin (φ t)) ^ 2 = X t ^ 2 + Y t ^ 2 := by
    intro t
    have h1 := hB t
    have h2 := sin_sq_add_cos_sq (φ t)
    have h3 : (X t * cos (φ t) + Y t * sin (φ t)) ^ 2 +
        (X t * sin (φ t) - Y t * cos (φ t)) ^ 2 = (X t ^ 2 + Y t ^ 2) *
          (sin (φ t) ^ 2 + cos (φ t) ^ 2) := by ring
    rw [h1, h2] at h3
    linarith
  have hAc : Continuous fun t => X t * cos (φ t) + Y t * sin (φ t) :=
    (hX.continuous.mul (continuous_cos.comp hφs.continuous)).add
      (hY.continuous.mul (continuous_sin.comp hφs.continuous))
  have hA0 : 0 < X 0 * cos (φ 0) + Y 0 * sin (φ 0) := by
    rw [hφ0, hτc, hτs]
    have : X 0 * (X 0 / √(X 0 ^ 2 + Y 0 ^ 2)) + Y 0 * (Y 0 / √(X 0 ^ 2 + Y 0 ^ 2)) =
        (X 0 ^ 2 + Y 0 ^ 2) / √(X 0 ^ 2 + Y 0 ^ 2) := by ring
    rw [this]
    exact div_pos (hN 0) hρ0
  have hA : ∀ t, 0 < X t * cos (φ t) + Y t * sin (φ t) := by
    intro t
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := t) (b := 0) hAc.continuousOn
      (show (0 : ℝ) ∈ uIcc (X t * cos (φ t) + Y t * sin (φ t))
        (X 0 * cos (φ 0) + Y 0 * sin (φ 0)) from mem_uIcc.2 (Or.inl ⟨hcon, hA0.le⟩))
    have hs' : X s * cos (φ s) + Y s * sin (φ s) = 0 := hs
    have h1 := hAsq s
    rw [hs'] at h1
    have h2 := hN s
    norm_num at h1
    linarith
  intro t
  have hsqrt : √(X t ^ 2 + Y t ^ 2) = X t * cos (φ t) + Y t * sin (φ t) := by
    rw [← hAsq t]
    exact Real.sqrt_sq (hA t).le
  have h1 := hB t
  have h2 := sin_sq_add_cos_sq (φ t)
  rw [hsqrt]
  constructor
  · linear_combination (-(X t)) * h2 + sin (φ t) * h1
  · linear_combination (-(Y t)) * h2 - cos (φ t) * h1

end Skein.TwicePuncturedDisc
