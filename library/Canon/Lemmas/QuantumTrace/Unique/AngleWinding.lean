/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.SmoothAngle

/-!
# Smooth angles with a number of full turns

The transversal of a band over a curve of a diagram has a direction in the plane spanned by the
vertical and the quarter turn of the velocity of the curve.  Along a closed curve this direction
is a closed curve of the plane which avoids the origin; along an arc whose band is vertical near
its two ends it lies on the positive first axis near the ends.  In both cases the direction has
a smooth angle with a whole number of full turns.

## Main statements

* `Skein.exists_loopAngle`: a smooth curve of period `1` of the plane which avoids the origin
  has a smooth angle which increases by a whole number of full turns over a period.
* `Skein.exists_arcAngle`: a smooth curve of the plane which avoids the origin and lies on the
  positive first axis up to a time `δ` and from the time `1 - δ` on has a smooth angle which
  vanishes up to `δ` and is a whole number of full turns from `1 - δ` on.
-/

open scoped ContDiff
open Set

namespace Skein

/-- **The angle of a closed curve of directions.**  A smooth curve of period `1` of the plane
which avoids the origin has a smooth angle, which increases by a whole number of full turns over
a period. -/
theorem exists_loopAngle {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hne : ∀ τ, p τ ≠ 0 ∨ q τ ≠ 0) (hper : ∀ τ, p (τ + 1) = p τ ∧ q (τ + 1) = q τ) :
    ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧ (∀ τ, φ (τ + 1) = φ τ + k * (2 * Real.pi)) ∧
      ∀ τ, ∃ r : ℝ, 0 < r ∧ p τ = r * Real.cos (φ τ) ∧ q τ = r * Real.sin (φ τ) := by
  obtain ⟨θ, hθ, hpol⟩ := exists_contDiff_angle hp hq hne
  obtain ⟨k, hk⟩ := exists_int_angle_add_one hθ.continuous hpol hper
  exact ⟨θ, k, hθ, hk, hpol⟩

/-- **The angle of a curve of directions which is vertical near its ends.**  A smooth curve of
the plane which avoids the origin and lies on the positive first axis up to the time `δ` and
from the time `1 - δ` on has a smooth angle which vanishes up to `δ` and is a constant whole
number of full turns from `1 - δ` on. -/
theorem exists_arcAngle {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hne : ∀ τ, p τ ≠ 0 ∨ q τ ≠ 0) {δ : ℝ} (h0 : ∀ τ ≤ δ, 0 < p τ ∧ q τ = 0)
    (h1 : ∀ τ, 1 - δ ≤ τ → 0 < p τ ∧ q τ = 0) :
    ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧ (∀ τ ≤ δ, φ τ = 0) ∧
      (∀ τ, 1 - δ ≤ τ → φ τ = k * (2 * Real.pi)) ∧
      ∀ τ, ∃ r : ℝ, 0 < r ∧ p τ = r * Real.cos (φ τ) ∧ q τ = r * Real.sin (φ τ) := by
  obtain ⟨θ, hθ, hpol⟩ := exists_contDiff_angle hp hq hne
  -- the angle is a constant number of full turns on each of the two half lines
  obtain ⟨k₀, hk₀⟩ := exists_int_angle_eq_of_isPreconnected (I := Iic δ) isPreconnected_Iic
    hθ.continuous.continuousOn (fun τ _ => hpol τ) h0
  obtain ⟨k₁, hk₁⟩ := exists_int_angle_eq_of_isPreconnected (I := Ici (1 - δ)) isPreconnected_Ici
    hθ.continuous.continuousOn (fun τ _ => hpol τ) h1
  refine ⟨fun τ => θ τ - k₀ * (2 * Real.pi), k₁ - k₀, hθ.sub contDiff_const, fun τ hτ => ?_,
    fun τ hτ => ?_, fun τ => ?_⟩
  · show θ τ - k₀ * (2 * Real.pi) = 0
    rw [hk₀ τ hτ, sub_self]
  · show θ τ - k₀ * (2 * Real.pi) = ((k₁ - k₀ : ℤ) : ℝ) * (2 * Real.pi)
    rw [hk₁ τ hτ]
    push_cast
    ring
  · obtain ⟨r, hr, hpr, hqr⟩ := hpol τ
    refine ⟨r, hr, ?_, ?_⟩
    · show p τ = r * Real.cos (θ τ - k₀ * (2 * Real.pi))
      rw [Real.cos_sub_int_mul_two_pi]
      exact hpr
    · show q τ = r * Real.sin (θ τ - k₀ * (2 * Real.pi))
      rw [Real.sin_sub_int_mul_two_pi]
      exact hqr

end Skein
