/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBand

/-!
# The two angles of one step: a full turn in a window

One step of the reduction of the angle bands over a diagram to vertical bands trades one full
turn of the band of a component for a curl of its curve, inside a short window of the component.
This file provides the two angles of the component between which the step takes place: an angle
`φ₁` with the given number `K` of full turns which along the window is the ramp
`ε * Skein.twistRamp`, and an angle `φ₂` with `K - ε` full turns which vanishes along the
window; away from the inner part of the window the two differ by a multiple of `2π`, so that
their bands agree there.

## Main statements

* `Skein.exists_contDiff_stair`: a smooth function which is `0` to the left of a window shorter
  than `1` and a constant `c` to its right is continued to a smooth function which increases by
  `c` over every period `1`.
* `Skein.exists_loopAngle_window`: the two angles for a closed curve.
* `Skein.exists_arcAngle_window`: the two angles for an arc.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Skein

/-- The ramp is smooth. -/
theorem contDiff_twistRamp : ContDiff ℝ ∞ twistRamp :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The ramp vanishes up to `-2`. -/
theorem twistRamp_of_le {x : ℝ} (h : x ≤ -2) : twistRamp x = 0 := by
  rw [twistRamp, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The ramp is the full turn from `2` on. -/
theorem twistRamp_of_ge {x : ℝ} (h : 2 ≤ x) : twistRamp x = 2 * Real.pi := by
  rw [twistRamp, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- **A smooth staircase.**  A smooth function which is `0` to the left of a window shorter than
`1` and the constant `c` to its right is continued to a smooth function which increases by `c`
over every period `1`: the continuation is `c z + θ₀ (s - z)` wherever the translate `s - z` by
the integer `z` lies at distance less than `1 - r` from the centre `s₀` of the window. -/
theorem exists_contDiff_stair {θ₀ : ℝ → ℝ} (hθ₀ : ContDiff ℝ ∞ θ₀) {s₀ r c : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1 / 2) (h0 : ∀ s, s ≤ s₀ - r → θ₀ s = 0) (h1 : ∀ s, s₀ + r ≤ s → θ₀ s = c) :
    ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧ (∀ s, Θ (s + 1) = Θ s + c) ∧
      ∀ (s : ℝ) (z : ℤ), |s - z - s₀| < 1 - r → Θ s = c * z + θ₀ (s - z) := by
  have key : ∀ (s : ℝ) (z : ℤ), |s - z - s₀| < 1 - r →
      c * round (s - s₀) + θ₀ (s - round (s - s₀)) = c * z + θ₀ (s - z) := by
    intro s z hz
    have hk := abs_sub_round (s - s₀)
    generalize round (s - s₀) = k at hk ⊢
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
    obtain ⟨hk1, hk2⟩ := abs_le.1 hk
    rcases lt_trichotomy k z with h | h | h
    · -- the translate by `z` is to the left of the window, the one by `k = z - 1` to its right
      have h' : (k : ℝ) + 1 ≤ z := by exact_mod_cast h
      have h2 : z < k + 2 := by exact_mod_cast (by linarith : (z : ℝ) < k + 2)
      have h3 : z = k + 1 := by omega
      rw [h0 (s - z) (by linarith), h1 (s - k) (by linarith), h3]
      push_cast
      ring
    · rw [h]
    · have h' : (z : ℝ) + 1 ≤ k := by exact_mod_cast h
      have h2 : k < z + 2 := by exact_mod_cast (by linarith : (k : ℝ) < z + 2)
      have h3 : k = z + 1 := by omega
      rw [h0 (s - k) (by linarith), h1 (s - z) (by linarith), h3]
      push_cast
      ring
  refine ⟨fun s => c * round (s - s₀) + θ₀ (s - round (s - s₀)), ?_, fun s => ?_, key⟩
  · -- near every point the staircase is a translate of the given function, up to a constant
    rw [contDiff_iff_contDiffAt]
    intro s₁
    have hsm : ContDiff ℝ ∞ fun s : ℝ => c * round (s₁ - s₀) + θ₀ (s - round (s₁ - s₀)) :=
      contDiff_const.add (hθ₀.comp (contDiff_id.sub contDiff_const))
    refine hsm.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {s : ℝ | |s - round (s₁ - s₀) - s₀| < 1 - r} :=
      isOpen_lt (by fun_prop) continuous_const
    have hmem : s₁ ∈ {s : ℝ | |s - round (s₁ - s₀) - s₀| < 1 - r} := by
      have h := abs_sub_round (s₁ - s₀)
      have e : s₁ - round (s₁ - s₀) - s₀ = s₁ - s₀ - round (s₁ - s₀) := by ring
      show |s₁ - round (s₁ - s₀) - s₀| < 1 - r
      rw [e]
      linarith
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact key s _ hs
  · show c * round (s + 1 - s₀) + θ₀ (s + 1 - round (s + 1 - s₀)) =
      c * round (s - s₀) + θ₀ (s - round (s - s₀)) + c
    have e : s + 1 - s₀ = s - s₀ + 1 := by ring
    rw [e, round_add_one]
    push_cast
    have e2 : s + 1 - ((round (s - s₀) : ℝ) + 1) = s - round (s - s₀) := by ring
    rw [e2]
    ring

/-- **The two angles of one step, on a closed curve.**  Angles `φ₁`, making `K` full turns over
every period and equal to `ε * twistRamp` along the window, and `φ₂`, making `K - ε` full turns
and vanishing along the window, which differ by multiples of `2π` off the inner windows.  The
window of times `[s₀ - 4 ℓ, s₀ + 4 ℓ]` lies in `(0, 1)`; only its length, less than a period, is
used. -/
theorem exists_loopAngle_window (K ε : ℤ) {s₀ ℓ : ℝ} (hℓ : 0 < ℓ) (h0 : 0 < s₀ - 4 * ℓ)
    (h1 : s₀ + 4 * ℓ < 1) :
    ∃ φ₁ φ₂ : ℝ → ℝ, ContDiff ℝ ∞ φ₁ ∧ ContDiff ℝ ∞ φ₂ ∧
      (∀ τ, φ₁ (τ + 1) = φ₁ τ + K * (2 * Real.pi)) ∧
      (∀ τ, φ₂ (τ + 1) = φ₂ τ + (K - ε : ℤ) * (2 * Real.pi)) ∧
      (∀ u ∈ Icc (-3 : ℝ) 3, φ₁ (s₀ + ℓ * u) = ε * twistRamp u ∧ φ₂ (s₀ + ℓ * u) = 0) ∧
      ∀ τ, (∀ z : ℤ, 2 * ℓ ≤ |τ + z - s₀|) → ∃ N : ℤ, φ₁ τ = φ₂ τ + N * (2 * Real.pi) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.ne'
  -- the window is shorter than a period
  have hℓ8 : 8 * ℓ < 1 := by linarith
  -- the staircase of the ramp of the window
  obtain ⟨Θ, hΘ, hΘper, hΘwin⟩ := exists_contDiff_stair
    (θ₀ := fun s => ε * twistRamp ((s - s₀) / ℓ)) (s₀ := s₀) (r := 2 * ℓ)
    (c := ε * (2 * Real.pi)) (contDiff_const.mul (contDiff_twistRamp.comp (by fun_prop)))
    (by linarith) (by linarith) (fun s hs => by
      show (ε : ℝ) * twistRamp ((s - s₀) / ℓ) = 0
      rw [twistRamp_of_le (by rw [div_le_iff₀ hℓ]; linarith), mul_zero])
    (fun s hs => by
      show (ε : ℝ) * twistRamp ((s - s₀) / ℓ) = ε * (2 * Real.pi)
      rw [twistRamp_of_ge (by rw [le_div_iff₀ hℓ]; linarith)])
  -- a staircase of one full turn which is flat along the window
  have hr₁ : 0 < 1 / 2 - 4 * ℓ := by linarith
  obtain ⟨Ξ, hΞ, hΞper, hΞwin⟩ := exists_contDiff_stair
    (θ₀ := fun s => 2 * Real.pi *
      Real.smoothTransition ((s - (s₀ + 4 * ℓ)) / (2 * (1 / 2 - 4 * ℓ))))
    (s₀ := s₀ + 1 / 2) (r := 1 / 2 - 4 * ℓ) (c := 2 * Real.pi)
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))) hr₁.le
    (by linarith) (fun s hs => by
      show 2 * Real.pi *
        Real.smoothTransition ((s - (s₀ + 4 * ℓ)) / (2 * (1 / 2 - 4 * ℓ))) = 0
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero])
    (fun s hs => by
      show 2 * Real.pi *
        Real.smoothTransition ((s - (s₀ + 4 * ℓ)) / (2 * (1 / 2 - 4 * ℓ))) = 2 * Real.pi
      rw [Real.smoothTransition.one_of_one_le
        (by rw [le_div_iff₀ (by linarith)]; linarith), mul_one])
  refine ⟨fun τ => (K - ε : ℤ) * Ξ τ + Θ τ, fun τ => (K - ε : ℤ) * Ξ τ,
    (contDiff_const.mul hΞ).add hΘ, contDiff_const.mul hΞ, fun τ => ?_, fun τ => ?_,
    fun u hu => ?_, fun τ hτ => ?_⟩
  · show ((K - ε : ℤ) : ℝ) * Ξ (τ + 1) + Θ (τ + 1) =
      (K - ε : ℤ) * Ξ τ + Θ τ + K * (2 * Real.pi)
    rw [hΞper, hΘper]
    push_cast
    ring
  · show ((K - ε : ℤ) : ℝ) * Ξ (τ + 1) = (K - ε : ℤ) * Ξ τ + (K - ε : ℤ) * (2 * Real.pi)
    rw [hΞper]
    ring
  · obtain ⟨hu1, hu2⟩ := hu
    have h3 : ℓ * u ≤ 3 * ℓ := by nlinarith
    have h4 : -(3 * ℓ) ≤ ℓ * u := by nlinarith
    have hΞ0 : Ξ (s₀ + ℓ * u) = 0 := by
      have := hΞwin (s₀ + ℓ * u) 0 (by
        rw [Int.cast_zero, sub_zero, abs_lt]
        constructor <;> linarith)
      rw [this, Int.cast_zero, mul_zero, zero_add, sub_zero,
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]
    have hΘ0 : Θ (s₀ + ℓ * u) = ε * twistRamp u := by
      have := hΘwin (s₀ + ℓ * u) 0 (by
        rw [Int.cast_zero, sub_zero, abs_lt]
        constructor <;> linarith)
      rw [this, Int.cast_zero, mul_zero, zero_add, sub_zero]
      show (ε : ℝ) * twistRamp ((s₀ + ℓ * u - s₀) / ℓ) = ε * twistRamp u
      rw [add_sub_cancel_left, mul_div_cancel_left₀ u hℓ0]
    exact ⟨by show ((K - ε : ℤ) : ℝ) * Ξ (s₀ + ℓ * u) + Θ (s₀ + ℓ * u) = _
              rw [hΞ0, mul_zero, zero_add, hΘ0],
      by show ((K - ε : ℤ) : ℝ) * Ξ (s₀ + ℓ * u) = 0; rw [hΞ0, mul_zero]⟩
  · -- off the inner windows the staircase of the ramp is a multiple of the full turn
    have hk := abs_sub_round (τ - s₀)
    have hz := hτ (-round (τ - s₀))
    generalize round (τ - s₀) = k at hk hz
    have e : τ + ((-k : ℤ) : ℝ) - s₀ = τ - k - s₀ := by push_cast; ring
    rw [e] at hz
    have hΘτ := hΘwin τ k (by
      have e' : τ - k - s₀ = τ - s₀ - k := by ring
      rw [e']
      linarith)
    show ∃ N : ℤ, ((K - ε : ℤ) : ℝ) * Ξ τ + Θ τ = (K - ε : ℤ) * Ξ τ + N * (2 * Real.pi)
    rcases le_abs.1 hz with h | h
    · refine ⟨ε * k + ε, ?_⟩
      rw [hΘτ]
      show _ + (ε * (2 * Real.pi) * k + ε * twistRamp ((τ - k - s₀) / ℓ)) = _
      rw [twistRamp_of_ge (by rw [le_div_iff₀ hℓ]; linarith)]
      push_cast
      ring
    · refine ⟨ε * k, ?_⟩
      rw [hΘτ]
      show _ + (ε * (2 * Real.pi) * k + ε * twistRamp ((τ - k - s₀) / ℓ)) = _
      rw [twistRamp_of_le (by rw [div_le_iff₀ hℓ]; linarith)]
      push_cast
      ring

/-- **The two angles of one step, on an arc.**  Angles `φ₁` and `φ₂` which vanish near `0`, are
`K` and `K - ε` full turns near `1`, along the window are `ε * twistRamp` and `0`, and differ by
multiples of `2π` off the inner window. -/
theorem exists_arcAngle_window (K ε : ℤ) {s₀ ℓ : ℝ} (hℓ : 0 < ℓ) (h0 : 0 < s₀ - 4 * ℓ)
    (h1 : s₀ + 4 * ℓ < 1) :
    ∃ (φ₁ φ₂ : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ φ₁ ∧ ContDiff ℝ ∞ φ₂ ∧
      (∀ τ ≤ δ, φ₁ τ = 0 ∧ φ₂ τ = 0) ∧
      (∀ τ, 1 - δ ≤ τ → φ₁ τ = K * (2 * Real.pi) ∧ φ₂ τ = (K - ε : ℤ) * (2 * Real.pi)) ∧
      (∀ u ∈ Icc (-3 : ℝ) 3, φ₁ (s₀ + ℓ * u) = ε * twistRamp u ∧ φ₂ (s₀ + ℓ * u) = 0) ∧
      ∀ τ, 2 * ℓ ≤ |τ - s₀| → ∃ N : ℤ, φ₁ τ = φ₂ τ + N * (2 * Real.pi) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.ne'
  have hχ0 : ∀ τ, τ ≤ s₀ + 3 * ℓ → Real.smoothTransition ((τ - s₀ - 3 * ℓ) / ℓ) = 0 :=
    fun τ hτ => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hℓ.le)
  have hχ1 : ∀ τ, s₀ + 4 * ℓ ≤ τ → Real.smoothTransition ((τ - s₀ - 3 * ℓ) / ℓ) = 1 :=
    fun τ hτ => Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hℓ]; linarith)
  have hχ : ContDiff ℝ ∞ fun τ : ℝ =>
      ((K - ε : ℤ) : ℝ) * (2 * Real.pi) * Real.smoothTransition ((τ - s₀ - 3 * ℓ) / ℓ) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hθ : ContDiff ℝ ∞ fun τ : ℝ => (ε : ℝ) * twistRamp ((τ - s₀) / ℓ) :=
    contDiff_const.mul (contDiff_twistRamp.comp (by fun_prop))
  have hr0 : ∀ τ, τ ≤ s₀ - 2 * ℓ → twistRamp ((τ - s₀) / ℓ) = 0 := fun τ hτ =>
    twistRamp_of_le (by rw [div_le_iff₀ hℓ]; linarith)
  have hr1 : ∀ τ, s₀ + 2 * ℓ ≤ τ → twistRamp ((τ - s₀) / ℓ) = 2 * Real.pi := fun τ hτ =>
    twistRamp_of_ge (by rw [le_div_iff₀ hℓ]; linarith)
  refine ⟨fun τ => ε * twistRamp ((τ - s₀) / ℓ) +
      (K - ε : ℤ) * (2 * Real.pi) * Real.smoothTransition ((τ - s₀ - 3 * ℓ) / ℓ),
    fun τ => (K - ε : ℤ) * (2 * Real.pi) * Real.smoothTransition ((τ - s₀ - 3 * ℓ) / ℓ),
    min (s₀ - 4 * ℓ) (1 - s₀ - 4 * ℓ), lt_min h0 (by linarith), hθ.add hχ, hχ,
    fun τ hτ => ?_, fun τ hτ => ?_, fun u hu => ?_, fun τ hτ => ?_⟩
  · have h2 : τ ≤ s₀ - 4 * ℓ := hτ.trans (min_le_left _ _)
    exact ⟨by show (ε : ℝ) * twistRamp ((τ - s₀) / ℓ) + ((K - ε : ℤ) : ℝ) * (2 * Real.pi) *
                Real.smoothTransition ((τ - s₀ - 3 * ℓ) / ℓ) = 0
              rw [hr0 τ (by linarith), hχ0 τ (by linarith)]
              ring,
      by show ((K - ε : ℤ) : ℝ) * (2 * Real.pi) *
              Real.smoothTransition ((τ - s₀ - 3 * ℓ) / ℓ) = 0
         rw [hχ0 τ (by linarith), mul_zero]⟩
  · have h2 : s₀ + 4 * ℓ ≤ τ := by
      have := min_le_right (s₀ - 4 * ℓ) (1 - s₀ - 4 * ℓ)
      linarith
    exact ⟨by show (ε : ℝ) * twistRamp ((τ - s₀) / ℓ) + ((K - ε : ℤ) : ℝ) * (2 * Real.pi) *
                Real.smoothTransition ((τ - s₀ - 3 * ℓ) / ℓ) = K * (2 * Real.pi)
              rw [hr1 τ (by linarith), hχ1 τ h2]
              push_cast
              ring,
      by show ((K - ε : ℤ) : ℝ) * (2 * Real.pi) *
              Real.smoothTransition ((τ - s₀ - 3 * ℓ) / ℓ) = _
         rw [hχ1 τ h2, mul_one]⟩
  · obtain ⟨hu1, hu2⟩ := hu
    have h3 : ℓ * u ≤ 3 * ℓ := by nlinarith
    have hχu := hχ0 (s₀ + ℓ * u) (by linarith)
    exact ⟨by show (ε : ℝ) * twistRamp ((s₀ + ℓ * u - s₀) / ℓ) + ((K - ε : ℤ) : ℝ) *
                (2 * Real.pi) * Real.smoothTransition ((s₀ + ℓ * u - s₀ - 3 * ℓ) / ℓ) = _
              rw [hχu, mul_zero, add_zero, add_sub_cancel_left, mul_div_cancel_left₀ u hℓ0],
      by show ((K - ε : ℤ) : ℝ) * (2 * Real.pi) *
              Real.smoothTransition ((s₀ + ℓ * u - s₀ - 3 * ℓ) / ℓ) = 0
         rw [hχu, mul_zero]⟩
  · show ∃ N : ℤ, (ε : ℝ) * twistRamp ((τ - s₀) / ℓ) + ((K - ε : ℤ) : ℝ) * (2 * Real.pi) *
        Real.smoothTransition ((τ - s₀ - 3 * ℓ) / ℓ) =
      ((K - ε : ℤ) : ℝ) * (2 * Real.pi) * Real.smoothTransition ((τ - s₀ - 3 * ℓ) / ℓ) +
        N * (2 * Real.pi)
    rcases le_abs.1 hτ with h | h
    · exact ⟨ε, by rw [hr1 τ (by linarith)]; ring⟩
    · exact ⟨0, by rw [hr0 τ (by linarith)]; push_cast; ring⟩

end Skein
