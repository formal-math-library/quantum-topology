/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The new levels of the turn of a ruled band

A band of a germ of the strip which runs up a first leg, crosses over and runs down a second
leg has a level profile `X` which increases strictly on the first leg and decreases strictly on
the second; in between nothing is known of it.  To move the crossing to a standard turn at the
levels of a parabola `ξ + m θ²` lying beyond all the levels of the band, one needs new levels
which are this parabola around a centre, the old levels off an inner window, and strictly
monotone on both sides of the parabola.  They are the blend of the parabola and of the old
levels by a smooth cut-off function whose two transitions lie on the legs, where the parabola
is above the old levels and both are strictly monotone in the same direction.

## Main statement

* `Skein.Bigon.exists_turnLevel`: the new levels of the turn.
-/

open scoped ContDiff Topology
open Set

namespace Skein.Bigon

/-- A smooth cut-off function with values in `[0, 1]` which is `1` off `(p₀, q₀)` and `0` on
`[p₁, q₁]`, does not increase before `q₁` and does not decrease after `p₁`. -/
private theorem exists_cutoff {p₀ p₁ q₁ q₀ : ℝ} (hp : p₀ < p₁) (hpq : p₁ < q₁) (hq : q₁ < q₀) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ x, 0 ≤ κ x ∧ κ x ≤ 1) ∧ (∀ x, x ≤ p₀ → κ x = 1) ∧
      (∀ x, q₀ ≤ x → κ x = 1) ∧ (∀ x ∈ Icc p₁ q₁, κ x = 0) ∧
      (∀ x, x < q₁ → deriv κ x ≤ 0) ∧ (∀ x, p₁ < x → 0 ≤ deriv κ x) ∧
      (∀ x, x < p₀ → deriv κ x = 0) ∧ ∀ x, q₀ < x → deriv κ x = 0 := by
  have hp' : 0 < p₁ - p₀ := sub_pos.2 hp
  have hq' : 0 < q₀ - q₁ := sub_pos.2 hq
  set κ₁ : ℝ → ℝ := fun x => Real.smoothTransition ((p₁ - x) / (p₁ - p₀)) with hκ₁
  set κ₂ : ℝ → ℝ := fun x => Real.smoothTransition ((x - q₁) / (q₀ - q₁)) with hκ₂
  have h1s : ContDiff ℝ ∞ κ₁ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have h2s : ContDiff ℝ ∞ κ₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have h1anti : Antitone κ₁ := fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hp'.le)
  have h2mono : Monotone κ₂ := fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hq'.le)
  have h1one : ∀ x, x ≤ p₀ → κ₁ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div hp').2 (by linarith))
  have h1zero : ∀ x, p₁ ≤ x → κ₁ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hp'.le)
  have h2zero : ∀ x, x ≤ q₁ → κ₂ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hq'.le)
  have h2one : ∀ x, q₀ ≤ x → κ₂ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div hq').2 (by linarith))
  -- near a point before `q₁` the cut-off is its first half, near a point after `p₁` its second
  have hev₁ : ∀ x, x < q₁ → (fun y => κ₁ y + κ₂ y) =ᶠ[𝓝 x] κ₁ := by
    intro x hx
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [h2zero y (le_of_lt hy), add_zero]
  have hev₂ : ∀ x, p₁ < x → (fun y => κ₁ y + κ₂ y) =ᶠ[𝓝 x] κ₂ := by
    intro x hx
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [h1zero y (le_of_lt hy), zero_add]
  refine ⟨fun x => κ₁ x + κ₂ x, h1s.add h2s, fun x => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · beta_reduce
    rcases le_or_gt x q₁ with h | h
    · rw [h2zero x h, add_zero]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [h1zero x (by linarith), zero_add]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · beta_reduce
    rw [h1one x hx, h2zero x (by linarith), add_zero]
  · beta_reduce
    rw [h1zero x (by linarith), h2one x hx, zero_add]
  · beta_reduce
    rw [h1zero x hx.1, h2zero x hx.2, add_zero]
  · rw [(hev₁ x hx).deriv_eq]
    exact h1anti.deriv_nonpos
  · rw [(hev₂ x hx).deriv_eq]
    exact h2mono.deriv_nonneg
  · have hev : (fun y => κ₁ y + κ₂ y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [h1one y (le_of_lt hy), h2zero y (by linarith [show y < p₀ from hy]), add_zero]
    rw [hev.deriv_eq, deriv_const]
  · have hev : (fun y => κ₁ y + κ₂ y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [h1zero y (by linarith [show q₀ < y from hy]), h2one y (le_of_lt hy), zero_add]
    rw [hev.deriv_eq, deriv_const]

/-- **The new levels of the turn.**  Let the level
`X` increase strictly on the first leg `[x₁, z₁]` of a window and decrease strictly on the
second leg `[z₂, x₂]`, and let the parabola of the tip `ξ` and the (negative) coefficient `m`
lie beyond all the levels of the window, up to its parameter `2`.  Then there are a centre
`xc`, a half-width `w` with `[z₁, z₂]` inside `(xc - w, xc + w)`, and new levels `X'`, equal to
`X` off the inner window `(y₁, y₂)`, which are the parabola `ξ + m θ²`, `θ = (x - xc) / w`, for
`|θ| ≤ 1`, lie before the level `ξ + m` of its feet elsewhere on the window, between `X` and
`ξ`, and still increase strictly before the parabola and decrease strictly after it. -/
theorem exists_turnLevel {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ}
    (hy : x₁ < y₁ ∧ y₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < y₂ ∧ y₂ < x₂) {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hleg₀ : ∀ x ∈ Icc x₁ z₁, 0 < deriv X x) (hleg₁ : ∀ x ∈ Icc z₂ x₂, deriv X x < 0)
    {ξ m : ℝ} (hm : m < 0) (hlevel : ∀ x ∈ Icc x₁ x₂, X x < ξ + 4 * m) :
    ∃ (X' : ℝ → ℝ) (xc w : ℝ), 0 < w ∧ y₁ < xc - w ∧ xc - w < z₁ ∧ z₂ < xc + w ∧
      xc + w < y₂ ∧ ContDiff ℝ ∞ X' ∧ (∀ x, x ∉ Ioo y₁ y₂ → X' x = X x) ∧
      (∀ x, |x - xc| ≤ w → X' x = ξ + m * ((x - xc) / w) ^ 2) ∧
      (∀ x ∈ Icc x₁ x₂, w < |x - xc| → X' x < ξ + m) ∧
      (∀ x ∈ Icc x₁ x₂, X x ≤ X' x ∧ X' x ≤ ξ) ∧
      (∀ x ∈ Icc x₁ x₂, x ≤ xc - w → 0 < deriv X' x) ∧
      ∀ x ∈ Icc x₁ x₂, xc + w ≤ x → deriv X' x < 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hy
  -- the feet of the parabola lie on the legs, in the inner window
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : ℝ, p₁ = (y₁ + z₁) / 2 := ⟨_, rfl⟩
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℝ, q₁ = (z₂ + y₂) / 2 := ⟨_, rfl⟩
  obtain ⟨xc, hxc⟩ : ∃ xc : ℝ, xc = (p₁ + q₁) / 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (q₁ - p₁) / 2 := ⟨_, rfl⟩
  have hw0 : 0 < w := by linarith
  have hxp : xc - w = p₁ := by linarith
  have hxq : xc + w = q₁ := by linarith
  -- the ends of the blends: on the legs, in the inner window, up to the parameter `2`
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ, p₀ = max (xc - 2 * w) ((y₁ + p₁) / 2) := ⟨_, rfl⟩
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ, q₀ = min (xc + 2 * w) ((y₂ + q₁) / 2) := ⟨_, rfl⟩
  have hp₀lt : p₀ < p₁ := by
    rw [hp₀]
    exact max_lt (by linarith) (by linarith)
  have hp₀y : y₁ < p₀ := by
    rw [hp₀]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hp₀w : xc - 2 * w ≤ p₀ := by
    rw [hp₀]
    exact le_max_left _ _
  have hq₀lt : q₁ < q₀ := by
    rw [hq₀]
    exact lt_min (by linarith) (by linarith)
  have hq₀y : q₀ < y₂ := by
    rw [hq₀]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hq₀w : q₀ ≤ xc + 2 * w := by
    rw [hq₀]
    exact min_le_left _ _
  obtain ⟨κ, hκs, hκ01, hκl, hκr, hκmid, hκd₁, hκd₂, hκdl, hκdr⟩ :=
    exists_cutoff hp₀lt (show p₁ < q₁ by linarith) hq₀lt
  -- the parabola
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun x => ξ + m * ((x - xc) / w) ^ 2 := ⟨_, rfl⟩
  have hPs : ContDiff ℝ ∞ P := by
    rw [hP]
    exact contDiff_const.add
      (contDiff_const.mul (((contDiff_id.sub contDiff_const).div_const w).pow 2))
  have hPle : ∀ x, P x ≤ ξ := by
    intro x
    have := mul_nonpos_of_nonpos_of_nonneg hm.le (sq_nonneg ((x - xc) / w))
    simp only [hP]
    linarith
  have hPlt : ∀ x, w < |x - xc| → P x < ξ + m := by
    intro x hx
    have h1 : 1 < ((x - xc) / w) ^ 2 := by
      rw [div_pow, one_lt_div (by positivity), ← sq_abs (x - xc)]
      exact pow_lt_pow_left₀ hx hw0.le (by norm_num)
    simp only [hP]
    nlinarith
  have hPge : ∀ x, xc - 2 * w ≤ x → x ≤ xc + 2 * w → ξ + 4 * m ≤ P x := by
    intro x hx hx'
    have h1 : ((x - xc) / w) ^ 2 ≤ 4 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith
    simp only [hP]
    nlinarith
  have hPd : ∀ x, HasDerivAt P (2 * m * (x - xc) / w ^ 2) x := by
    intro x
    have h : HasDerivAt (fun y : ℝ => ξ + m * ((y - xc) / w) ^ 2)
        (m * (((2 : ℕ) : ℝ) * ((x - xc) / w) ^ (2 - 1) * (1 / w))) x :=
      ((((hasDerivAt_id x).sub_const xc).div_const w).pow 2).const_mul m |>.const_add ξ
    rw [hP]
    refine h.congr_deriv ?_
    push_cast
    field_simp
  -- the derivative of the new levels
  have hder : ∀ x, HasDerivAt (fun y => (1 - κ y) * P y + κ y * X y)
      (((1 - κ x) * (2 * m * (x - xc) / w ^ 2) + κ x * deriv X x) +
        deriv κ x * (X x - P x)) x := by
    intro x
    have hκd : HasDerivAt κ (deriv κ x) x := (hκs.differentiable (by simp) x).hasDerivAt
    have hXd : HasDerivAt X (deriv X x) x := (hX.differentiable (by simp) x).hasDerivAt
    have h : HasDerivAt (fun y => (1 - κ y) * P y + κ y * X y)
        ((0 - deriv κ x) * P x + (1 - κ x) * (2 * m * (x - xc) / w ^ 2) +
          (deriv κ x * X x + κ x * deriv X x)) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub hκd).mul (hPd x)).add (hκd.mul hXd)
    exact h.congr_deriv (by ring)
  -- on the window, up to the parameter `2`, the parabola is above the old levels
  have hXP : ∀ x ∈ Icc x₁ x₂, xc - 2 * w ≤ x → x ≤ xc + 2 * w → X x < P x := fun x hx h h' =>
    lt_of_lt_of_le (hlevel x hx) (hPge x h h')
  refine ⟨fun x => (1 - κ x) * P x + κ x * X x, xc, w, hw0, by linarith, by linarith,
    by linarith, by linarith, ((contDiff_const.sub hκs).mul hPs).add (hκs.mul hX),
    fun x hx => ?_, fun x hx => ?_, fun x hx hxw => ?_, fun x hx => ?_, fun x hx hxw => ?_,
    fun x hx hxw => ?_⟩
  · -- off the inner window
    have hκ1 : κ x = 1 := by
      rcases not_and_or.1 hx with h | h
      · exact hκl x (by linarith [not_lt.1 h])
      · exact hκr x (by linarith [not_lt.1 h])
    simp only [hκ1]
    ring
  · -- on the parabola
    obtain ⟨ha, hb⟩ := abs_le.1 hx
    have hκ0 : κ x = 0 := hκmid x ⟨by linarith, by linarith⟩
    simp only [hκ0, hP]
    ring
  · -- before the feet
    have hPx := hPlt x hxw
    have hXx : X x < ξ + m := by linarith [hlevel x hx]
    obtain ⟨hκ0, hκ1⟩ := hκ01 x
    rcases eq_or_lt_of_le hκ0 with h | h
    · have e : (1 - κ x) * P x + κ x * X x = P x := by
        rw [← h]
        ring
      simp only [e]
      exact hPx
    · have := mul_le_mul_of_nonneg_left hPx.le (sub_nonneg.2 hκ1)
      have := mul_lt_mul_of_pos_left hXx h
      simp only
      linarith
  · -- between the old levels and the tip
    obtain ⟨hκ0, hκ1⟩ := hκ01 x
    constructor
    · rcases le_or_gt x p₀ with h | h
      · simp only [hκl x h]
        linarith
      rcases le_or_gt q₀ x with h' | h'
      · simp only [hκr x h']
        linarith
      have := mul_nonneg (sub_nonneg.2 hκ1)
        (sub_nonneg.2 (hXP x hx (by linarith) (by linarith)).le)
      simp only
      linarith
    · have := mul_le_mul_of_nonneg_left (hPle x) (sub_nonneg.2 hκ1)
      have := mul_le_mul_of_nonneg_left (show X x ≤ ξ by linarith [hlevel x hx]) hκ0
      simp only
      linarith
  · -- before the parabola the new levels increase
    rw [(hder x).deriv]
    obtain ⟨hκ0, hκ1⟩ := hκ01 x
    have hdP : 0 < 2 * m * (x - xc) / w ^ 2 := by
      apply div_pos _ (by positivity)
      nlinarith
    have hdX : 0 < deriv X x := hleg₀ x ⟨hx.1, by linarith⟩
    have hmain : 0 < (1 - κ x) * (2 * m * (x - xc) / w ^ 2) + κ x * deriv X x := by
      rcases eq_or_lt_of_le hκ0 with h | h
      · rw [← h]
        simpa using hdP
      · have := mul_pos h hdX
        have := mul_nonneg (sub_nonneg.2 hκ1) hdP.le
        linarith
    have hrest : 0 ≤ deriv κ x * (X x - P x) := by
      rcases lt_or_ge x p₀ with h | h
      · rw [hκdl x h, zero_mul]
      · exact mul_nonneg_of_nonpos_of_nonpos (hκd₁ x (by linarith))
          (sub_nonpos.2 (hXP x hx (by linarith) (by linarith)).le)
    linarith
  · -- after the parabola the new levels decrease
    rw [(hder x).deriv]
    obtain ⟨hκ0, hκ1⟩ := hκ01 x
    have hdP : 2 * m * (x - xc) / w ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos _ (by positivity)
      nlinarith
    have hdX : deriv X x < 0 := hleg₁ x ⟨by linarith, hx.2⟩
    have hmain : (1 - κ x) * (2 * m * (x - xc) / w ^ 2) + κ x * deriv X x < 0 := by
      rcases eq_or_lt_of_le hκ0 with h | h
      · rw [← h]
        simpa using hdP
      · have := mul_neg_of_pos_of_neg h hdX
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hκ1) hdP.le
        linarith
    have hrest : deriv κ x * (X x - P x) ≤ 0 := by
      rcases lt_or_ge q₀ x with h | h
      · rw [hκdr x h, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hκd₂ x (by linarith))
          (sub_nonpos.2 (hXP x hx (by linarith) (by linarith)).le)
    linarith

end Skein.Bigon
