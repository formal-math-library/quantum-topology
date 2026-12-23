/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Bridge.Angle
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.Kauffman.SlideStandard

/-!
# The thin bands of the turned crossing, in the box

Let `b` be a family of bands whose two strips in a ball `φ` are the two bands of the standard
crossing, and `g` a germ which is `b` over the core points off the ball and the two turned
strips (`Skein.Bridge.turnedOver`, `Skein.Bridge.turnedUnder`) in the two windows.  In the box of
half-side `5 / 2` the turned strips are upright, so the thin bands of `g` of width `w ≤ 1 / 2`
meet the box in the standard crossing of two upright ribbons of half-width `w / 4`.

## Main statements

* `Skein.Bridge.exists_window_of_mem`: a point of the bands `b` in the ball lies over one of the
  two windows.
* `Skein.Bridge.bandSet_thinBand_turned_inter`: the thin bands of the turned crossing, in the
  box.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open KauffmanSphere

namespace Bridge

/-! ### The turned strips -/

/-- The part `|x| ≤ 3`, `|t| ≤ 1 / 2` of the upper turned strip lies in the standard ball. -/
theorem turnedOver_mem_standardBall {e₁ : ℝ} (he₁ : |e₁| = 1) {x t : ℝ}
    (hx : x ∈ Icc (-3 : ℝ) 3) (ht : |t| ≤ 1 / 2) : turnedOver e₁ (x, t) ∈ standardBall := by
  rw [mem_standardBall_iff]
  have hc := Real.abs_cos_le_one (angle x)
  have hs := Real.abs_sin_le_one (angle x)
  have h1 : |e₁ * (t / 4) * Real.cos (angle x)| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul, he₁, one_mul, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    nlinarith [abs_nonneg t, abs_nonneg (Real.cos (angle x))]
  have h2 : |t / 4 * Real.sin (angle x)| ≤ 1 / 8 := by
    rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    nlinarith [abs_nonneg t, abs_nonneg (Real.sin (angle x))]
  refine ⟨abs_le.2 hx, ?_, ?_⟩
  · change |e₁ * (t / 4) * Real.cos (angle x)| ≤ 3
    linarith
  · change |hill x + t / 4 * Real.sin (angle x)| ≤ 3
    have := abs_le.1 h2
    exact abs_le.2 ⟨by linarith [hill_nonneg x], by linarith [hill_le_one x]⟩

/-- The part `|y| ≤ 3`, `|t| ≤ 1 / 2` of the lower turned strip lies in the standard ball. -/
theorem turnedUnder_mem_standardBall {e₂ : ℝ} (he₂ : |e₂| = 1) {y t : ℝ}
    (hy : y ∈ Icc (-3 : ℝ) 3) (ht : |t| ≤ 1 / 2) : turnedUnder e₂ (y, t) ∈ standardBall := by
  rw [mem_standardBall_iff]
  have hc := Real.abs_cos_le_one (angle y)
  have hs := Real.abs_sin_le_one (angle y)
  have h1 : |e₂ * (t / 4) * Real.cos (angle y)| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul, he₂, one_mul, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    nlinarith [abs_nonneg t, abs_nonneg (Real.cos (angle y))]
  have h2 : |t / 4 * Real.sin (angle y)| ≤ 1 / 8 := by
    rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    nlinarith [abs_nonneg t, abs_nonneg (Real.sin (angle y))]
  refine ⟨?_, abs_le.2 hy, ?_⟩
  · change |e₂ * (t / 4) * Real.cos (angle y)| ≤ 3
    linarith
  · change |-hill y + t / 4 * Real.sin (angle y)| ≤ 3
    have := abs_le.1 h2
    exact abs_le.2 ⟨by linarith [hill_le_one y], by linarith [hill_nonneg y]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b g : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

/-! ### The windows -/

/-- **The points of the bands in the ball lie over the windows.**  If the bands `b` meet the
ball `φ` in the standard crossing, carried by the two strips, then a point `b i (s, τ)` of a
band in the ball lies over one of the two windows: up to an integer, `s = t₁ + c₁ x` on the
band `i₁` or `s = t₂ + c₂ y` on the band `i₂`, with `|x| ≤ 3`, `|y| ≤ 3`. -/
theorem exists_window_of_mem (hb : IsBandFamily J b) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {i : Fin n} {s τ : ℝ} (hτ : |τ| ≤ 1) (hs : b i (s, τ) ∈ φ '' standardBall) :
    (i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, t₁ + c₁ * x = s + k) ∨
      (i = i₂ ∧ ∃ y ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, t₂ + c₂ * y = s + k) := by
  have hmem : b i (s, τ) ∈ bandSet b ∩ φ '' standardBall := ⟨⟨i, s, τ, hτ, rfl⟩, hs⟩
  rw [hinter, crossingTangle_inter_standardBall] at hmem
  obtain ⟨q, hq, hφq⟩ := hmem
  have habs : ∀ {e u : ℝ}, |e| = 1 → u ∈ Icc (-1 : ℝ) 1 → |e * u| ≤ 1 := fun {e u} he hu => by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hu
  rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · left
    have h := hover p.1 hp.1 p.2 hp.2
    obtain ⟨hi, -, hk⟩ := hb.2.2.2.1 i i₁ s τ (t₁ + c₁ * p.1) (e₁ * p.2) hτ (habs he₁ hp.2)
      (hφq.symm.trans h.symm)
    exact ⟨hi, p.1, hp.1, hk⟩
  · right
    have h := hunder p.1 hp.1 p.2 hp.2
    obtain ⟨hi, -, hk⟩ := hb.2.2.2.1 i i₂ s τ (t₂ + c₂ * p.1) (e₂ * p.2) hτ (habs he₂ hp.2)
      (hφq.symm.trans h.symm)
    exact ⟨hi, p.1, hp.1, hk⟩

/-! ### The thin bands in the box -/

/-- **The thin bands of the turned crossing, in the box.**  Let the bands `b` meet the ball `φ`
in the standard crossing, carried by the two strips, and let `g` be `b` over the core points
off the ball and the two turned strips in the two windows, for the parameters `|t| ≤ 1 / 2` of
the transversals.  Then for `0 < w ≤ 1 / 2` the thin bands of `g` of width `w` meet the box of
half-side `5 / 2` in the crossing of two upright ribbons of half-width `w / 4`.

A point of a thin band in the box lies over a window (`exists_window_of_mem`, applied to its
core point if that is in the ball, and to the point itself otherwise, where `g = b`); there it
is a point of a turned strip, which in the box is upright (`turnedOver_of_abs_le`). -/
theorem bandSet_thinBand_turned_inter (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hout : ∀ i s t, |t| ≤ 1 / 2 → b i (s, 0) ∉ φ '' standardBall → g i (s, t) = b i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    {w : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) :
    bandSet (thinBand w g) ∩ φ '' crossBox = φ '' (thinCrossing w ∩ crossBox) := by
  have hwt : ∀ {t : ℝ}, |t| ≤ 1 → |w * t| ≤ 1 / 2 := fun {t} ht => by
    rw [abs_mul, abs_of_pos hw]
    nlinarith [abs_nonneg t]
  ext p
  constructor
  · rintro ⟨⟨i, s, t, ht, rfl⟩, q, hq, hφq⟩
    rw [thinBand_apply] at hφq ⊢
    have hqB := crossBox_subset_standardBall hq
    -- the parameter `s` lies over a window
    have hwin : (i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, t₁ + c₁ * x = s + k) ∨
        (i = i₂ ∧ ∃ y ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, t₂ + c₂ * y = s + k) := by
      by_cases hcore : b i (s, 0) ∈ φ '' standardBall
      · exact exists_window_of_mem hb he₁ he₂ hover hunder hinter (by norm_num) hcore
      · have h := hout i s (w * t) (hwt ht) hcore
        refine exists_window_of_mem hb he₁ he₂ hover hunder hinter
          (τ := w * t) ((hwt ht).trans (by norm_num)) ?_
        rw [← h, ← hφq]
        exact ⟨q, hqB, rfl⟩
    rcases hwin with ⟨rfl, x, hx, k, hk⟩ | ⟨rfl, y, hy, k, hk⟩
    · have hg : g i (s, w * t) = φ (turnedOver e₁ (x, w * t)) := by
        rw [← apply_add_int_of_periodic (hper i) k s (w * t), ← hk]
        exact hgo x hx (w * t) (hwt ht)
      have hqe : q = turnedOver e₁ (x, w * t) :=
        hinj hqB (turnedOver_mem_standardBall he₁ hx (hwt ht)) (hφq.trans hg)
      have hx' : |x| ≤ 5 / 2 := by
        have := hq 0
        rwa [hqe] at this
      rw [turnedOver_of_abs_le e₁ (hx'.trans (by norm_num))] at hqe
      refine ⟨q, ⟨Or.inl ⟨?_, ?_⟩, hq⟩, hφq⟩
      · rw [hqe]
        rfl
      · rw [hqe]
        change |hill x + w * t / 4 - hill x| ≤ w / 4
        rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos hw,
          abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
        have := mul_le_mul_of_nonneg_left ht hw.le
        linarith
    · have hg : g i (s, w * t) = φ (turnedUnder e₂ (y, w * t)) := by
        rw [← apply_add_int_of_periodic (hper i) k s (w * t), ← hk]
        exact hgu y hy (w * t) (hwt ht)
      have hqe : q = turnedUnder e₂ (y, w * t) :=
        hinj hqB (turnedUnder_mem_standardBall he₂ hy (hwt ht)) (hφq.trans hg)
      have hy' : |y| ≤ 5 / 2 := by
        have := hq 1
        rwa [hqe] at this
      rw [turnedUnder_of_abs_le e₂ (hy'.trans (by norm_num))] at hqe
      refine ⟨q, ⟨Or.inr ⟨?_, ?_⟩, hq⟩, hφq⟩
      · rw [hqe]
        rfl
      · rw [hqe]
        change |-hill y + w * t / 4 + hill y| ≤ w / 4
        rw [neg_add_cancel_comm, abs_div, abs_mul, abs_of_pos hw,
          abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
        have := mul_le_mul_of_nonneg_left ht hw.le
        linarith
  · rintro ⟨q, ⟨hq | hq, hqB⟩, rfl⟩
    · obtain ⟨hq1, hq2⟩ := hq
      have hx : |q 0| ≤ 5 / 2 := hqB 0
      have hτ : |4 * (q 2 - hill (q 0)) / w| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos (show (0 : ℝ) < 4 by norm_num),
          div_le_one hw]
        linarith
      have hwτ : w * (4 * (q 2 - hill (q 0)) / w) = 4 * (q 2 - hill (q 0)) := by
        field_simp
      have hpt : turnedOver e₁ (q 0, 4 * (q 2 - hill (q 0))) = q := by
        rw [turnedOver_of_abs_le e₁ (hx.trans (by norm_num))]
        ext j
        fin_cases j
        · rfl
        · exact hq1.symm
        · change hill (q 0) + 4 * (q 2 - hill (q 0)) / 4 = q 2
          ring
      refine ⟨⟨i₁, t₁ + c₁ * q 0, 4 * (q 2 - hill (q 0)) / w, hτ, ?_⟩, q, hqB, rfl⟩
      rw [thinBand_apply, hwτ, hgo (q 0) (abs_le.1 (hx.trans (by norm_num))) _
        (by rw [← hwτ]; exact hwt hτ), hpt]
    · obtain ⟨hq0, hq2⟩ := hq
      have hy : |q 1| ≤ 5 / 2 := hqB 1
      have hτ : |4 * (q 2 + hill (q 1)) / w| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos (show (0 : ℝ) < 4 by norm_num),
          div_le_one hw]
        linarith
      have hwτ : w * (4 * (q 2 + hill (q 1)) / w) = 4 * (q 2 + hill (q 1)) := by
        field_simp
      have hpt : turnedUnder e₂ (q 1, 4 * (q 2 + hill (q 1))) = q := by
        rw [turnedUnder_of_abs_le e₂ (hy.trans (by norm_num))]
        ext j
        fin_cases j
        · exact hq0.symm
        · rfl
        · change -hill (q 1) + 4 * (q 2 + hill (q 1)) / 4 = q 2
          ring
      refine ⟨⟨i₂, t₂ + c₂ * q 1, 4 * (q 2 + hill (q 1)) / w, hτ, ?_⟩, q, hqB, rfl⟩
      rw [thinBand_apply, hwτ, hgu (q 1) (abs_le.1 (hy.trans (by norm_num))) _
        (by rw [← hwτ]; exact hwt hτ), hpt]

end Bridge

end Skein
