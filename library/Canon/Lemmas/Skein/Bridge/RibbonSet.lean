/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Bridge.Angle
import Canon.Lemmas.Skein.Bridge.ChartMap
import Canon.Lemmas.Skein.Bridge.TurnSet

/-!
# The thin bands of a ribbon smoothing

Let `b` be a family of bands whose two strips in a ball `φ` are the two bands of the standard
crossing, `g` the germ of the turned crossing, and `g'` a germ over the cores of a smoothing
(the cores of `b` off the ball and the arcs `C` of the smoothing in the ball) whose transversals
are those of `g` over the core points off the box of half-side `5 / 2` and the standing segments
of the chart over the core points in the box.  Then for `0 < w ≤ 1 / 2` the thin bands of `g'` of
width `w` are the thin bands of `g` off the box together with the upright ribbons of half-width
`w / 4` over the arcs `C` in the box.

A transversal of `g` lies in the box or off it together with its core point: in the windows of
the two strips the turned strips keep the lengthwise coordinate, and they are upright where it
is at most `5 / 2`.

## Main statements

* `Skein.Bridge.turned_of_window_over`, `Skein.Bridge.turned_of_window_under`: the core point and
  the transversal of the turned crossing over a parameter of a window.
* `Skein.Bridge.turned_box_cases`: a transversal of the turned crossing and the box.
* `Skein.Bridge.bandSet_thinBand_ribbon`: the thin bands of a ribbon smoothing.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open KauffmanSphere

namespace Bridge

/-! ### The axes off the box -/

/-- Off the box the first axis lies on the arcs of both smoothings. -/
theorem overStrip_mem_arcs {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C = zeroArcs ∨ C = inftyArcs) {x : ℝ} (hx : 5 / 2 < |x|) : overStrip (x, 0) ∈ C := by
  have hh : hill x = 0 := hill_of_one_le (by linarith)
  have hs : smoothAbs x = |x| := smoothAbs_eq_abs_of_le (by linarith)
  have hs' : smoothAbs (-x) = |x| := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_neg]; linarith), abs_neg]
  rcases hC with rfl | rfl
  · refine ⟨by simpa using hh, ?_⟩
    simp only [overStrip_apply_zero, overStrip_apply_one, zero_div, zero_sub, abs_neg, add_zero]
    exact hs.symm
  · refine ⟨by simpa using hh, ?_⟩
    simp only [overStrip_apply_zero, overStrip_apply_one, zero_div, add_zero, zero_sub]
    exact hs'.symm

/-- Off the box the second axis lies on the arcs of both smoothings. -/
theorem underStrip_mem_arcs {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C = zeroArcs ∨ C = inftyArcs) {y : ℝ} (hy : 5 / 2 < |y|) : underStrip (y, 0) ∈ C := by
  have hh : hill y = 0 := hill_of_one_le (by linarith)
  have hs : smoothAbs y = |y| := smoothAbs_eq_abs_of_le (by linarith)
  rcases hC with rfl | rfl
  · refine ⟨by simpa using hh, ?_⟩
    simp only [underStrip_apply_zero, underStrip_apply_one, zero_div, sub_zero, zero_add]
    exact hs.symm
  · refine ⟨by simpa using hh, ?_⟩
    simp only [underStrip_apply_zero, underStrip_apply_one, zero_div, zero_add, sub_zero]
    exact hs.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n n' : ℕ} {b g : Fin n → ℝ × ℝ → M} {b' g' : Fin n' → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
  {C : Set (EuclideanSpace ℝ (Fin 3))}

/-! ### The turned crossing over the windows -/

/-- Over a parameter of the window of the upper strip, the core point of the bands and the
transversal of the turned crossing. -/
theorem turned_of_window_over (hb : IsBandFamily J b)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    {τ x : ℝ} {k : ℤ} (hx : x ∈ Icc (-3 : ℝ) 3) (hk : t₁ + c₁ * x = τ + k) :
    b i₁ (τ, 0) = φ (overStrip (x, 0)) ∧
      ∀ t, |t| ≤ 1 / 2 → g i₁ (τ, t) = φ (turnedOver e₁ (x, t)) := by
  refine ⟨?_, fun t ht => ?_⟩
  · have h := hover x hx 0 ⟨by norm_num, by norm_num⟩
    rw [mul_zero, hk] at h
    rw [← h]
    exact (apply_add_int_of_periodic (hb.2.1 i₁) k τ 0).symm
  · rw [← apply_add_int_of_periodic (hper i₁) k τ t, ← hk]
    exact hgo x hx t ht

/-- Over a parameter of the window of the lower strip, the core point of the bands and the
transversal of the turned crossing. -/
theorem turned_of_window_under (hb : IsBandFamily J b)
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t)))
    {τ y : ℝ} {k : ℤ} (hy : y ∈ Icc (-3 : ℝ) 3) (hk : t₂ + c₂ * y = τ + k) :
    b i₂ (τ, 0) = φ (underStrip (y, 0)) ∧
      ∀ t, |t| ≤ 1 / 2 → g i₂ (τ, t) = φ (turnedUnder e₂ (y, t)) := by
  refine ⟨?_, fun t ht => ?_⟩
  · have h := hunder y hy 0 ⟨by norm_num, by norm_num⟩
    rw [mul_zero, hk] at h
    rw [← h]
    exact (apply_add_int_of_periodic (hb.2.1 i₂) k τ 0).symm
  · rw [← apply_add_int_of_periodic (hper i₂) k τ t, ← hk]
    exact hgu y hy t ht

/-- **A transversal of the turned crossing and the box.**  Over a parameter `τ` of a band, either
the core point and the whole transversal `|t| ≤ 1 / 2` of the turned crossing lie in the box of
half-side `5 / 2`, or none of them does; in the second case the core point lies off the ball or
on the arcs of both smoothings. -/
theorem turned_box_cases (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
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
    (hC : C = zeroArcs ∨ C = inftyArcs) (j : Fin n) (τ : ℝ) :
    (b j (τ, 0) ∈ φ '' crossBox ∧ ∀ t, |t| ≤ 1 / 2 → g j (τ, t) ∈ φ '' crossBox) ∨
      (b j (τ, 0) ∉ φ '' crossBox ∧ (∀ t, |t| ≤ 1 / 2 → g j (τ, t) ∉ φ '' crossBox) ∧
        (b j (τ, 0) ∉ φ '' standardBall ∨ b j (τ, 0) ∈ φ '' (C ∩ standardBall))) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  by_cases h : b j (τ, 0) ∈ φ '' standardBall
  · rcases exists_window_of_mem hb he₁ he₂ hover hunder hinter (by norm_num) h with
      ⟨rfl, x, hx, k, hk⟩ | ⟨rfl, y, hy, k, hk⟩
    · obtain ⟨hcore, hg⟩ := turned_of_window_over hb hover hper hgo hx hk
      have hoB : overStrip (x, 0) ∈ standardBall := overStrip_mem_standardBall ⟨hx, h0⟩
      by_cases hx' : |x| ≤ 5 / 2
      · refine Or.inl ⟨⟨overStrip (x, 0), ?_, hcore.symm⟩, fun t ht =>
          ⟨turnedOver e₁ (x, t), ?_, (hg t ht).symm⟩⟩
        · rw [mem_crossBox_iff]
          refine ⟨by simpa using hx', by norm_num, ?_⟩
          simp only [overStrip_apply_two]
          rw [abs_of_nonneg (hill_nonneg x)]
          linarith [hill_le_one x]
        · rw [turnedOver_of_abs_le e₁ (hx'.trans (by norm_num)), mem_crossBox_iff]
          refine ⟨by simpa using hx', by norm_num, ?_⟩
          have ht' := abs_le.mp ht
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          rw [abs_le]
          constructor <;> linarith [hill_nonneg x, hill_le_one x, ht'.1, ht'.2]
      · rw [not_le] at hx'
        refine Or.inr ⟨?_, fun t ht => ?_, Or.inr ⟨overStrip (x, 0),
          ⟨overStrip_mem_arcs hC hx', hoB⟩, hcore.symm⟩⟩
        · rintro ⟨q, hq, hqe⟩
          have hqe' : q = overStrip (x, 0) :=
            hinj (crossBox_subset_standardBall hq) hoB (hqe.trans hcore)
          have := hq 0
          rw [hqe', overStrip_apply_zero] at this
          linarith
        · rintro ⟨q, hq, hqe⟩
          have hqe' : q = turnedOver e₁ (x, t) :=
            hinj (crossBox_subset_standardBall hq) (turnedOver_mem_standardBall he₁ hx ht)
              (hqe.trans (hg t ht))
          have : |turnedOver e₁ (x, t) 0| ≤ 5 / 2 := hqe' ▸ hq 0
          have h' : |x| ≤ 5 / 2 := this
          linarith
    · obtain ⟨hcore, hg⟩ := turned_of_window_under hb hunder hper hgu hy hk
      have hoB : underStrip (y, 0) ∈ standardBall := underStrip_mem_standardBall ⟨hy, h0⟩
      by_cases hy' : |y| ≤ 5 / 2
      · refine Or.inl ⟨⟨underStrip (y, 0), ?_, hcore.symm⟩, fun t ht =>
          ⟨turnedUnder e₂ (y, t), ?_, (hg t ht).symm⟩⟩
        · rw [mem_crossBox_iff]
          refine ⟨by norm_num, by simpa using hy', ?_⟩
          simp only [underStrip_apply_two]
          rw [abs_neg, abs_of_nonneg (hill_nonneg y)]
          linarith [hill_le_one y]
        · rw [turnedUnder_of_abs_le e₂ (hy'.trans (by norm_num)), mem_crossBox_iff]
          refine ⟨by norm_num, by simpa using hy', ?_⟩
          have ht' := abs_le.mp ht
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          rw [abs_le]
          constructor <;> linarith [hill_nonneg y, hill_le_one y, ht'.1, ht'.2]
      · rw [not_le] at hy'
        refine Or.inr ⟨?_, fun t ht => ?_, Or.inr ⟨underStrip (y, 0),
          ⟨underStrip_mem_arcs hC hy', hoB⟩, hcore.symm⟩⟩
        · rintro ⟨q, hq, hqe⟩
          have hqe' : q = underStrip (y, 0) :=
            hinj (crossBox_subset_standardBall hq) hoB (hqe.trans hcore)
          have := hq 1
          rw [hqe', underStrip_apply_one] at this
          linarith
        · rintro ⟨q, hq, hqe⟩
          have hqe' : q = turnedUnder e₂ (y, t) :=
            hinj (crossBox_subset_standardBall hq) (turnedUnder_mem_standardBall he₂ hy ht)
              (hqe.trans (hg t ht))
          have : |turnedUnder e₂ (y, t) 1| ≤ 5 / 2 := hqe' ▸ hq 1
          have h' : |y| ≤ 5 / 2 := this
          linarith
  · refine Or.inr ⟨fun hq => h (image_mono crossBox_subset_standardBall hq), fun t ht hq => ?_,
      Or.inl h⟩
    rw [hout j τ t ht h] at hq
    have hq' := image_mono crossBox_subset_standardBall hq
    rcases exists_window_of_mem hb he₁ he₂ hover hunder hinter (ht.trans (by norm_num)) hq' with
      ⟨rfl, x, hx, k, hk⟩ | ⟨rfl, y, hy, k, hk⟩
    · exact h ⟨overStrip (x, 0), overStrip_mem_standardBall ⟨hx, h0⟩,
        (turned_of_window_over hb hover hper hgo hx hk).1.symm⟩
    · exact h ⟨underStrip (y, 0), underStrip_mem_standardBall ⟨hy, h0⟩,
        (turned_of_window_under hb hunder hper hgu hy hk).1.symm⟩

/-! ### The thin bands -/

/-- **The thin bands of a ribbon smoothing.**  Let the bands `b` meet the ball `φ` in the
standard crossing, carried by the two strips, and let `g` be the turned crossing: `b` over the
core points off the ball and the two turned strips in the two windows, for the parameters
`|t| ≤ 1 / 2` of the transversals.  Let `g'` be a map over the cores `b'` of a smoothing, which
are the core points of `b` off the ball and the arcs `C` of the smoothing in the ball: over a
core point off the box of half-side `5 / 2` its transversal is the transversal of `g` over that
point, and over a core point in the box it is the standing segment of the chart, for
`|t| ≤ 1 / 4`.  Then for `0 < w ≤ 1 / 4` the thin bands of `g'` of width `w` are the thin bands
of `g` off the box together with the upright ribbons of half-width `w / 4` over `C` in the
box. -/
theorem bandSet_thinBand_ribbon (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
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
    (hC : C = zeroArcs ∨ C = inftyArcs)
    (hcore : ∀ x, (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hoff : ∀ i s, b' i (s, 0) ∉ φ '' crossBox → ∃ j τ, b j (τ, 0) = b' i (s, 0) ∧
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = g j (τ, t))
    (hbox : ∀ i s, ∀ q ∈ crossBox, φ q = b' i (s, 0) →
      ∀ t, |t| ≤ 1 / 4 → g' i (s, t) = φ !₂[q 0, q 1, t / 4])
    {w : ℝ} (hw : 0 < w) (hw4 : w ≤ 1 / 4) :
    bandSet (thinBand w g') =
      (bandSet (thinBand w g) \ φ '' crossBox) ∪ φ '' (thinRibbon w C ∩ crossBox) := by
  have hwt : ∀ {t : ℝ}, |t| ≤ 1 → |w * t| ≤ 1 / 4 := fun {t} ht => by
    rw [abs_mul, abs_of_pos hw]
    nlinarith [abs_nonneg t]
  have hcases := turned_box_cases hb hinj he₁ he₂ hover hunder hinter hper hout hgo hgu hC
  -- the points of the arcs have height `0`
  have hC2 : ∀ q ∈ C, q 2 = 0 := by
    rcases hC with rfl | rfl <;> exact fun q hq => hq.1
  apply Subset.antisymm
  · rintro p ⟨i, s, t, ht, rfl⟩
    rw [thinBand_apply]
    by_cases hin : b' i (s, 0) ∈ φ '' crossBox
    · -- over a core point in the box: the standing segment
      obtain ⟨q, hq, hqe⟩ := hin
      have hqB := crossBox_subset_standardBall hq
      have hqC : q ∈ C := by
        rcases (hcore (b' i (s, 0))).1 ⟨i, s, rfl⟩ with ⟨-, hnot⟩ | ⟨q', ⟨hq'C, hq'B⟩, hq'e⟩
        · exact absurd ⟨q, hqB, hqe⟩ hnot
        · rwa [← hinj hq'B hqB (hq'e.trans hqe.symm)]
      rw [hbox i s q hq hqe (w * t) (hwt ht)]
      refine Or.inr ⟨_, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · have := hwt ht
        simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
        have := mul_le_mul_of_nonneg_left ht hw.le
        linarith
      · have e : !₂[(!₂[q 0, q 1, w * t / 4] : EuclideanSpace ℝ (Fin 3)) 0,
            (!₂[q 0, q 1, w * t / 4] : EuclideanSpace ℝ (Fin 3)) 1, 0] = q := by
          rw [← eq_of_coords q, hC2 q hqC]
          rfl
        rw [e]
        exact hqC
      · rw [mem_crossBox_iff]
        refine ⟨hq 0, hq 1, ?_⟩
        have := abs_le.mp (hwt ht)
        simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [abs_le]
        constructor <;> linarith [this.1, this.2]
    · -- over a core point off the box: the transversal of the turned crossing
      obtain ⟨j, τ, hj, hg'⟩ := hoff i s hin
      rw [hg' (w * t) (hwt ht)]
      refine Or.inl ⟨⟨j, τ, t, ht, thinBand_apply w g j τ t⟩, ?_⟩
      rcases hcases j τ with ⟨h1, -⟩ | ⟨-, h2, -⟩
      · exact absurd (hj ▸ h1) hin
      · exact h2 (w * t) ((hwt ht).trans (by norm_num))
  · rintro p (⟨⟨j, τ, t, ht, rfl⟩, hp⟩ | ⟨q, ⟨⟨hq2, hqC⟩, hq⟩, rfl⟩)
    · -- a point of the turned crossing off the box
      rw [thinBand_apply] at hp ⊢
      rcases hcases j τ with ⟨-, h1⟩ | ⟨hnot, -, hcoreb⟩
      · exact absurd (h1 (w * t) ((hwt ht).trans (by norm_num))) hp
      · have hex : ∃ i s, b' i (s, 0) = b j (τ, 0) := by
          refine (hcore _).2 ?_
          rcases hcoreb with h | h
          · exact Or.inl ⟨⟨j, τ, rfl⟩, h⟩
          · exact Or.inr h
        obtain ⟨i, s, his⟩ := hex
        obtain ⟨j', τ', hj', hg'⟩ := hoff i s (his ▸ hnot)
        obtain ⟨rfl, -, k, hk⟩ := hb.2.2.2.1 j' j τ' 0 τ 0 (by norm_num) (by norm_num)
          (hj'.trans his)
        refine ⟨i, s, t, ht, ?_⟩
        rw [thinBand_apply, hg' (w * t) (hwt ht), hk]
        exact (apply_add_int_of_periodic (hper j') k τ' (w * t)).symm
    · -- a point of an upright ribbon in the box
      set q₀ : EuclideanSpace ℝ (Fin 3) := !₂[q 0, q 1, 0] with hq₀
      have hq₀box : q₀ ∈ crossBox := by
        rw [mem_crossBox_iff]
        refine ⟨hq 0, hq 1, ?_⟩
        change |(0 : ℝ)| ≤ 5 / 2
        norm_num
      obtain ⟨i, s, his⟩ := (hcore (φ q₀)).2
        (Or.inr ⟨q₀, ⟨hqC, crossBox_subset_standardBall hq₀box⟩, rfl⟩)
      have hτ : |4 * q 2 / w| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos (show (0 : ℝ) < 4 by norm_num),
          div_le_one hw]
        linarith
      have hwτ : w * (4 * q 2 / w) = 4 * q 2 := by
        field_simp
      refine ⟨i, s, 4 * q 2 / w, hτ, ?_⟩
      rw [thinBand_apply, hbox i s q₀ hq₀box his.symm _ (hwt hτ), hwτ]
      congr 1
      rw [← eq_of_coords q]
      simp [hq₀]

end Bridge

end Skein
