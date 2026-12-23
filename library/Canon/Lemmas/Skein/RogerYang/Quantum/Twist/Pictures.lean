/-
The turned resolution as a crossing, and its two smoothings as the bands of the smoothings.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Smoothings
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Chart
import Canon.Lemmas.Skein.RibbonSurgery.TurnRibbon

/-!
# The crossing of the turned resolution

In the chart `crossChart` the turned band is the standard crossing of two ribbons.  Putting the
`A`-smoothing in its place gives the outer band and the loop, and putting the `B`-smoothing gives
the bending band.

## Main statements

* `Skein.RogerYang.Quantum.crossChart_over`, `crossChart_under`, `turned_inter_crossChart`.
* `Skein.RogerYang.Quantum.turned_picture_A`, `turned_picture_B`.
-/

open scoped ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.RogerYang.Quantum

open Merge RibbonSurgery

/-! ### The two ribbons -/

theorem turnedBand_of_ge (e : ℝ) {x : ℝ} (s : ℝ) (hx : 1 / 8 ≤ x) :
    turnedBand e (x, s) = polarAt x (π / 2 - crossAngle (x - 1 / 2)) (-1 + s / 4) := by
  simp only [turnedBand, resAngle_of_ge e hx, middleStep_of_ge hx,
    innerRadius_of_le (le_abs.2 (Or.inl hx)), abs_of_nonneg (show 0 ≤ x by linarith), zero_add,
    spiralTurn_of_nonneg (show 0 ≤ x by linarith)]

theorem turnedBand_of_le {e : ℝ} (he : |e| = 1) {x : ℝ} (s : ℝ) (hx : x ≤ -(1 / 8)) :
    turnedBand e (x, s) = polarAt (-x) (π / 2 + crossAngle (-x - 1 / 2)) (1 + s / 4) := by
  have hk : ∃ k : ℤ, e * π + π = k * (2 * π) := by
    rcases abs_eq_one_iff he with rfl | rfl
    · exact ⟨1, by push_cast; ring⟩
    · exact ⟨0, by push_cast; ring⟩
  obtain ⟨k, hk⟩ := hk
  simp only [turnedBand, resAngle_of_le e hx, middleStep_of_le hx, neg_neg,
    innerRadius_of_le (le_abs.2 (Or.inr (show 1 / 8 ≤ -x by linarith))),
    abs_of_nonpos (show x ≤ 0 by linarith), spiralTurn_of_nonpos (show x ≤ 0 by linarith)]
  rw [← polarAt_add_two_pi (-x) (π / 2 + crossAngle (-x - 1 / 2)) (1 + s / 4) k, ← hk]
  congr 1
  ring

theorem squashLine_standing {c : ℝ} (hc : |c| ≤ 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    squashLine (c + s / 4) = c + s / 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  exact squashLine_of_abs_le (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)

/-- The upper ribbon of the crossing is the left part of the turned band. -/
theorem crossChart_over {e : ℝ} (he : |e| = 1) {x s : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    crossChart (overRibbon (x, s)) = turnedBand e (-(1 / 2 + crossScale * x), s) := by
  have hx8 : -(1 / 2 + crossScale * x) ≤ -(1 / 8) := by
    rw [crossScale]
    linarith [hx.1]
  rw [crossChart_of_mem (overRibbon_mem_standardBall (p := (x, s)) ⟨hx, hs⟩),
    turnedBand_of_le he s hx8]
  simp only [overRibbon_apply_zero, overRibbon_apply_one, overRibbon_apply_two, mul_zero,
    crossAngle_zero, add_zero, sub_zero, hill_zero, neg_neg]
  rw [show hill x + s / 4 + 1 - hill x = 1 + s / 4 by ring, squashLine_standing (by norm_num) hs]
  congr 2
  ring_nf

/-- The lower ribbon of the crossing is the right part of the turned band. -/
theorem crossChart_under (e : ℝ) {y s : ℝ} (hy : y ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    crossChart (underRibbon (y, s)) = turnedBand e (1 / 2 - crossScale * y, s) := by
  have hy8 : 1 / 8 ≤ 1 / 2 - crossScale * y := by
    rw [crossScale]
    linarith [hy.2]
  rw [crossChart_of_mem (underRibbon_mem_standardBall (p := (y, s)) ⟨hy, hs⟩),
    turnedBand_of_ge e s hy8]
  simp only [underRibbon_apply_zero, underRibbon_apply_one, underRibbon_apply_two, mul_zero,
    crossAngle_zero, zero_add, zero_sub, hill_zero]
  rw [show -hill y + s / 4 + hill y - 1 = -1 + s / 4 by ring, squashLine_standing (by norm_num) hs,
    show 1 / 2 - crossScale * y - 1 / 2 = -(crossScale * y) by ring, crossAngle_neg, sub_neg_eq_add]
  congr 1
  ring

/-- The angles along the two ribbons and along their difference add up to zero on one ribbon only. -/
theorem eq_zero_of_crossAngle_add {a b : ℝ} (ha : a ∈ Icc (-(1 / 4)) (1 / 4 : ℝ))
    (hb : b ∈ Icc (-(1 / 4)) (1 / 4 : ℝ)) (hab : a - b ∈ Icc (-(1 / 4)) (1 / 4 : ℝ))
    (h : crossAngle (a - b) + (crossAngle a + crossAngle b) = 0) : a = 0 := by
  have hnb : -b ∈ Icc (-(1 / 4)) (1 / 4 : ℝ) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have h0 : (0 : ℝ) ∈ Icc (-(1 / 4)) (1 / 4 : ℝ) := by constructor <;> norm_num
  rcases lt_trichotomy a 0 with h' | h' | h'
  · have l1 := strictMonoOn_crossAngle ha h0 h'
    have l2 := strictMonoOn_crossAngle hab hnb (by linarith)
    rw [crossAngle_neg] at l2
    rw [crossAngle_zero] at l1
    linarith
  · exact h'
  · have l1 := strictMonoOn_crossAngle h0 ha h'
    have l2 := strictMonoOn_crossAngle hnb hab (by linarith)
    rw [crossAngle_neg] at l2
    rw [crossAngle_zero] at l1
    linarith

/-- A point of the turned band in the chart lies on the crossing. -/
theorem mem_ribbons_of_crossChart_eq {e : ℝ} (he : |e| = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardBall) {x s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (h : crossChart p = turnedBand e (x, s)) :
    p ∈ overRibbon '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
      underRibbon '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  rw [crossChart_of_mem hp] at h
  obtain ⟨p0, p0'⟩ := abs_le.1 (hp 0)
  obtain ⟨p1, p1'⟩ := abs_le.1 (hp 1)
  have hsm : ∀ {y : ℝ}, |y| ≤ 3 → crossScale * y ∈ Icc (-(1 / 4)) (1 / 4 : ℝ) := fun {y} hy => by
    obtain ⟨a, b⟩ := abs_le.1 hy
    rw [crossScale]
    constructor <;> linarith
  have hr : 0 < 1 / 2 + crossScale * (p 0 - p 1) := by
    rw [crossScale]
    linarith
  obtain ⟨e1, e2, k, e3⟩ := polarAt_eq_imp hr (innerRadius_pos x) h
  have hx8 : 1 / 8 ≤ |x| := by
    by_contra hlt
    have h' := innerRadius_le (x := x) le_rfl (not_le.1 hlt).le
    simp only [crossScale] at e1
    linarith
  rw [innerRadius_of_le hx8] at e1
  obtain ⟨a0, a0'⟩ := abs_lt.1 (abs_crossAngle_lt (u := crossScale * p 0)
    (abs_lt.2 ⟨by simp only [crossScale]; linarith, by simp only [crossScale]; linarith⟩))
  obtain ⟨a1, a1'⟩ := abs_lt.1 (abs_crossAngle_lt (u := crossScale * p 1)
    (abs_lt.2 ⟨by simp only [crossScale]; linarith, by simp only [crossScale]; linarith⟩))
  have hd : crossScale * p 0 - crossScale * p 1 ∈ Icc (-(1 / 4)) (1 / 4 : ℝ) := by
    rw [crossScale]
    constructor <;> linarith
  have hzero : ∀ {t : ℤ} {w : ℝ}, |w| < 2 * π → w = t * (2 * π) → w = 0 := fun {t w} hw e' => by
    obtain ⟨w1, w2⟩ := abs_lt.1 hw
    have t1 : -1 < (t : ℝ) := by nlinarith [pi_pos]
    have t2 : (t : ℝ) < 1 := by nlinarith [pi_pos]
    have t1' : -1 < t := by exact_mod_cast t1
    have t2' : t < 1 := by exact_mod_cast t2
    rw [e', show t = 0 by omega, Int.cast_zero, zero_mul]
  obtain ⟨q1, q2⟩ := abs_le.1 (abs_crossAngle_le (|x| - 1 / 2))
  rcases le_abs.1 hx8 with hx | hx
  · -- the right part: the first coordinate vanishes
    rw [abs_of_nonneg (show 0 ≤ x by linarith)] at e1 q1 q2
    simp only [resAngle_of_ge e hx, spiralTurn_of_nonneg (show 0 ≤ x by linarith), zero_add,
      middleStep_of_ge hx] at e2 e3
    have e4 : -crossAngle (x - 1 / 2) -
        (crossAngle (crossScale * p 0) + crossAngle (crossScale * p 1)) = 0 :=
      hzero (t := k) (abs_lt.2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩) (by linarith)
    rw [show x - 1 / 2 = crossScale * p 0 - crossScale * p 1 by linarith] at e4
    have h0 : p 0 = 0 := (mul_eq_zero.1 (eq_zero_of_crossAngle_add (hsm (hp 0)) (hsm (hp 1)) hd
      (by linarith))).resolve_left crossScale_pos.ne'
    rw [h0, hill_zero] at e2
    have e5 := squashLine_strictMono.injective
      (e2.trans (squashLine_standing (c := -1) (by norm_num) hs).symm)
    refine Or.inr ⟨(p 1, s), ⟨⟨p1, p1'⟩, hs⟩, ?_⟩
    ext i
    fin_cases i
    · simpa [underRibbon] using h0.symm
    · simp [underRibbon]
    · simp [underRibbon]
      linarith
  · -- the left part: the second coordinate vanishes
    rw [abs_of_nonpos (show x ≤ 0 by linarith)] at e1 q1 q2
    simp only [resAngle_of_le e (show x ≤ -(1 / 8) by linarith),
      spiralTurn_of_nonpos (show x ≤ 0 by linarith),
      middleStep_of_le (show x ≤ -(1 / 8) by linarith), neg_neg] at e2 e3
    have e4 : crossAngle (-x - 1 / 2) -
        (crossAngle (crossScale * p 0) + crossAngle (crossScale * p 1)) = 0 := by
      rcases abs_eq_one_iff he with rfl | rfl
      · exact hzero (t := k - 1) (abs_lt.2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
          (by push_cast; linarith)
      · exact hzero (t := k) (abs_lt.2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩) (by linarith)
    rw [show -x - 1 / 2 = crossScale * p 0 - crossScale * p 1 by linarith] at e4
    have h1 : p 1 = 0 := (mul_eq_zero.1 (eq_zero_of_crossAngle_add (hsm (hp 1)) (hsm (hp 0))
      ⟨by linarith [hd.2], by linarith [hd.1]⟩
      (by rw [← neg_sub (crossScale * p 0), crossAngle_neg]; linarith))).resolve_left
        crossScale_pos.ne'
    rw [h1, hill_zero] at e2
    have e5 := squashLine_strictMono.injective
      (e2.trans (squashLine_standing (c := 1) (by norm_num) hs).symm)
    refine Or.inl ⟨(p 0, s), ⟨⟨p0, p0'⟩, hs⟩, ?_⟩
    ext i
    fin_cases i
    · simp [overRibbon]
    · simpa [overRibbon] using h1.symm
    · simp [overRibbon]
      linarith

/-- In the rectangle a parameter is in the chart exactly near the crossing. -/
theorem turnedBand_mem_crossChart_iff {e : ℝ} (he : |e| = 1) {x s : ℝ}
    (hx : x ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    turnedBand e (x, s) ∈ crossChart '' standardBall ↔ |(|x| - 1 / 2)| ≤ 3 * crossScale := by
  have hinj := (isInnerBand_turnedBand he).injOn
  have hc := crossScale_pos
  have hsmall : ∀ y ∈ Icc (-3 : ℝ) 3, |crossScale * y| ≤ 3 * crossScale := fun y hy => by
    rw [abs_mul, abs_of_pos hc, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (abs_le.2 hy) hc.le
  have hR : ∀ y ∈ Icc (-3 : ℝ) 3, 1 / 2 + crossScale * y ∈ Icc (0 : ℝ) 3 ∧
      1 / 2 - crossScale * y ∈ Icc (0 : ℝ) 3 := fun y hy => by
    obtain ⟨a, b⟩ := abs_le.1 (hsmall y hy)
    simp only [crossScale] at a b ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  constructor
  · rintro ⟨p, hp, h⟩
    rcases mem_ribbons_of_crossChart_eq he hp hs h with ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ |
      ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    · rw [crossChart_over he hy ht] at h
      obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (hinj (show ((-(1 / 2 + crossScale * y), t) : ℝ × ℝ) ∈ _
        from ⟨⟨neg_le_neg (hR y hy).1.2, by linarith [(hR y hy).1.1]⟩, ht⟩)
        (show ((x, s) : ℝ × ℝ) ∈ _ from ⟨hx, hs⟩) h)
      rw [abs_neg, abs_of_nonneg (hR y hy).1.1, add_sub_cancel_left]
      exact hsmall y hy
    · rw [crossChart_under e hy ht] at h
      obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (hinj (show ((1 / 2 - crossScale * y, t) : ℝ × ℝ) ∈ _
        from ⟨⟨le_trans (by norm_num) (hR y hy).2.1, (hR y hy).2.2⟩, ht⟩)
        (show ((x, s) : ℝ × ℝ) ∈ _ from ⟨hx, hs⟩) h)
      rw [abs_of_nonneg (hR y hy).2.1, sub_sub_cancel_left, abs_neg]
      exact hsmall y hy
  · intro h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at h1 h2
      have hy : (1 / 2 - x) / crossScale ∈ Icc (-3 : ℝ) 3 := by
        rw [mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc]
        constructor <;> linarith
      refine ⟨_, underRibbon_mem_standardBall (p := (_, s)) ⟨hy, hs⟩, ?_⟩
      rw [crossChart_under e hy hs, mul_div_cancel₀ _ hc.ne', sub_sub_cancel]
    · rw [abs_of_neg h0] at h1 h2
      have hy : (-x - 1 / 2) / crossScale ∈ Icc (-3 : ℝ) 3 := by
        rw [mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc]
        constructor <;> linarith
      refine ⟨_, overRibbon_mem_standardBall (p := (_, s)) ⟨hy, hs⟩, ?_⟩
      rw [crossChart_over he hy hs, mul_div_cancel₀ _ hc.ne', add_sub_cancel, neg_neg]

/-- **The turned band is the standard crossing in the chart.** -/
theorem turned_inter_crossChart {e : ℝ} (he : |e| = 1) :
    turnedBand e '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∩ crossChart '' standardBall =
      crossChart '' (ribbonCrossing ∩ standardBall) := by
  rw [ribbonCrossing_inter_standardBall]
  ext q
  constructor
  · rintro ⟨⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩, p, hp, h⟩
    exact ⟨p, mem_ribbons_of_crossChart_eq he hp hs h, h⟩
  · rintro ⟨_, ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩, rfl⟩
    · refine ⟨⟨(-(1 / 2 + crossScale * y), t), ⟨?_, ht⟩, (crossChart_over he hy ht).symm⟩,
        mem_image_of_mem _ (overRibbon_mem_standardBall ⟨hy, ht⟩)⟩
      simp only [crossScale]
      constructor <;> linarith [hy.1, hy.2]
    · refine ⟨⟨(1 / 2 - crossScale * y, t), ⟨?_, ht⟩, (crossChart_under e hy ht).symm⟩,
        mem_image_of_mem _ (underRibbon_mem_standardBall ⟨hy, ht⟩)⟩
      simp only [crossScale]
      constructor <;> linarith [hy.1, hy.2]

/-! ### The turning ribbons -/

/-- The four turning ribbons in the chart. -/
theorem crossChart_turnRibbon {θ s : ℝ} (hθ : θ ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    crossChart (turnRibbon 3 0 (θ, s)) = polarAt (1 / 2 + crossScale * smoothAbs θ)
        (π / 2 + turnAngle θ) (turnHeight θ + s / 4) ∧
      crossChart (turnRibbon 2 1 (θ, s)) = polarAt (1 / 2 - crossScale * smoothAbs θ)
        (π / 2 + turnAngle θ) (-turnHeight θ + s / 4) ∧
      crossChart (turnRibbon 3 2 (θ, s)) = polarAt (1 / 2 - crossScale * θ)
        (π / 2 - bendAngle θ) (turnHeight θ + s / 4) ∧
      crossChart (turnRibbon 0 1 (θ, s)) = polarAt (1 / 2 - crossScale * θ)
        (π / 2 + bendAngle θ) (-turnHeight θ + s / 4) := by
  have hu : (smoothAbs θ + θ) / 2 = upLeg θ := by rw [upLeg, add_comm]
  have hd : (smoothAbs θ - θ) / 2 = -downLeg θ := by
    rw [downLeg]
    ring
  have hN : |turnHeight θ| ≤ 1 := abs_turnHeight_le θ
  have hball : ∀ d d' : Fin 4, d' = d + 1 ∨ d' = d + 3 → turnRibbon d d' (θ, s) ∈ standardBall :=
    fun d d' h => (turnRibbon_mem_standardBall_iff h hs).2 (abs_le.2 hθ)
  have hsum := legs_sum θ
  have hsub := legs_sub θ
  have coord : ∀ d d' : Fin 4, turnRibbon d d' (θ, s) 0 =
      -downLeg θ * (KauffmanSphere.axis d).1 + upLeg θ * (KauffmanSphere.axis d').1 ∧
    turnRibbon d d' (θ, s) 1 =
      -downLeg θ * (KauffmanSphere.axis d).2 + upLeg θ * (KauffmanSphere.axis d').2 ∧
    turnRibbon d d' (θ, s) 2 = s / 4 := fun d d' => by
    rw [← hu, ← hd]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨c0, c1, c2⟩ := coord 3 0
    simp [KauffmanSphere.axis] at c0 c1
    rw [crossChart_of_mem (hball 3 0 (Or.inl (by decide))), c0, c1, c2, hsub,
      show s / 4 + hill (downLeg θ) - hill (upLeg θ) = turnHeight θ + s / 4 by
        rw [turnHeight]; ring,
      squashLine_standing hN hs, turnAngle]
  · obtain ⟨c0, c1, c2⟩ := coord 2 1
    simp [KauffmanSphere.axis] at c0 c1
    rw [crossChart_of_mem (hball 2 1 (Or.inr (by decide))), c0, c1, c2,
      show downLeg θ - upLeg θ = -smoothAbs θ by linarith, mul_neg, ← sub_eq_add_neg,
      show s / 4 + hill (upLeg θ) - hill (downLeg θ) = -turnHeight θ + s / 4 by
        rw [turnHeight]; ring,
      squashLine_standing (by rwa [abs_neg]) hs, turnAngle,
      add_comm (crossAngle (crossScale * downLeg θ))]
  · obtain ⟨c0, c1, c2⟩ := coord 3 2
    simp [KauffmanSphere.axis] at c0 c1
    rw [crossChart_of_mem (hball 3 2 (Or.inr (by decide))), c0, c1, c2,
      show -upLeg θ - downLeg θ = -θ by linarith, mul_neg, ← sub_eq_add_neg, hill_neg,
      show s / 4 + hill (downLeg θ) - hill (upLeg θ) = turnHeight θ + s / 4 by
        rw [turnHeight]; ring,
      squashLine_standing hN hs, mul_neg, crossAngle_neg, bendAngle]
    congr 1
    ring
  · obtain ⟨c0, c1, c2⟩ := coord 0 1
    simp [KauffmanSphere.axis] at c0 c1
    rw [crossChart_of_mem (hball 0 1 (Or.inl (by decide))), c0, c1, c2,
      show -downLeg θ - upLeg θ = -θ by linarith, mul_neg, ← sub_eq_add_neg, hill_neg,
      show s / 4 + hill (upLeg θ) - hill (downLeg θ) = -turnHeight θ + s / 4 by
        rw [turnHeight]; ring,
      squashLine_standing (by rwa [abs_neg]) hs, mul_neg, crossAngle_neg, bendAngle]
    congr 1
    ring

/-! ### The pieces outside the chart -/

theorem outerBand_eq_turnedBand {e : ℝ} (he : |e| = 1) {x : ℝ} (s : ℝ) (hx : 17 / 32 ≤ |x|) :
    outerBand (x, s) = turnedBand e (x, s) := by
  have hc := crossScale_pos
  rw [outerBand]
  rcases le_abs.1 hx with h | h
  · have e1 := outerTime_of_ge h
    have hT : outerTime x ≤ -(3 / 2) := by
      rw [e1, div_le_iff₀ hc, crossScale]
      linarith
    rw [turnedBand_of_ge e s (by linarith), outerRadius_of_le hx, abs_of_nonneg (by linarith),
      turnHeight_of_le hT, turnAngle_of_abs_ge (le_abs.2 (Or.inr (by linarith))), e1,
      mul_div_cancel₀ _ hc.ne', show (1 / 2 : ℝ) - x = -(x - 1 / 2) by ring, crossAngle_neg,
      ← sub_eq_add_neg]
  · have e1 := outerTime_of_le (x := x) (by linarith)
    have hT : 3 / 2 ≤ outerTime x := by
      rw [e1]
      exact div_crossScale_ge (by linarith)
    rw [turnedBand_of_le he s (by linarith), outerRadius_of_le hx, abs_of_nonpos (by linarith),
      turnHeight_of_ge hT, turnAngle_of_abs_ge (le_abs.2 (Or.inl hT)), e1,
      mul_div_cancel₀ _ hc.ne']

theorem innerLoop_add_int {e : ℝ} (he : |e| = 1) (u s : ℝ) (k : ℤ) :
    innerLoop e (u + k, s) = innerLoop e (u, s) := by
  have h1 := periodic_loopRadius.int_mul k u
  have h2 := periodic_loopHeight.int_mul k u
  rw [mul_one] at h1 h2
  have h3 : ∀ (n : ℤ) (w : ℝ), loopAngle e (w + n) = loopAngle e w + n * -(2 * loopShift e) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro w
      rw [show w + ((i + 1 : ℤ) : ℝ) = (w + (i : ℤ)) + 1 by push_cast; ring, loopAngle_add_one, ih]
      push_cast
      ring
    | pred i ih =>
      intro w
      have := loopAngle_add_one e (w + ((-i - 1 : ℤ) : ℝ))
      rw [show w + ((-i - 1 : ℤ) : ℝ) + 1 = w + ((-i : ℤ) : ℝ) by push_cast; ring, ih] at this
      push_cast at this ⊢
      linarith
  simp only [innerLoop, h1, h2, h3]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, k * -(2 * loopShift e) = m * (2 * π) := by
    rcases abs_eq_one_iff he with rfl | rfl
    · exact ⟨-k, by rw [loopShift]; push_cast; ring⟩
    · exact ⟨0, by rw [loopShift]; push_cast; ring⟩
  rw [hm, ← add_assoc, polarAt_add_two_pi]

/-- Away from the crossing the loop is the turned band. -/
theorem innerLoop_eq_turnedBand {e : ℝ} (he : |e| = 1) {x : ℝ} (s : ℝ)
    (hx : |x| ≤ 1 / 2 - 3 / 128) : innerLoop e (x, s) = turnedBand e (x, s) := by
  have hc := crossScale_pos
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  rcases lt_or_ge |x| (3 / 8) with h | h
  · obtain ⟨e1, e2, e3⟩ := (loop_cases e).1 h
    simp only [innerLoop, turnedBand, e1, e2, e3, loopMiddle, loopBase, resAngle]
    congr 1
    ring
  · rcases le_abs.1 h with h' | h'
    · have hv : |x - 1 / 2| < 3 / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
      obtain ⟨e1, e2, e3⟩ := (loop_cases e).2 hv
      have hT : (x - 1 / 2) / crossScale ≤ -(3 / 2) := by
        rw [div_le_iff₀ hc, crossScale]
        linarith
      have hT' : 3 / 2 ≤ |(x - 1 / 2) / crossScale| := le_abs.2 (Or.inr (by linarith))
      rw [turnedBand_of_ge e s (by linarith)]
      simp only [innerLoop, e1, e2, e3, smoothAbs_eq_abs_of_le hT', turnHeight_of_le hT,
        turnAngle_of_abs_ge hT', mul_div_cancel₀ _ hc.ne', loopBase, loopShift]
      rw [abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne', abs_of_nonpos (by linarith)]
      congr 1 <;> ring
    · have hv : |x + 1 - 1 / 2| < 3 / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
      obtain ⟨e1, e2, e3⟩ := (loop_cases e).2 hv
      have hT : 3 / 2 ≤ (x + 1 - 1 / 2) / crossScale := div_crossScale_ge (by linarith)
      have hT' : 3 / 2 ≤ |(x + 1 - 1 / 2) / crossScale| := le_abs.2 (Or.inl hT)
      rw [← innerLoop_add_int he x s 1, turnedBand_of_le he s (by linarith)]
      simp only [innerLoop, Int.cast_one, e1, e2, e3, smoothAbs_eq_abs_of_le hT',
        turnHeight_of_ge hT, turnAngle_of_abs_ge hT', mul_div_cancel₀ _ hc.ne', loopBase,
        loopShift]
      rw [abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne', abs_of_nonneg (by linarith),
        show x + 1 - 1 / 2 = -(-x - 1 / 2) by ring, crossAngle_neg]
      congr 1 <;> ring

/-- Near the crossing the loop is a turning ribbon. -/
theorem innerLoop_eq_crossChart {e : ℝ} {v s : ℝ} (hv : |v| ≤ 3 * crossScale)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    innerLoop e (1 / 2 + v, s) = crossChart (turnRibbon 2 1 (-(v / crossScale), s)) := by
  have hc := crossScale_pos
  have ht : -(v / crossScale) ∈ Icc (-3 : ℝ) 3 := by
    obtain ⟨a, b⟩ := abs_le.1 hv
    rw [mem_Icc, neg_le_neg_iff, neg_le, div_le_iff₀ hc, le_div_iff₀ hc]
    constructor <;> linarith
  obtain ⟨e1, e2, e3⟩ := (loop_cases e (u := 1 / 2 + v)).2 (by
    rw [add_sub_cancel_left]
    exact lt_of_le_of_lt hv (by rw [crossScale]; norm_num))
  rw [(crossChart_turnRibbon ht hs).2.1, smoothAbs_neg, turnAngle_neg, turnHeight_neg, neg_neg]
  simp only [innerLoop, e1, e2, e3, add_sub_cancel_left, loopBase, loopShift]
  congr 1
  ring

/-- Near the crossing the outer band is a turning ribbon. -/
theorem outerBand_eq_crossChart {x s : ℝ} (hx : |outerTime x| ≤ 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    outerBand (x, s) = crossChart (turnRibbon 3 0 (outerTime x, s)) := by
  rw [(crossChart_turnRibbon (abs_le.1 hx) hs).1]
  rfl

/-- Outside the chart the bending band is the turned band, read backwards inside. -/
theorem bendBand_eq_turnedBand {e : ℝ} (he : |e| = 1) {x : ℝ} (s : ℝ)
    (hx : 3 / 128 ≤ |(|x| - 1 / 2)|) :
    bendBand e (x, s) = turnedBand e (if |x| ≤ 1 / 2 then -x else x, s) := by
  have hc := crossScale_pos
  obtain ⟨k, hk⟩ : ∃ k : ℤ, e * π + π = k * (2 * π) := by
    rcases abs_eq_one_iff he with rfl | rfl
    · exact ⟨1, by push_cast; ring⟩
    · exact ⟨0, by push_cast; ring⟩
  rcases le_abs.1 hx with h | h
  · -- outside
    rw [if_neg (by linarith)]
    have hr : innerRadius x = |x| := innerRadius_of_le (by linarith)
    have hT : bendTime x ≤ -(3 / 2) := by
      rw [bendTime, hr, div_le_iff₀ hc, crossScale]
      linarith
    simp only [bendBand, bendTurn, bendHeight, turnHeight_of_le hT,
      bendAngle_of_abs_ge (le_abs.2 (Or.inr (show 3 / 2 ≤ -bendTime x by linarith))),
      abs_of_nonpos (show bendTime x ≤ 0 by linarith)]
    rw [bendTime, hr, mul_neg, mul_div_cancel₀ _ hc.ne', neg_sub]
    rcases le_abs.1 (show 1 / 2 + 3 / 128 ≤ |x| by linarith) with h' | h'
    · rw [turnedBand_of_ge e s (by linarith), middleStep_of_ge (by linarith),
        abs_of_nonneg (by linarith)]
      congr 1 <;> ring
    · rw [turnedBand_of_le he s (by linarith), middleStep_of_le (by linarith),
        abs_of_nonpos (by linarith),
        ← polarAt_add_two_pi (-x) (π / 2 + crossAngle (-x - 1 / 2)) (1 + s / 4) (-k)]
      congr 1
      · push_cast
        linarith
      · ring
  · -- inside
    rw [if_pos (by linarith)]
    have hr := innerRadius_le (r := |x| ⊔ (1 / 8)) le_sup_right le_sup_left (x := x)
    have hr' : innerRadius x ≤ 1 / 2 - 3 / 128 := hr.trans (sup_le (by linarith) (by norm_num))
    have hT : 3 / 2 ≤ bendTime x := div_crossScale_ge (by linarith)
    simp only [bendBand, turnedBand, innerRadius_neg, middleStep_neg, neg_neg, bendTurn,
      bendHeight, turnHeight_of_ge hT, mul_one]
    rw [← polarAt_add_two_pi (innerRadius x) (resAngle e (-x) + spiralTurn (-x))
      (middleStep x + s / 4) (-k)]
    congr 1
    have hG : bendAngle (bendTime x) = crossAngle (1 / 2 - innerRadius x) := by
      rw [bendAngle_of_abs_ge (le_abs.2 (Or.inl hT)), abs_of_nonneg (by linarith), bendTime,
        mul_div_cancel₀ _ hc.ne']
    rw [hG, resAngle, middleStep_neg]
    push_cast
    rcases le_or_gt |x| (1 / 4) with hq | hq
    · have hr4 := innerRadius_le (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4) hq
      rw [crossAngle_of_ge (by linarith), spiralTurn_of_abs_le (by rwa [abs_neg])]
      linarith
    · rw [innerRadius_of_le (by linarith)]
      rcases lt_abs.1 hq with hq | hq
      · rw [spiralTurn_of_nonpos (show -x ≤ 0 by linarith), middleStep_of_ge (by linarith),
          abs_of_nonneg (by linarith), neg_neg, show (1 / 2 : ℝ) - x = -(x - 1 / 2) by ring,
          crossAngle_neg]
        linarith
      · rw [spiralTurn_of_nonneg (show 0 ≤ -x by linarith), middleStep_of_le (by linarith),
          abs_of_nonpos (by linarith), show (1 / 2 : ℝ) - -x = -(-x - 1 / 2) by ring,
          crossAngle_neg]
        linarith

/-- Near the crossing the bending band is one of two turning ribbons. -/
theorem bendBand_eq_crossChart {e : ℝ} (he : |e| = 1) {x s : ℝ}
    (hx : |(|x| - 1 / 2)| ≤ 3 * crossScale) (hs : s ∈ Icc (-1 : ℝ) 1) :
    bendBand e (x, s) = crossChart
      (if 0 ≤ x then turnRibbon 3 2 ((1 / 2 - |x|) / crossScale, s)
        else turnRibbon 0 1 ((1 / 2 - |x|) / crossScale, s)) := by
  have hc := crossScale_pos
  have hc' := crossScale
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  simp only [crossScale] at h1 h2
  have hr : innerRadius x = |x| := innerRadius_of_le (by linarith)
  have ht : bendTime x = (1 / 2 - |x|) / crossScale := by rw [bendTime, hr]
  have htm : (1 / 2 - |x|) / crossScale ∈ Icc (-3 : ℝ) 3 := by
    rw [mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc, crossScale]
    constructor <;> linarith
  obtain ⟨-, -, c2, c3⟩ := crossChart_turnRibbon htm hs
  rw [mul_div_cancel₀ _ hc.ne', sub_sub_cancel] at c2 c3
  split_ifs with h0
  · rw [abs_of_nonneg h0] at h1 h2
    rw [c2]
    simp only [bendBand, bendTurn, bendHeight, hr, ht, middleStep_of_ge (show 1 / 8 ≤ x by
      linarith)]
    congr 1 <;> ring
  · rw [abs_of_nonpos (not_le.1 h0).le] at h1 h2
    rw [c3]
    simp only [bendBand, bendTurn, bendHeight, hr, ht, middleStep_of_le (show x ≤ -(1 / 8) by
      linarith)]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, e * π + π = k * (2 * π) := by
      rcases abs_eq_one_iff he with rfl | rfl
      · exact ⟨1, by push_cast; ring⟩
      · exact ⟨0, by push_cast; ring⟩
    rw [← polarAt_add_two_pi |x| (π / 2 + bendAngle ((1 / 2 - |x|) / crossScale)) _ (-k)]
    congr 1
    · push_cast
      linarith
    · ring

/-! ### The two smoothings -/

/-- **The `A`-smoothing of the turned band is the outer band and the loop.** -/
theorem turned_picture_A {e : ℝ} (he : |e| = 1) :
    turnedBand e '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) \ crossChart '' standardBall ∪
        crossChart '' (ribbonASmoothing ∩ standardBall) =
      outerBand '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        innerLoop e '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
  have hc := crossScale_pos
  rw [ribbonASmoothing_inter_standardBall, image_union]
  refine Subset.antisymm (union_subset ?_ (union_subset ?_ ?_)) (union_subset ?_ ?_)
  · rintro _ ⟨⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩, hn⟩
    rw [turnedBand_mem_crossChart_iff he hx hs, not_le, crossScale] at hn
    rcases lt_abs.1 hn with h | h
    · exact Or.inl ⟨(x, s), ⟨hx, hs⟩, outerBand_eq_turnedBand he s (by linarith)⟩
    · exact Or.inr ⟨(x, s), ⟨trivial, hs⟩, innerLoop_eq_turnedBand he s (by linarith)⟩
  · rintro _ ⟨_, ⟨⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩, rfl⟩
    have hm : |-(crossScale * θ)| ≤ 3 * crossScale := by
      rw [abs_neg, abs_mul, abs_of_pos hc, mul_comm 3]
      exact mul_le_mul_of_nonneg_left (abs_le.2 hθ) hc.le
    refine Or.inr ⟨(1 / 2 + -(crossScale * θ), s), ⟨trivial, hs⟩, ?_⟩
    rw [innerLoop_eq_crossChart hm hs, neg_div, neg_neg, mul_div_cancel_left₀ _ hc.ne']
  · rintro _ ⟨_, ⟨⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩, rfl⟩
    have h3 : outerTime (35 / 64) = -3 ∧ outerTime (-(35 / 64)) = 3 := by
      have : outerTime (35 / 64) = -3 := by
        rw [outerTime_of_ge (by norm_num), crossScale]
        norm_num
      exact ⟨this, by rw [outerTime_neg, this, neg_neg]⟩
    obtain ⟨x, hx, hxe⟩ : θ ∈ outerTime '' Icc (-(35 / 64)) (35 / 64) :=
      intermediate_value_Icc' (by norm_num) contDiff_outerTime.continuous.continuousOn
        (by rwa [h3.1, h3.2])
    refine Or.inl ⟨(x, s), ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hs⟩, ?_⟩
    rw [outerBand_eq_crossChart (by rw [hxe]; exact abs_le.2 hθ) hs, hxe]
  · rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    rcases le_or_gt |outerTime x| 3 with h | h
    · rw [outerBand_eq_crossChart h hs]
      exact Or.inr (Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ⟨abs_le.1 h, hs⟩)))
    · have h' : 17 / 32 < |x| := by
        by_contra hle
        linarith [abs_outerTime_le (not_lt.1 hle)]
      rw [outerBand_eq_turnedBand he s h'.le]
      refine Or.inl ⟨⟨_, ⟨hx, hs⟩, rfl⟩, ?_⟩
      rw [turnedBand_mem_crossChart_iff he hx hs, not_le]
      have hT : |outerTime x| = (|x| - 1 / 2) / crossScale := by
        rcases lt_abs.1 h' with h'' | h''
        · rw [outerTime_of_ge h''.le, abs_div, abs_of_pos hc, abs_of_nonneg (show 0 ≤ x by linarith),
            abs_of_nonpos (show 1 / 2 - x ≤ 0 by linarith), neg_sub]
        · rw [outerTime_of_le (show x ≤ -(17 / 32) by linarith), abs_div, abs_of_pos hc,
            abs_of_nonpos (show x ≤ 0 by linarith), abs_of_nonneg (show 0 ≤ -x - 1 / 2 by linarith)]
      rw [hT, lt_div_iff₀ hc] at h
      rw [abs_of_nonneg (show 0 ≤ |x| - 1 / 2 by linarith)]
      exact h
  · rintro _ ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
    obtain ⟨k, x, hx, rfl⟩ : ∃ (k : ℤ) (x : ℝ), x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ u = x + k :=
      ⟨⌊u + 1 / 2⌋, u - ⌊u + 1 / 2⌋, ⟨by linarith [Int.floor_le (u + 1 / 2)],
        by linarith [Int.lt_floor_add_one (u + 1 / 2)]⟩, by ring⟩
    rw [innerLoop_add_int he]
    have hxR : x ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rcases lt_or_ge |x| (1 / 2 - 3 * crossScale) with h | h
    · rw [innerLoop_eq_turnedBand he s (by simp only [crossScale] at h; linarith)]
      refine Or.inl ⟨⟨(x, s), ⟨hxR, hs⟩, rfl⟩, ?_⟩
      rw [turnedBand_mem_crossChart_iff he hxR hs, not_le]
      exact lt_abs.2 (Or.inr (by linarith))
    · obtain ⟨v, j, hv, hxv⟩ : ∃ (v : ℝ) (j : ℤ), |v| ≤ 3 * crossScale ∧ x = 1 / 2 + v + j := by
        rcases le_abs.1 h with h' | h'
        · exact ⟨x - 1 / 2, 0, abs_le.2 ⟨by linarith, by linarith [hx.2]⟩, by simp⟩
        · exact ⟨x + 1 / 2, -1, abs_le.2 ⟨by linarith [hx.1], by linarith⟩, by push_cast; ring⟩
      rw [hxv, innerLoop_add_int he, innerLoop_eq_crossChart hv hs]
      refine Or.inr (Or.inl (mem_image_of_mem _ (mem_image_of_mem _ ⟨?_, hs⟩)))
      obtain ⟨a, b⟩ := abs_le.1 hv
      rw [mem_Icc, neg_le_neg_iff, neg_le, div_le_iff₀ hc, le_div_iff₀ hc]
      constructor <;> linarith

/-- **The `B`-smoothing of the turned band is the bending band.** -/
theorem turned_picture_B {e : ℝ} (he : |e| = 1) :
    turnedBand e '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) \ crossChart '' standardBall ∪
        crossChart '' (ribbonBSmoothing ∩ standardBall) =
      bendBand e '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  have hc := crossScale_pos
  rw [ribbonBSmoothing_inter_standardBall, image_union]
  refine Subset.antisymm (union_subset ?_ (union_subset ?_ ?_)) ?_
  · rintro _ ⟨⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩, hn⟩
    rw [turnedBand_mem_crossChart_iff he hx hs, not_le] at hn
    have hw : 3 / 128 ≤ |(|x| - 1 / 2)| := by
      simp only [crossScale] at hn
      linarith
    rcases le_or_gt |x| (1 / 2) with h | h
    · refine ⟨(-x, s), ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, hs⟩, ?_⟩
      rw [bendBand_eq_turnedBand he s (by rwa [abs_neg]), if_pos (by rwa [abs_neg]), neg_neg]
    · exact ⟨(x, s), ⟨hx, hs⟩, by rw [bendBand_eq_turnedBand he s hw, if_neg (not_le.2 h)]⟩
  · rintro _ ⟨_, ⟨⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩, rfl⟩
    have h0 : 0 < 1 / 2 - crossScale * θ := by
      rw [crossScale]
      linarith [hθ.2]
    refine ⟨(1 / 2 - crossScale * θ, s), ⟨⟨by linarith, ?_⟩, hs⟩, ?_⟩
    · simp only [crossScale]
      linarith [hθ.1]
    rw [bendBand_eq_crossChart he _ hs, if_pos h0.le, abs_of_pos h0, sub_sub_cancel,
      mul_div_cancel_left₀ _ hc.ne']
    rw [abs_of_pos h0, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hc, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (abs_le.2 hθ) hc.le
  · rintro _ ⟨_, ⟨⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩, rfl⟩
    have h0 : 0 < 1 / 2 - crossScale * θ := by
      rw [crossScale]
      linarith [hθ.2]
    refine ⟨(-(1 / 2 - crossScale * θ), s), ⟨⟨?_, by linarith⟩, hs⟩, ?_⟩
    · simp only [crossScale]
      linarith [hθ.1]
    rw [bendBand_eq_crossChart he _ hs, if_neg (by linarith), abs_neg, abs_of_pos h0,
      sub_sub_cancel, mul_div_cancel_left₀ _ hc.ne']
    rw [abs_neg, abs_of_pos h0, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hc, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (abs_le.2 hθ) hc.le
  · rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    rcases le_or_gt |(|x| - 1 / 2)| (3 * crossScale) with h | h
    · rw [bendBand_eq_crossChart he h hs]
      have htm : (1 / 2 - |x|) / crossScale ∈ Icc (-3 : ℝ) 3 := by
        obtain ⟨a, b⟩ := abs_le.1 h
        rw [mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc]
        constructor <;> linarith
      split_ifs with h0
      · exact Or.inr (Or.inl (mem_image_of_mem _ (mem_image_of_mem _ ⟨htm, hs⟩)))
      · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ⟨htm, hs⟩)))
    · rw [bendBand_eq_turnedBand he s (by simp only [crossScale] at h; linarith)]
      have hy : (if |x| ≤ 1 / 2 then -x else x) ∈ Icc (-3 : ℝ) 3 := by
        split_ifs
        · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
        · exact hx
      refine Or.inl ⟨⟨(_, s), ⟨hy, hs⟩, rfl⟩, ?_⟩
      rw [turnedBand_mem_crossChart_iff he hy hs, not_le]
      split_ifs
      · rwa [abs_neg]
      · exact h

end Skein.RogerYang.Quantum
