/-
The regions of two crossing circles in the plane.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.Links5.ChartCircle

/-!
# Two crossing circles in the plane

The circles of radius `2` about `-3` and about `0` cut the disc of radius `8` about `0` into four
regions: a lens, two lunes and the rest.  Each of them is connected.

## Main results

* `Published5.TwoDiscs.isPreconnected_lune`, `Published5.TwoDiscs.isPreconnected_lune'`,
  `Published5.TwoDiscs.isPreconnected_outer`.
* `Published5.TwoDiscs.exists_side`: the two sides of an axis.
-/

open Set Metric

namespace Published5.TwoDiscs

theorem mem_ball_iff {c : ℝ} {r : ℝ} (hr : 0 < r) {w : ℂ} :
    w ∈ ball (c : ℂ) r ↔ (w.re - c) ^ 2 + w.im ^ 2 < r ^ 2 := by
  rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

theorem mem_closedBall_iff {c : ℝ} {r : ℝ} (hr : 0 < r) {w : ℂ} :
    w ∈ closedBall (c : ℂ) r ↔ (w.re - c) ^ 2 + w.im ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall_iff_norm, ← sq_le_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm,
    Complex.normSq_apply]
  simp [sq]

/-- The points of a segment, by their coordinates. -/
theorem exists_of_mem_segment {a b w : ℂ} (h : w ∈ segment ℝ a b) : ∃ θ ∈ Icc (0 : ℝ) 1,
    w.re = (1 - θ) * a.re + θ * b.re ∧ w.im = (1 - θ) * a.im + θ * b.im := by
  rw [segment_eq_image] at h
  obtain ⟨θ, hθ, rfl⟩ := h
  exact ⟨θ, hθ, by simp, by simp⟩

/-- Two segments that follow each other form a connected set. -/
theorem isPreconnected_segments (a b c : ℂ) : IsPreconnected (segment ℝ a b ∪ segment ℝ b c) :=
  (convex_segment _ _).isPreconnected.union _ (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    (convex_segment _ _).isPreconnected

/-- The lune inside the first circle and outside the second one. -/
def lune : Set ℂ := ball ((-3 : ℝ) : ℂ) 2 \ closedBall ((0 : ℝ) : ℂ) 2

theorem mem_lune {w : ℂ} : w ∈ lune ↔ (w.re + 3) ^ 2 + w.im ^ 2 < 4 ∧ 4 < w.re ^ 2 + w.im ^ 2 := by
  rw [lune, mem_sdiff, mem_ball_iff two_pos, mem_closedBall_iff two_pos, not_le]
  norm_num

/-- A lune is connected: its points move horizontally to the vertical diameter. -/
theorem isPreconnected_lune : IsPreconnected lune := by
  refine isPreconnected_of_forall (-3) fun y hy => ?_
  rw [mem_lune] at hy
  refine ⟨_, ?_, Or.inr (right_mem_segment ℝ _ _), Or.inl (left_mem_segment ℝ _ _),
    isPreconnected_segments y ⟨-3, y.im⟩ (-3)⟩
  rintro w (h | h) <;> obtain ⟨θ, ⟨h0, h1⟩, hr, hi⟩ := exists_of_mem_segment h <;>
    rw [mem_lune, hr, hi] <;> simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
      Complex.im_ofNat]
  · have hy0 : y.re < 0 := by nlinarith
    have e : (1 - θ) * y.re + θ * -3 + 3 = (1 - θ) * (y.re + 3) := by ring
    have e' : (1 - θ) * y.im + θ * y.im = y.im := by ring
    rw [e, e']
    refine ⟨by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (y.re + 3)], ?_⟩
    rcases le_total y.re (-3) with h3 | h3
    · have : (1 - θ) * y.re + θ * -3 ≤ -3 := by nlinarith
      nlinarith [sq_nonneg y.im]
    · have : (1 - θ) * y.re + θ * -3 ≤ y.re := by nlinarith
      nlinarith [sq_nonneg y.im]
  · have e : (1 - θ) * -3 + θ * -3 = -3 := by ring
    rw [e]
    have : ((1 - θ) * y.im + θ * -0) ^ 2 ≤ y.im ^ 2 := by
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg y.im]
    exact ⟨by nlinarith [sq_nonneg (y.re + 3)], by nlinarith [sq_nonneg ((1 - θ) * y.im + θ * -0)]⟩

/-- The other lune, inside the second circle and outside the first one. -/
theorem isPreconnected_lune' :
    IsPreconnected (ball ((0 : ℝ) : ℂ) 2 \ closedBall ((-3 : ℝ) : ℂ) 2) := by
  have e : ball ((0 : ℝ) : ℂ) 2 \ closedBall ((-3 : ℝ) : ℂ) 2 = (fun w => -3 - w) '' lune := by
    ext w
    rw [mem_sdiff, mem_ball_iff two_pos, mem_closedBall_iff two_pos, not_le]
    constructor
    · refine fun hw => ⟨-3 - w, mem_lune.2 ?_, by ring⟩
      simp only [Complex.sub_re, Complex.neg_re, Complex.sub_im, Complex.neg_im, Complex.re_ofNat,
        Complex.im_ofNat]
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · rintro ⟨v, hv, rfl⟩
      rw [mem_lune] at hv
      simp only [Complex.sub_re, Complex.neg_re, Complex.sub_im, Complex.neg_im, Complex.re_ofNat,
        Complex.im_ofNat]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rw [e]
  exact isPreconnected_lune.image _ (by fun_prop)

/-- The region outside both circles. -/
def outer : Set ℂ :=
  ball ((0 : ℝ) : ℂ) 8 \ (closedBall ((-3 : ℝ) : ℂ) 2 ∪ closedBall ((0 : ℝ) : ℂ) 2)

theorem mem_outer {w : ℂ} : w ∈ outer ↔ w.re ^ 2 + w.im ^ 2 < 64 ∧
    4 < (w.re + 3) ^ 2 + w.im ^ 2 ∧ 4 < w.re ^ 2 + w.im ^ 2 := by
  rw [outer, mem_sdiff, mem_ball_iff (by norm_num), mem_union, mem_closedBall_iff two_pos,
    mem_closedBall_iff two_pos, not_or, not_le, not_le]
  norm_num

/-- The outer region is connected: its points move vertically to a round annulus. -/
theorem isPreconnected_outer : IsPreconnected outer := by
  have hA : IsPreconnected (ball ((0 : ℝ) : ℂ) 8 \ closedBall ((0 : ℝ) : ℂ) 5) :=
    isPreconnected_ball_sdiff_closedBall _ (by norm_num)
  have mem : ∀ {w : ℂ}, w ∈ ball ((0 : ℝ) : ℂ) 8 \ closedBall ((0 : ℝ) : ℂ) 5 ↔
      w.re ^ 2 + w.im ^ 2 < 64 ∧ 25 < w.re ^ 2 + w.im ^ 2 := fun {w} => by
    rw [mem_sdiff, mem_ball_iff (by norm_num), mem_closedBall_iff (by norm_num), not_le]
    norm_num
  have hsub : ball ((0 : ℝ) : ℂ) 8 \ closedBall ((0 : ℝ) : ℂ) 5 ⊆ outer := fun w hw => by
    rw [mem] at hw
    exact mem_outer.2 ⟨hw.1, by nlinarith [sq_nonneg (w.re + 25 / 6)], by linarith⟩
  refine isPreconnected_of_forall 7 fun y hy => ?_
  have h7 : (7 : ℂ) ∈ ball ((0 : ℝ) : ℂ) 8 \ closedBall ((0 : ℝ) : ℂ) 5 := by
    rw [mem]
    norm_num
  by_cases hyA : y ∈ ball ((0 : ℝ) : ℂ) 8 \ closedBall ((0 : ℝ) : ℂ) 5
  · exact ⟨_, hsub, h7, hyA, hA⟩
  rw [mem_outer] at hy
  rw [mem, not_and, not_lt] at hyA
  have hy5 := hyA hy.1
  obtain ⟨s, hs, hθ⟩ : ∃ s : ℝ, s ^ 2 = 36 ∧ ∀ θ ∈ Icc (0 : ℝ) 1,
      y.im ^ 2 ≤ ((1 - θ) * y.im + θ * s) ^ 2 ∧ ((1 - θ) * y.im + θ * s) ^ 2 ≤ 36 := by
    have h5 : |y.im| ≤ 5 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y.re]) (by norm_num)
    obtain ⟨h5, h5'⟩ := abs_le.1 h5
    rcases le_total 0 y.im with h | h
    · refine ⟨6, by norm_num, fun θ ⟨h0, h1⟩ => ?_⟩
      have h2 : y.im ≤ (1 - θ) * y.im + θ * 6 := by nlinarith
      have h3 : (1 - θ) * y.im + θ * 6 ≤ 6 := by nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
    · refine ⟨-6, by norm_num, fun θ ⟨h0, h1⟩ => ?_⟩
      have h2 : (1 - θ) * y.im + θ * -6 ≤ y.im := by nlinarith
      have h3 : -6 ≤ (1 - θ) * y.im + θ * -6 := by nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨_, union_subset hsub ?_, Or.inl h7, Or.inr (left_mem_segment ℝ y ⟨y.re, s⟩),
    hA.union ⟨y.re, s⟩ ?_ (right_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected⟩
  · intro w h
    obtain ⟨θ, h01, hr, hi⟩ := exists_of_mem_segment h
    have hr' : w.re = y.re := by rw [hr]; ring
    have h1 := hθ θ h01
    rw [mem_outer, hr', hi]
    exact ⟨by nlinarith [sq_nonneg y.im], by nlinarith, by nlinarith⟩
  · rw [mem]
    exact ⟨by nlinarith [sq_nonneg y.im], by nlinarith [sq_nonneg y.re]⟩

/-- A function on the unit disc that vanishes exactly on an axis and takes both signs has opposite
signs on the two sides of the axis. -/
theorem exists_side {g : ℂ → ℝ} (hg : ContinuousOn g (ball 0 1)) (L : ℂ →L[ℝ] ℝ)
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, g z = 0 ↔ L z = 0) (hneg : ∃ z ∈ ball (0 : ℂ) 1, g z < 0)
    (hpos : ∃ z ∈ ball (0 : ℂ) 1, 0 < g z) :
    ∃ e : ℤˣ, ∀ z ∈ ball (0 : ℂ) 1, L z ≠ 0 → 0 < ((e : ℤ) : ℝ) * (L z * g z) := by
  have key : ∀ {z w : ℂ}, z ∈ ball (0 : ℂ) 1 → w ∈ ball (0 : ℂ) 1 → 0 < L z * L w →
      0 < g z * g w := fun {z w} hz hw h =>
    FloerAnalysis.CornerChart.mul_pos_of_isPreconnected (G := ball 0 1 ∩ {u | 0 < (L z • L) u})
      ((convex_ball 0 1).inter
        (convex_halfSpace_gt (L z • L).toLinearMap.isLinear 0)).isPreconnected
      (hg.mono inter_subset_left)
      (fun u hu hu0 => (ne_of_gt hu.2) (show L z * L u = 0 by rw [(h0 u hu.1).1 hu0, mul_zero]))
      ⟨hz, mul_self_pos.2 (left_ne_zero_of_mul h.ne')⟩ ⟨hw, h⟩
  obtain ⟨z, hz, hzg⟩ := hneg
  obtain ⟨w, hw, hwg⟩ := hpos
  have hLz : L z ≠ 0 := fun h => hzg.ne ((h0 z hz).2 h)
  have hLw : L w ≠ 0 := fun h => hwg.ne' ((h0 w hw).2 h)
  have hneg : L z * L w < 0 := (mul_ne_zero hLz hLw).lt_or_gt.resolve_right fun h => by
    nlinarith [key hz hw h]
  have side : ∀ u ∈ ball (0 : ℂ) 1, (0 < L u * L w → 0 < g u) ∧ (0 < L u * L z → g u < 0) :=
    fun u hu => ⟨fun h => pos_of_mul_pos_left (key hu hw h) hwg.le, fun h => by
      nlinarith [key hu hz h]⟩
  rcases hLw.lt_or_gt with h | h
  · refine ⟨-1, fun u hu hLu => ?_⟩
    have hz0 : 0 < L z := pos_of_mul_neg_left hneg h.le
    rcases hLu.lt_or_gt with h' | h'
    · have := (side u hu).1 (mul_pos_of_neg_of_neg h' h)
      push_cast
      nlinarith
    · have := (side u hu).2 (mul_pos h' hz0)
      push_cast
      nlinarith
  · refine ⟨1, fun u hu hLu => ?_⟩
    have hz0 : L z < 0 := neg_of_mul_neg_left hneg h.le
    rcases hLu.lt_or_gt with h' | h'
    · have := (side u hu).2 (mul_pos_of_neg_of_neg h' hz0)
      push_cast
      nlinarith
    · have := (side u hu).1 (mul_pos h' h)
      push_cast
      nlinarith

end Published5.TwoDiscs
