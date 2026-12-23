/-
The two sides of the unit disc with two round holes on the vertical axis.
-/
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic

/-!
# The unit disc with two round holes on the vertical axis

Take away from the open unit disc the closed discs of radius `1 / 4` around the points `i / 2`
and `-i / 2`.  What is left is cut by the vertical axis into a left part and a right part, and
each of them is connected: it is the region between the graphs of two continuous functions of
the height `y`, for `-1 < y < 1`.  This is the picture of the multiplication tangle with its two
internal discs.

* `PlanarCurve.isPreconnected_between_graphs`: the region between the graphs of two continuous
  functions over an open interval is connected.
* `PlanarCurve.isPreconnected_twoDiscs_left`, `PlanarCurve.isPreconnected_twoDiscs_right`: the
  two parts in coordinates.
* `PlanarCurve.isPreconnected_ball_diff_twoDiscs_left`,
  `PlanarCurve.isPreconnected_ball_diff_twoDiscs_right`: the two parts as subsets of the open
  unit disc.
* `PlanarCurve.isPreconnected_ball_diff_twoDiscs`: the unit disc with the two holes is connected.
* `PlanarCurve.discChart c r hr`: the map `z ↦ r z + c`, which carries discs to discs, and
  `PlanarCurve.isPreconnected_quarter_ball_diff_twoDiscs`: the copy of the picture in the disc of
  radius `1 / 4` around `-i / 2`.
* `PlanarCurve.dist_axis`, `PlanarCurve.mem_closure_axis`: distances and closures along the
  vertical axis.
-/

open Set Metric

namespace PlanarCurve

/-- The region between the graphs of two continuous functions `l < m` of the height, over an
open interval of heights, is connected. -/
theorem isPreconnected_between_graphs {a b : ℝ} {l m : ℝ → ℝ} (hl : ContinuousOn l (Ioo a b))
    (hm : ContinuousOn m (Ioo a b)) (hlm : ∀ y ∈ Ioo a b, l y < m y) :
    IsPreconnected {z : ℂ | z.im ∈ Ioo a b ∧ l z.im < z.re ∧ z.re < m z.im} := by
  have hS : IsPreconnected (Ioo a b ×ˢ Ioo (0 : ℝ) 1) :=
    isPreconnected_Ioo.prod isPreconnected_Ioo
  have hfst : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Ioo a b ×ˢ Ioo (0 : ℝ) 1) (Ioo a b) :=
    fun p hp => hp.1
  have hg : ContinuousOn (fun p : ℝ × ℝ => l p.1 + p.2 * (m p.1 - l p.1))
      (Ioo a b ×ˢ Ioo (0 : ℝ) 1) :=
    (hl.comp continuousOn_fst hfst).add
      (continuousOn_snd.mul ((hm.comp continuousOn_fst hfst).sub (hl.comp continuousOn_fst hfst)))
  have hf : ContinuousOn
      (fun p : ℝ × ℝ => ((l p.1 + p.2 * (m p.1 - l p.1) : ℝ) : ℂ) + ((p.1 : ℝ) : ℂ) * Complex.I)
      (Ioo a b ×ˢ Ioo (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hg).add
      ((Complex.continuous_ofReal.comp_continuousOn continuousOn_fst).mul continuousOn_const)
  have himg : (fun p : ℝ × ℝ =>
      ((l p.1 + p.2 * (m p.1 - l p.1) : ℝ) : ℂ) + ((p.1 : ℝ) : ℂ) * Complex.I) ''
        (Ioo a b ×ˢ Ioo (0 : ℝ) 1) =
      {z : ℂ | z.im ∈ Ioo a b ∧ l z.im < z.re ∧ z.re < m z.im} := by
    ext z
    constructor
    · rintro ⟨⟨y, s⟩, ⟨hy, hs0, hs1⟩, rfl⟩
      have hd : 0 < m y - l y := sub_pos.2 (hlm y hy)
      have h1 : 0 < s * (m y - l y) := mul_pos hs0 hd
      have h2 : s * (m y - l y) < m y - l y := by nlinarith
      simp only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
        Complex.add_re, Complex.mul_re, sub_zero]
      exact ⟨hy, by linarith, by linarith⟩
    · rintro ⟨hy, h1, h2⟩
      have hd : 0 < m z.im - l z.im := sub_pos.2 (hlm _ hy)
      refine ⟨(z.im, (z.re - l z.im) / (m z.im - l z.im)),
        ⟨hy, div_pos (sub_pos.2 h1) hd, (div_lt_one hd).2 (by linarith)⟩, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
        rw [div_mul_cancel₀ _ hd.ne']
        ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  rw [← himg]
  exact hS.image _ hf

/-- The height of a point of the unit disc with negative abscissa, and its place between the
unit circle and the two holes. -/
theorem twoDiscs_left_iff (z : ℂ) :
    (z.re ^ 2 + z.im ^ 2 < 1 ∧ z.re < 0 ∧ 1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧
      1 / 16 < z.re ^ 2 + (z.im + 1 / 2) ^ 2) ↔
    z.im ∈ Ioo (-1 : ℝ) 1 ∧ -√(1 - z.im ^ 2) < z.re ∧
      z.re < -√(max 0 (1 / 16 - (|z.im| - 1 / 2) ^ 2)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hy : z.im ^ 2 < 1 := by nlinarith [sq_nonneg z.re]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
    · rw [neg_lt, Real.lt_sqrt (by linarith)]
      nlinarith
    · rw [lt_neg, Real.sqrt_lt' (by linarith)]
      refine max_lt (by nlinarith) ?_
      rcases abs_cases z.im with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  · rintro ⟨⟨hy1, hy2⟩, h1, h2⟩
    have hx : z.re < 0 := lt_of_lt_of_le h2 (neg_nonpos.2 (Real.sqrt_nonneg _))
    rw [neg_lt, Real.lt_sqrt (by linarith)] at h1
    rw [lt_neg, Real.sqrt_lt' (by linarith)] at h2
    have h3 := lt_of_le_of_lt (le_max_right 0 (1 / 16 - (|z.im| - 1 / 2) ^ 2)) h2
    refine ⟨by nlinarith, hx, ?_, ?_⟩ <;>
      rcases abs_cases z.im with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at h3 <;> nlinarith

/-- The left part of the unit disc with two holes, in coordinates, is connected. -/
theorem isPreconnected_twoDiscs_left :
    IsPreconnected {z : ℂ | z.re ^ 2 + z.im ^ 2 < 1 ∧ z.re < 0 ∧
      1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧ 1 / 16 < z.re ^ 2 + (z.im + 1 / 2) ^ 2} := by
  have e : {z : ℂ | z.re ^ 2 + z.im ^ 2 < 1 ∧ z.re < 0 ∧
      1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧ 1 / 16 < z.re ^ 2 + (z.im + 1 / 2) ^ 2} =
      {z : ℂ | z.im ∈ Ioo (-1 : ℝ) 1 ∧ (fun y : ℝ => -√(1 - y ^ 2)) z.im < z.re ∧
        z.re < (fun y : ℝ => -√(max 0 (1 / 16 - (|y| - 1 / 2) ^ 2))) z.im} :=
    Set.ext twoDiscs_left_iff
  rw [e]
  have hl : Continuous fun y : ℝ => -√(1 - y ^ 2) := by fun_prop
  have hm : Continuous fun y : ℝ => -√(max 0 (1 / 16 - (|y| - 1 / 2) ^ 2)) := by fun_prop
  refine isPreconnected_between_graphs hl.continuousOn hm.continuousOn fun y hy => ?_
  have hy2 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
  rw [neg_lt_neg_iff]
  refine Real.sqrt_lt_sqrt (le_max_left _ _) (max_lt (by linarith) ?_)
  rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith [hy.1, hy.2]

/-- The right part of the unit disc with two holes, in coordinates, is connected. -/
theorem isPreconnected_twoDiscs_right :
    IsPreconnected {z : ℂ | z.re ^ 2 + z.im ^ 2 < 1 ∧ 0 < z.re ∧
      1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧ 1 / 16 < z.re ^ 2 + (z.im + 1 / 2) ^ 2} := by
  have himg : (fun z : ℂ => -(starRingEnd ℂ) z) '' {z : ℂ | z.re ^ 2 + z.im ^ 2 < 1 ∧ z.re < 0 ∧
      1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧ 1 / 16 < z.re ^ 2 + (z.im + 1 / 2) ^ 2} =
      {z : ℂ | z.re ^ 2 + z.im ^ 2 < 1 ∧ 0 < z.re ∧
        1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧ 1 / 16 < z.re ^ 2 + (z.im + 1 / 2) ^ 2} := by
    ext z
    constructor
    · rintro ⟨w, ⟨h1, h2, h3, h4⟩, rfl⟩
      simp only [mem_ofPred_eq, Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im,
        neg_neg, neg_sq]
      exact ⟨h1, by linarith, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨-(starRingEnd ℂ) z, ?_, by simp⟩
      simp only [mem_ofPred_eq, Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im,
        neg_neg, neg_sq]
      exact ⟨h1, by linarith, h3, h4⟩
  rw [← himg]
  exact isPreconnected_twoDiscs_left.image _ (Complex.continuous_conj.neg).continuousOn

/-- The open unit disc without the closed discs of radius `1 / 4` around `i / 2` and `-i / 2`,
in coordinates. -/
theorem mem_ball_diff_twoDiscs_iff (z : ℂ) :
    z ∈ ball (0 : ℂ) 1 \ (closedBall (⟨0, 1 / 2⟩ : ℂ) (1 / 4) ∪ closedBall ⟨0, -(1 / 2)⟩ (1 / 4)) ↔
    z.re ^ 2 + z.im ^ 2 < 1 ∧ 1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧
      1 / 16 < z.re ^ 2 + (z.im + 1 / 2) ^ 2 := by
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h0 : ‖z‖ < 1 ↔ z.re ^ 2 + z.im ^ 2 < 1 := by
    rw [← hsq]
    constructor
    · intro h
      nlinarith [norm_nonneg z]
    · intro h
      by_contra hc
      nlinarith [norm_nonneg z, not_lt.1 hc]
  have h1 : ∀ c : ℂ, ¬‖z - c‖ ≤ 1 / 4 ↔ 1 / 16 < (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 := by
    intro c
    have := hsq (z - c)
    rw [Complex.sub_re, Complex.sub_im] at this
    rw [← this, not_le]
    constructor
    · intro h
      nlinarith [norm_nonneg (z - c)]
    · intro h
      by_contra hc
      nlinarith [norm_nonneg (z - c), not_lt.1 hc]
  rw [mem_sdiff, mem_union, not_or, mem_ball_zero_iff, mem_closedBall, mem_closedBall,
    dist_eq_norm, dist_eq_norm, h0, h1, h1]
  simp only [sub_zero, sub_neg_eq_add]

/-- The part of the unit disc with two holes to the left of the vertical axis is connected. -/
theorem isPreconnected_ball_diff_twoDiscs_left :
    IsPreconnected ((ball (0 : ℂ) 1 \
      (closedBall (⟨0, 1 / 2⟩ : ℂ) (1 / 4) ∪ closedBall ⟨0, -(1 / 2)⟩ (1 / 4))) ∩
        {z | z.re < 0}) := by
  have e : (ball (0 : ℂ) 1 \
      (closedBall (⟨0, 1 / 2⟩ : ℂ) (1 / 4) ∪ closedBall ⟨0, -(1 / 2)⟩ (1 / 4))) ∩ {z | z.re < 0} =
      {z : ℂ | z.re ^ 2 + z.im ^ 2 < 1 ∧ z.re < 0 ∧
        1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧ 1 / 16 < z.re ^ 2 + (z.im + 1 / 2) ^ 2} := by
    ext z
    rw [mem_inter_iff, mem_ball_diff_twoDiscs_iff]
    exact ⟨fun ⟨⟨h1, h3, h4⟩, h2⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h3, h4⟩, h2⟩⟩
  rw [e]
  exact isPreconnected_twoDiscs_left

/-- The part of the unit disc with two holes to the right of the vertical axis is connected. -/
theorem isPreconnected_ball_diff_twoDiscs_right :
    IsPreconnected ((ball (0 : ℂ) 1 \
      (closedBall (⟨0, 1 / 2⟩ : ℂ) (1 / 4) ∪ closedBall ⟨0, -(1 / 2)⟩ (1 / 4))) ∩
        {z | 0 < z.re}) := by
  have e : (ball (0 : ℂ) 1 \
      (closedBall (⟨0, 1 / 2⟩ : ℂ) (1 / 4) ∪ closedBall ⟨0, -(1 / 2)⟩ (1 / 4))) ∩ {z | 0 < z.re} =
      {z : ℂ | z.re ^ 2 + z.im ^ 2 < 1 ∧ 0 < z.re ∧
        1 / 16 < z.re ^ 2 + (z.im - 1 / 2) ^ 2 ∧ 1 / 16 < z.re ^ 2 + (z.im + 1 / 2) ^ 2} := by
    ext z
    rw [mem_inter_iff, mem_ball_diff_twoDiscs_iff]
    exact ⟨fun ⟨⟨h1, h3, h4⟩, h2⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h3, h4⟩, h2⟩⟩
  rw [e]
  exact isPreconnected_twoDiscs_right

/-- The open unit disc without the closed discs of radius `1 / 4` around `i / 2` and `-i / 2` is
connected: its left part, its right part and three horizontal strips, through the centre, above
the upper hole and below the lower one, overlap. -/
theorem isPreconnected_ball_diff_twoDiscs :
    IsPreconnected (ball (0 : ℂ) 1 \
      (closedBall (⟨0, 1 / 2⟩ : ℂ) (1 / 4) ∪ closedBall ⟨0, -(1 / 2)⟩ (1 / 4))) := by
  have hS : ∀ a b : ℝ, IsPreconnected (ball (0 : ℂ) 1 ∩ ({z | a < z.im} ∩ {z | z.im < b})) :=
    fun a b => ((convex_ball 0 1).inter
      ((convex_halfSpace_im_gt a).inter (convex_halfSpace_im_lt b))).isPreconnected
  have hn : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 < 1 := by
    intro z
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [mem_ball_zero_iff, ← hsq]
    constructor
    · intro h
      nlinarith [norm_nonneg z]
    · intro h
      by_contra hc
      nlinarith [norm_nonneg z, not_lt.1 hc]
  have hstrip : ∀ a b : ℝ, (b ≤ 1 / 4 ∧ -(1 / 4) ≤ a ∨ 3 / 4 ≤ a ∨ b ≤ -(3 / 4)) →
      ball (0 : ℂ) 1 ∩ ({z | a < z.im} ∩ {z | z.im < b}) ⊆ ball (0 : ℂ) 1 \
        (closedBall (⟨0, 1 / 2⟩ : ℂ) (1 / 4) ∪ closedBall ⟨0, -(1 / 2)⟩ (1 / 4)) := by
    rintro a b hab z ⟨hz, hza, hzb⟩
    rw [mem_ofPred_eq] at hza hzb
    rw [mem_ball_diff_twoDiscs_iff]
    rw [hn] at hz
    rcases hab with ⟨h1, h2⟩ | h1 | h1
    · exact ⟨hz, by nlinarith [sq_nonneg z.re], by nlinarith [sq_nonneg z.re]⟩
    · exact ⟨hz, by nlinarith [sq_nonneg z.re], by nlinarith [sq_nonneg z.re]⟩
    · exact ⟨hz, by nlinarith [sq_nonneg z.re], by nlinarith [sq_nonneg z.re]⟩
  have e : ball (0 : ℂ) 1 \
      (closedBall (⟨0, 1 / 2⟩ : ℂ) (1 / 4) ∪ closedBall ⟨0, -(1 / 2)⟩ (1 / 4)) =
      (ball (0 : ℂ) 1 \ (closedBall (⟨0, 1 / 2⟩ : ℂ) (1 / 4) ∪
        closedBall ⟨0, -(1 / 2)⟩ (1 / 4))) ∩ {z | z.re < 0} ∪
      ball (0 : ℂ) 1 ∩ ({z | -(1 / 4) < z.im} ∩ {z | z.im < 1 / 4}) ∪
      (ball (0 : ℂ) 1 \ (closedBall (⟨0, 1 / 2⟩ : ℂ) (1 / 4) ∪
        closedBall ⟨0, -(1 / 2)⟩ (1 / 4))) ∩ {z | 0 < z.re} ∪
      ball (0 : ℂ) 1 ∩ ({z | 3 / 4 < z.im} ∩ {z | z.im < 2}) ∪
      ball (0 : ℂ) 1 ∩ ({z | -2 < z.im} ∩ {z | z.im < -(3 / 4)}) := by
    apply Subset.antisymm
    · intro z hz
      have hz' := (mem_ball_diff_twoDiscs_iff z).1 hz
      rcases lt_trichotomy z.re 0 with h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, h⟩)))
      · obtain ⟨h1, h2, h3⟩ := hz'
        rw [h] at h1 h2 h3
        have hb : z ∈ ball (0 : ℂ) 1 := hz.1
        by_cases ha : z.im < -(3 / 4)
        · exact Or.inr ⟨hb, by rw [mem_ofPred_eq]; nlinarith, ha⟩
        · by_cases hc : 3 / 4 < z.im
          · exact Or.inl (Or.inr ⟨hb, hc, by rw [mem_ofPred_eq]; nlinarith⟩)
          · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨hb, ?_, ?_⟩))) <;> rw [mem_ofPred_eq] <;>
              by_contra hd <;> nlinarith
      · exact Or.inl (Or.inl (Or.inr ⟨hz, h⟩))
    · rintro z ((((h | h) | h) | h) | h)
      · exact h.1
      · exact hstrip _ _ (Or.inl ⟨le_rfl, le_rfl⟩) h
      · exact h.1
      · exact hstrip _ _ (Or.inr (Or.inl le_rfl)) h
      · exact hstrip _ _ (Or.inr (Or.inr le_rfl)) h
  have hm : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) ∈ ball (0 : ℂ) 1 \
      (closedBall (⟨0, 1 / 2⟩ : ℂ) (1 / 4) ∪ closedBall ⟨0, -(1 / 2)⟩ (1 / 4)) ↔
      x ^ 2 + y ^ 2 < 1 ∧ 1 / 16 < x ^ 2 + (y - 1 / 2) ^ 2 ∧ 1 / 16 < x ^ 2 + (y + 1 / 2) ^ 2 :=
    fun x y => mem_ball_diff_twoDiscs_iff _
  rw [e]
  refine (((isPreconnected_ball_diff_twoDiscs_left.union' ?_ (hS _ _)).union' ?_
    isPreconnected_ball_diff_twoDiscs_right).union' ?_ (hS _ _)).union' ?_ (hS _ _)
  · refine ⟨⟨-(1 / 2), 0⟩, ⟨(hm _ _).2 (by norm_num), ?_⟩, (hn _).2 ?_, ?_, ?_⟩ <;>
      simp only [mem_ofPred_eq] <;> norm_num
  · refine ⟨⟨1 / 2, 0⟩, Or.inr ⟨(hn _).2 ?_, ?_, ?_⟩, (hm _ _).2 (by norm_num), ?_⟩ <;>
      simp only [mem_ofPred_eq] <;> norm_num
  · refine ⟨⟨-(1 / 2), 4 / 5⟩, Or.inl (Or.inl ⟨(hm _ _).2 (by norm_num), ?_⟩),
      (hn _).2 ?_, ?_, ?_⟩ <;> simp only [mem_ofPred_eq] <;> norm_num
  · refine ⟨⟨-(1 / 2), -(4 / 5)⟩, Or.inl (Or.inl (Or.inl ⟨(hm _ _).2 (by norm_num), ?_⟩)),
      (hn _).2 ?_, ?_, ?_⟩ <;> simp only [mem_ofPred_eq] <;> norm_num

/-- The map `z ↦ r z + c` of the plane, for `r > 0`: it carries the closed unit disc onto the
closed disc of radius `r` around `c`. -/
noncomputable def discChart (c : ℂ) (r : ℝ) (hr : 0 < r) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')).trans (Homeomorph.addRight c)

/-- The chart `discChart c r hr` sends `z` to `r * z + c`. -/
@[simp]
theorem discChart_apply (c : ℂ) (r : ℝ) (hr : 0 < r) (z : ℂ) : discChart c r hr z = r * z + c :=
  rfl

/-- The distance from the image of `z` under `discChart c r hr` to `r * a + c` is `r` times the
distance from `z` to `a`. -/
theorem dist_discChart (c : ℂ) (r : ℝ) (hr : 0 < r) (z a : ℂ) :
    dist (discChart c r hr z) (r * a + c) = r * dist z a := by
  have h : discChart c r hr z - (r * a + c) = r * (z - a) := by
    rw [discChart_apply]
    ring
  rw [dist_eq_norm, h, norm_mul, Complex.norm_of_nonneg hr.le, dist_eq_norm]

/-- The map `z ↦ r z + c` carries the closed disc of radius `s` around `a` onto the closed
disc of radius `r s` around `r a + c`. -/
theorem discChart_image_closedBall (c : ℂ) (r : ℝ) (hr : 0 < r) (a : ℂ) (s : ℝ) :
    discChart c r hr '' closedBall a s = closedBall (r * a + c) (r * s) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall, dist_discChart]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hz) hr.le
  · intro hw
    refine ⟨(discChart c r hr).symm w, ?_, (discChart c r hr).apply_symm_apply w⟩
    have h := dist_discChart c r hr ((discChart c r hr).symm w) a
    rw [(discChart c r hr).apply_symm_apply] at h
    rw [mem_closedBall, h] at hw
    exact mem_closedBall.2 (le_of_mul_le_mul_left hw hr)

/-- The map `z ↦ r z + c` carries the open disc of radius `s` around `a` onto the open disc of
radius `r s` around `r a + c`. -/
theorem discChart_image_ball (c : ℂ) (r : ℝ) (hr : 0 < r) (a : ℂ) (s : ℝ) :
    discChart c r hr '' ball a s = ball (r * a + c) (r * s) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball, dist_discChart]
    exact mul_lt_mul_of_pos_left (mem_ball.1 hz) hr
  · intro hw
    refine ⟨(discChart c r hr).symm w, ?_, (discChart c r hr).apply_symm_apply w⟩
    have h := dist_discChart c r hr ((discChart c r hr).symm w) a
    rw [(discChart c r hr).apply_symm_apply] at h
    rw [mem_ball, h] at hw
    exact mem_ball.2 (lt_of_mul_lt_mul_left hw hr.le)

/-- The copy of the unit disc with two holes under `z ↦ z / 4 - i / 2`: the open disc of radius
`1 / 4` around `-i / 2` without the closed discs of radius `1 / 16` around `-3 i / 8` and
`-5 i / 8` is connected. -/
theorem isPreconnected_quarter_ball_diff_twoDiscs :
    IsPreconnected (ball (⟨0, -(1 / 2)⟩ : ℂ) (1 / 4) \
      (closedBall (⟨0, -(3 / 8)⟩ : ℂ) (1 / 16) ∪ closedBall ⟨0, -(5 / 8)⟩ (1 / 16))) := by
  have h := isPreconnected_ball_diff_twoDiscs.image
    (discChart ⟨0, -(1 / 2)⟩ (1 / 4) (by norm_num))
    (discChart ⟨0, -(1 / 2)⟩ (1 / 4) (by norm_num)).continuous.continuousOn
  have e1 : ((1 / 4 : ℝ) : ℂ) * ⟨0, 1 / 2⟩ + ⟨0, -(1 / 2)⟩ = ⟨0, -(3 / 8)⟩ := by
    apply Complex.ext <;> norm_num
  have e2 : ((1 / 4 : ℝ) : ℂ) * ⟨0, -(1 / 2)⟩ + ⟨0, -(1 / 2)⟩ = ⟨0, -(5 / 8)⟩ := by
    apply Complex.ext <;> norm_num
  rw [image_sdiff (discChart _ _ _).injective, image_union, discChart_image_ball,
    discChart_image_closedBall, discChart_image_closedBall, e1, e2, mul_zero, zero_add,
    mul_one] at h
  norm_num at h
  exact h

/-- The distance between two points of the vertical axis. -/
theorem dist_axis (x y : ℝ) : dist (⟨0, x⟩ : ℂ) ⟨0, y⟩ = |x - y| :=
  (Complex.dist_of_re_eq (z := ⟨0, x⟩) (w := ⟨0, y⟩) rfl).trans (Real.dist_eq x y)

/-- The distance from a point of the vertical axis to the origin. -/
theorem dist_axis_zero (x : ℝ) : dist (⟨0, x⟩ : ℂ) 0 = |x| :=
  (dist_axis x 0).trans (by rw [sub_zero])

/-- Both ends of an open segment of the vertical axis that lies in a set lie in the closure of
the set. -/
theorem mem_closure_axis {S : Set ℂ} {a b : ℝ} (hab : a < b)
    (h : ∀ y ∈ Ioo a b, (⟨0, y⟩ : ℂ) ∈ S) :
    (⟨0, a⟩ : ℂ) ∈ closure S ∧ (⟨0, b⟩ : ℂ) ∈ closure S := by
  have hg : Continuous fun y : ℝ => (⟨0, y⟩ : ℂ) :=
    ((continuous_const : Continuous fun _ : ℝ => Complex.I).mul
      Complex.continuous_ofReal).congr fun y => by apply Complex.ext <;> simp
  have hsub : (fun y : ℝ => (⟨0, y⟩ : ℂ)) '' closure (Ioo a b) ⊆ closure S :=
    (image_closure_subset_closure_image hg).trans (closure_mono (image_subset_iff.2 h))
  rw [closure_Ioo hab.ne] at hsub
  exact ⟨hsub ⟨a, left_mem_Icc.2 hab.le, rfl⟩, hsub ⟨b, right_mem_Icc.2 hab.le, rfl⟩⟩

end PlanarCurve
