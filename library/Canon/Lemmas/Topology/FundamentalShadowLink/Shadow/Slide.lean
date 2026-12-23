/-
Sliding the points of a thick block towards the polyhedron.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Balance

/-!
# Sliding towards the polyhedron

Every point of a thick block outside the polyhedron lies on exactly one segment from a point of
greatest or least height to its projection to the polyhedron.

## Main definitions

* `FundamentalShadowLink.slide`: the motion along the segments.

## Main results

* `FundamentalShadowLink.slide_inj`, `FundamentalShadowLink.exists_slide_eq`.
-/

noncomputable section

open Set Topology
open Checks.ShadowLinkBlocks

namespace FundamentalShadowLink

/-- The point of a thick block after a part `s` of its way to the polyhedron. -/
def slide (x : ThickBlock) (s : unitInterval) : ThickBlock :=
  ⟨(⟨fun i => (1 - s) * x.1.1.1 i + s * (balance x.1.1).1 i, by
      have h0 := unitInterval.nonneg s
      have h1 := unitInterval.one_minus_nonneg s
      refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
      · exact add_nonneg (mul_nonneg h1 (x.1.1.2.1 i).1) (mul_nonneg h0 ((balance x.1.1).2.1 i).1)
      · have h2 := mul_le_mul_of_nonneg_left (x.1.1.2.1 i).2 h1
        have h3 := mul_le_mul_of_nonneg_left ((balance x.1.1).2.1 i).2 h0
        linarith
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x.1.1.2.2,
          (balance x.1.1).2.2]
        ring⟩, (1 - s) * x.1.2), fun i => by
    have h0 := unitInterval.nonneg s
    have h1 := unitInterval.one_minus_nonneg s
    rw [abs_mul, abs_of_nonneg h1]
    exact (mul_le_mul_of_nonneg_left (x.2 i) h1).trans
      (le_add_of_nonneg_right (mul_nonneg h0 ((balance x.1.1).2.1 i).1))⟩

/-- Sliding is continuous. -/
theorem continuous_slide : Continuous fun z : ThickBlock × unitInterval => slide z.1 z.2 := by
  have h1 : Continuous fun z : ThickBlock × unitInterval => z.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous fun z : ThickBlock × unitInterval => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  exact Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i =>
    ((continuous_const.sub h2).mul ((continuous_coord i).comp h1)).add
      (h2.mul ((continuous_coord i).comp (continuous_balance.comp h1)))) _)
    ((continuous_const.sub h2).mul
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))) _

/-- The slide begins at the point. -/
theorem slide_zero (x : ThickBlock) : slide x 0 = x :=
  Subtype.ext (Prod.ext (Subtype.ext (funext fun i => by simp [slide])) (by simp [slide]))

/-- The coordinates during the slide. -/
theorem slide_coord (x : ThickBlock) (s : unitInterval) (i : Fin 4) :
    (slide x s).1.1.1 i = (1 - s) * x.1.1.1 i + s * (balance x.1.1).1 i := rfl

/-- The height during the slide. -/
theorem slide_height (x : ThickBlock) (s : unitInterval) :
    (slide x s).1.2 = (1 - s) * x.1.2 := rfl

/-- The least coordinate during the slide, and the projection, which is kept. -/
theorem low_slide (x : ThickBlock) (s : unitInterval) :
    low (slide x s).1.1.1 = (1 - s) * low x.1.1.1 + s * low (balance x.1.1).1 ∧
      balance (slide x s).1.1 = balance x.1.1 := by
  have h0 := unitInterval.nonneg s
  have h1 := unitInterval.one_minus_nonneg s
  obtain ⟨j, k, hjk, hj, hk⟩ := exists_order x.1.1.1
  have hj' := (balance_order hj).2
  have hs (l : Fin 4) : (slide x s).1.1.1 j ≤ (slide x s).1.1.1 l := by
    rw [slide_coord, slide_coord]
    exact add_le_add (mul_le_mul_of_nonneg_left (hj l) h1) (mul_le_mul_of_nonneg_left (hj' l) h0)
  have hlow {q : Fin 4 → ℝ} (hq : ∀ l, q j ≤ q l) : low q = q j :=
    le_antisymm (low_le _ j) (le_low_iff.2 hq)
  refine ⟨by rw [hlow hs, hlow hj, hlow hj', slide_coord], ?_⟩
  obtain ⟨c, hc, -, h2, -⟩ := exists_balance hjk hj hk
  have hc' : 0 < 1 - s + s * c := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · positivity
  refine balance_eq_of_ray hj hs hc' fun l hl => ?_
  have := h2 l hl
  rw [slide_coord]
  linear_combination (s : ℝ) * this

/-- **The segments are disjoint** outside the polyhedron. -/
theorem slide_inj {x y : ThickBlock} {s t : unitInterval} (hx : |x.1.2| = low x.1.1.1)
    (hy : |y.1.2| = low y.1.1.1) (hx0 : 0 < low (balance x.1.1).1) (hs : s < 1) (ht : t < 1)
    (h : slide x s = slide y t) : x = y ∧ s = t := by
  obtain ⟨hx1, hx2⟩ := low_slide x s
  obtain ⟨hy1, hy2⟩ := low_slide y t
  have hb : balance x.1.1 = balance y.1.1 := by rw [← hx2, h, hy2]
  have hs1 : 0 < 1 - (s : ℝ) := sub_pos.2 hs
  have ht1 : 0 < 1 - (t : ℝ) := sub_pos.2 ht
  have hhx : |(slide x s).1.2| = (1 - s) * low x.1.1.1 := by
    rw [slide_height, abs_mul, abs_of_pos hs1, hx]
  have hhy : |(slide y t).1.2| = (1 - t) * low y.1.1.1 := by
    rw [slide_height, abs_mul, abs_of_pos ht1, hy]
  have hst : (s : ℝ) = t := by
    have h1 : (s : ℝ) * low (balance x.1.1).1 = t * low (balance x.1.1).1 := by
      rw [h] at hx1 hhx
      rw [← hb] at hy1
      linarith
    exact mul_right_cancel₀ hx0.ne' h1
  obtain rfl : s = t := Subtype.ext hst
  refine ⟨Subtype.ext (Prod.ext (Subtype.ext (funext fun i => ?_)) ?_), rfl⟩
  · have h1 := congrArg (fun z : ThickBlock => z.1.1.1 i) h
    simp only [slide_coord, hb, add_left_inj] at h1
    exact mul_left_cancel₀ hs1.ne' h1
  · have h1 := congrArg (fun z : ThickBlock => z.1.2) h
    simp only [slide_height] at h1
    exact mul_left_cancel₀ hs1.ne' h1

/-- **The segments cover** the thick block outside the polyhedron. -/
theorem exists_slide_eq {z : ThickBlock} (hz : ¬(z.1.2 = 0 ∧ IsTwiceLeast z.1.1.1)) :
    ∃ (x : ThickBlock) (s : unitInterval), s < 1 ∧ |x.1.2| = low x.1.1.1 ∧ slide x s = z := by
  obtain ⟨j, k, hjk, hj, hk⟩ := exists_order z.1.1.1
  obtain ⟨c, hc, hc', h1, h2⟩ := exists_balance hjk hj hk
  obtain ⟨hj', hj''⟩ := balance_order hj
  have hlow {q : Fin 4 → ℝ} (hq : ∀ l, q j ≤ q l) : low q = q j :=
    le_antisymm (low_le _ j) (le_low_iff.2 hq)
  set b := (balance z.1.1).1 with hb
  have hzj := z.2 j
  have hz0 := abs_nonneg z.1.2
  have hbj : 0 < b j := by
    refine lt_of_le_of_ne (hz0.trans (hzj.trans hj')) fun h0 => hz ?_
    obtain ⟨i, l, hil, hi, hl⟩ := (low_balance_eq_zero_iff z.1.1).1 ((hlow hj'').trans h0.symm)
    exact ⟨abs_eq_zero.1 (le_antisymm ((z.2 i).trans_eq hi) hz0), i, l, hil, hi.trans hl.symm,
      fun m => hi.trans_le (z.1.1.2.1 m).1⟩
  have hbk := h1 k hjk.symm
  have hcj : c * (1 + z.1.1.1 j) = 1 + b j := by
    rw [h2]
    linear_combination hc' + hbk
  -- the part of the way
  have hs1 : z.1.1.1 j - |z.1.2| < b j := by
    refine lt_of_le_of_ne (by linarith) fun h0 => hz ?_
    have h3 : b j = z.1.1.1 j := by linarith
    have h4 : c = 1 := by
      have h5 : (c - 1) * (1 + z.1.1.1 j) = 0 := by linarith
      have h6 := (mul_eq_zero.1 h5).resolve_right (by linarith [(z.1.1.2.1 j).1])
      linarith
    refine ⟨abs_eq_zero.1 (by linarith), j, k, hjk, ?_, hj⟩
    rw [h4] at hc'
    linarith
  obtain ⟨s, hs⟩ : ∃ s : unitInterval, (s : ℝ) * b j = z.1.1.1 j - |z.1.2| :=
    ⟨⟨(z.1.1.1 j - |z.1.2|) / b j, div_nonneg (sub_nonneg.2 hzj) hbj.le,
      (div_le_one hbj).2 hs1.le⟩, div_mul_cancel₀ _ hbj.ne'⟩
  have hs0 := unitInterval.nonneg s
  have hs2 : (s : ℝ) < 1 := by
    by_contra h3
    have := mul_le_mul_of_nonneg_right (not_lt.1 h3) hbj.le
    linarith
  have hs3 : 0 < 1 - (s : ℝ) := sub_pos.2 hs2
  have hcs : (1 - s * c) * (1 + z.1.1.1 j) = 1 - s + |z.1.2| := by
    linear_combination -(s : ℝ) * hcj - hs
  have hcs0 : 0 < 1 - s * c := by
    refine (mul_pos_iff_of_pos_right (by linarith [(z.1.1.2.1 j).1] : 0 < 1 + z.1.1.1 j)).1 ?_
    linarith
  have hcs1 : 1 - s * c ≤ 1 - s := by
    have h3 : 1 ≤ c := by
      by_contra h4
      have := mul_lt_mul_of_pos_right (not_le.1 h4) (by linarith : 0 < 1 + z.1.1.1 j)
      linarith
    linarith [mul_le_mul_of_nonneg_left h3 hs0]
  -- the beginning of the segment
  let p (l : Fin 4) : ℝ := (z.1.1.1 l - s * b l) / (1 - s)
  have hpj : p j = |z.1.2| / (1 - s) := by
    simp only [p]
    rw [hs, sub_sub_cancel]
  have hpl (l : Fin 4) (hl : l ≠ j) :
      2 / 3 - p l = (1 - s * c) / (1 - s) * (2 / 3 - z.1.1.1 l) := by
    have := h1 l hl
    simp only [p]
    field_simp
    linear_combination -3 * (s : ℝ) * this
  have hpj' : p j ≤ z.1.1.1 j := by
    rw [hpj, div_le_iff₀ hs3]
    have := mul_le_mul_of_nonneg_left hj' hs0
    linarith
  have hp (l : Fin 4) : p j ≤ p l := by
    rcases eq_or_ne l j with rfl | hl
    · exact le_rfl
    · have h3 := mul_le_mul_of_nonneg_right ((div_le_one hs3).2 hcs1)
        (sub_nonneg.2 (z.1.1.2.1 l).2)
      rw [← hpl l hl] at h3
      linarith [hj l]
  have hpj0 : 0 ≤ p j := hpj ▸ div_nonneg hz0 hs3.le
  have hpt : |z.1.2 / (1 - s)| = p j := by rw [abs_div, abs_of_pos hs3, hpj]
  let x : ThickBlock := ⟨(⟨p, fun l => ⟨hpj0.trans (hp l), by
      rcases eq_or_ne l j with rfl | hl
      · exact hpj'.trans (z.1.1.2.1 l).2
      · have := mul_nonneg (div_nonneg hcs0.le hs3.le) (sub_nonneg.2 (z.1.1.2.1 l).2)
        rw [← hpl l hl] at this
        linarith⟩, by
      simp only [p]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, z.1.1.2.2,
        (balance z.1.1).2.2, mul_one, div_self hs3.ne']⟩, z.1.2 / (1 - s)),
    fun l => hpt.trans_le (hp l)⟩
  have hbal : balance x.1.1 = balance z.1.1 :=
    balance_eq_of_ray hj hp (div_pos hcs0 hs3) hpl
  refine ⟨x, s, hs2, hpt.trans (hlow hp).symm, Subtype.ext (Prod.ext (Subtype.ext
    (funext fun l => ?_)) ?_)⟩
  · rw [slide_coord, hbal]
    show (1 - (s : ℝ)) * ((z.1.1.1 l - s * b l) / (1 - s)) + s * b l = _
    rw [mul_div_cancel₀ _ hs3.ne', sub_add_cancel]
  · rw [slide_height]
    exact mul_div_cancel₀ _ hs3.ne'

end FundamentalShadowLink
