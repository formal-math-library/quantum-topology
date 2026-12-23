import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Bending the two ends of a band through a disc on one side

In the section across an arc of a band, the band is a strip of the heights from `-1` to `1` over
`[-3, 3]` and a slab round a disc on its upper side is `[-2, 2]` times the heights from `1` to
`2`. The band cut at the arc is bent up through the slab on either side: the strips over
`[2, 3]` and `[-3, -2]` end on the top of the slab, the faces of the slab are among their upper
sides, and between them a trapezoid on the lower edge is left.

## Main definitions

* `Canon.BandBend.bend`, `Canon.BandBend.frame`, `Canon.BandBend.notch`

## Main results

* `Canon.BandBend.image_bend_open`, `Canon.BandBend.image_bend_sides`
-/

noncomputable section

open Set Function

namespace Canon.BandBend

/-- The band with the slab, in the section. -/
def frame : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ 3 ∧ |p.2| ≤ 1} ∪ {p | |p.1| ≤ 2 ∧ p.2 ∈ Icc 1 2}

/-- What is left between the bent ends. -/
def notch : Set (ℝ × ℝ) := {p | p.2 ∈ Icc (-1) 2 ∧ |p.1| ≤ 2 - (p.2 + 1) / 3}

/-- The two ends of the band, by the place along the section and the height in the band. -/
def ends : Set (ℝ × ℝ) := {q | |q.1| ∈ Icc 2 3 ∧ |q.2| ≤ 1}

/-- The two ends bent up. -/
def bend (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 / |q.1| * (max 2 (2 * |q.1| - 3) - max 0 (5 - 2 * |q.1|) * (1 - q.2) / 2),
    q.2 + max 0 (5 - 2 * |q.1|) * (2 - q.2))

private theorem abs_pos_of_mem {q : ℝ × ℝ} (h : q ∈ ends) : 0 < |q.1| :=
  two_pos.trans_le h.1.1

theorem continuousOn_bend : ContinuousOn bend ends := by
  refine (((continuous_fst.continuousOn).div continuous_fst.abs.continuousOn
    fun q hq => (abs_pos_of_mem hq).ne').mul ?_).prodMk ?_ <;>
  exact Continuous.continuousOn (by fun_prop)

/-- The abscissa of a bent point is on the side of the point. -/
private theorem bend_abs {q : ℝ × ℝ} (h : q ∈ ends) :
    |(bend q).1| = max 2 (2 * |q.1| - 3) - max 0 (5 - 2 * |q.1|) * (1 - q.2) / 2 ∧
      0 < (bend q).1 * q.1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [abs_le] at h3
  have hw : max 0 (5 - 2 * |q.1|) ≤ 1 := max_le zero_le_one (by linarith)
  have hpos : 0 < max 2 (2 * |q.1| - 3) - max 0 (5 - 2 * |q.1|) * (1 - q.2) / 2 := by
    nlinarith [le_max_left (2 : ℝ) (2 * |q.1| - 3), le_max_left 0 (5 - 2 * |q.1|), h3.1, h3.2,
      mul_nonneg (sub_nonneg.2 hw) (by linarith [h3.2] : (0 : ℝ) ≤ 1 - q.2)]
  have hs : 0 < |q.1| := by linarith
  refine ⟨?_, ?_⟩
  · show |_ / _ * _| = _
    rw [abs_mul, abs_div, abs_abs, div_self hs.ne', one_mul, abs_of_pos hpos]
  · show 0 < _ / _ * _ * q.1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_right_comm, ← abs_mul_abs_self q.1]
    positivity

/-- A bent point in the two ranges of the abscissa. -/
private theorem bend_cases {q : ℝ × ℝ} (h : q ∈ ends) :
    (5 / 2 ≤ |q.1| ∧ |(bend q).1| = 2 * |q.1| - 3 ∧ (bend q).2 = q.2) ∨
      ∃ w ∈ Ioc (0 : ℝ) 1, |q.1| = (5 - w) / 2 ∧ |(bend q).1| = 2 - w * (1 - q.2) / 2 ∧
        (bend q).2 = q.2 + w * (2 - q.2) := by
  have hb := (bend_abs h).1
  rcases le_or_gt (5 / 2) |q.1| with hc | hc
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at hb
    refine .inl ⟨hc, by simpa using hb, ?_⟩
    show q.2 + max 0 (5 - 2 * |q.1|) * _ = _
    rw [max_eq_left (by linarith), zero_mul, add_zero]
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)] at hb
    refine .inr ⟨5 - 2 * |q.1|, ⟨by linarith, by linarith [h.1.1]⟩, by ring, hb, ?_⟩
    show q.2 + max 0 (5 - 2 * |q.1|) * _ = _
    rw [max_eq_right (by linarith)]

theorem mapsTo_bend : MapsTo bend ends frame := fun q h => by
  have h3 := abs_le.1 h.2
  rcases bend_cases h with ⟨hc, hx, hy⟩ | ⟨w, hw, -, hx, hy⟩
  · exact .inl ⟨by rw [hx]; linarith [h.1.2], by rw [hy]; exact h.2⟩
  · have hx2 : |(bend q).1| ≤ 2 := by
      rw [hx]
      linarith [mul_nonneg hw.1.le (by linarith : (0 : ℝ) ≤ 1 - q.2)]
    rcases le_total (bend q).2 1 with h1 | h1
    · refine .inl ⟨by linarith, abs_le.2 ⟨?_, h1⟩⟩
      rw [hy]
      nlinarith [mul_nonneg hw.1.le (by linarith : (0 : ℝ) ≤ 2 - q.2)]
    · refine .inr ⟨hx2, h1, ?_⟩
      rw [hy]
      nlinarith [mul_le_mul_of_nonneg_right hw.2 (by linarith : (0 : ℝ) ≤ 2 - q.2)]

/-- A bent point with abscissa below two comes from a bent place. -/
private theorem eq_of_bend_eq {s s' v v' : ℝ} (hw' : s' ∈ Ioc (0 : ℝ) 1)
    (hv : v ≤ 1) (hx : s * (1 - v) = s' * (1 - v'))
    (hy : v + s * (2 - v) = v' + s' * (2 - v')) : s = s' ∧ v = v' := by
  have hv0 : v' = v + s - s' := by linarith
  rw [hv0] at hx
  have : (s - s') * ((1 - v) + s') = 0 := by linear_combination hx
  rcases mul_eq_zero.1 this with h0 | h0
  · exact ⟨by linarith, by linarith⟩
  · exact absurd h0 (by linarith [hw'.1] : 0 < (1 - v) + s').ne'

theorem injOn_bend : InjOn bend ends := by
  intro q hq q' hq' h
  have hside : 0 < q.1 * q'.1 := by
    have h1 := mul_pos (bend_abs hq).2 (bend_abs hq').2
    rw [h, mul_mul_mul_comm] at h1
    exact (mul_pos_iff_of_pos_left (mul_self_pos.2 (left_ne_zero_of_mul (bend_abs hq').2.ne'))).1 h1
  have habs : |q.1| = |q'.1| ∧ q.2 = q'.2 := by
    have hv := abs_le.1 hq.2
    have hv' := abs_le.1 hq'.2
    rcases bend_cases hq with ⟨hc, hx, hy⟩ | ⟨w, hw, hs, hx, hy⟩ <;>
      rcases bend_cases hq' with ⟨hc', hx', hy'⟩ | ⟨w', hw', hs', hx', hy'⟩ <;>
      rw [h] at hx hy <;> rw [hx] at hx' <;> rw [hy] at hy'
    · exact ⟨by linarith, hy'⟩
    · exfalso
      have h1 := mul_nonneg hw'.1.le (sub_nonneg.2 hv'.2)
      have h2 : q'.2 = 1 := by
        have := mul_eq_zero.1 (le_antisymm (by linarith) h1 : w' * (1 - q'.2) = 0)
        exact (sub_eq_zero.1 (this.resolve_left hw'.1.ne')).symm
      rw [h2] at hy'
      linarith [hw'.1]
    · exfalso
      have h1 := mul_nonneg hw.1.le (sub_nonneg.2 hv.2)
      have h2 : q.2 = 1 := by
        have := mul_eq_zero.1 (le_antisymm (by linarith) h1 : w * (1 - q.2) = 0)
        exact (sub_eq_zero.1 (this.resolve_left hw.1.ne')).symm
      rw [h2] at hy'
      linarith [hw.1]
    · obtain ⟨rfl, h2⟩ := eq_of_bend_eq hw' hv.2 (by linarith) hy'
      exact ⟨hs.trans hs'.symm, h2⟩
  refine Prod.ext ?_ habs.2
  rcases abs_eq_abs.1 habs.1 with h1 | h1
  · exact h1
  · rw [h1] at hside
    nlinarith [mul_self_nonneg q'.1]

theorem bend_snd_eq_two_iff {q : ℝ × ℝ} (h : q ∈ ends) : (bend q).2 = 2 ↔ |q.1| = 2 := by
  have h3 := abs_le.1 h.2
  rcases bend_cases h with ⟨hc, -, hy⟩ | ⟨w, hw, hs, -, hy⟩
  · rw [hy]
    constructor <;> intro <;> linarith
  · rw [hy, hs]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have : (1 - w) * (2 - q.2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0 <;> linarith
    · obtain rfl : w = 1 := by linarith
      linarith

theorem bend_of_abs_eq_three {q : ℝ × ℝ} (h : |q.1| = 3) : bend q = q := by
  unfold bend
  rw [h, max_eq_right (by norm_num), max_eq_left (by norm_num), zero_mul, zero_div, sub_zero]
  refine Prod.ext ?_ (by ring)
  show q.1 / 3 * _ = _
  ring

/-- The middle of an end may be slid back to the band inside the frame. -/
theorem segment_mem_frame {q : ℝ × ℝ} (h : q ∈ ends) (h0 : q.2 = 0) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) : (1 - l) • bend q + l • q ∈ frame := by
  have hsame : |(1 - l) * (bend q).1 + l * q.1| = (1 - l) * |(bend q).1| + l * |q.1| := by
    have hp := (bend_abs h).2
    rcases lt_or_gt_of_ne
      (fun e => by rw [e, mul_zero] at hp; exact hp.false : q.1 ≠ 0) with h1 | h1
    · have h2 : (bend q).1 < 0 := neg_of_mul_pos_left hp h1.le
      rw [abs_of_neg h1, abs_of_neg h2, abs_of_nonpos (by nlinarith [hl.1, hl.2])]
      ring
    · have h2 : 0 < (bend q).1 := pos_of_mul_pos_left hp h1.le
      rw [abs_of_pos h1, abs_of_pos h2, abs_of_nonneg (by nlinarith [hl.1, hl.2])]
  have hfst : ((1 - l) • bend q + l • q).1 = (1 - l) * (bend q).1 + l * q.1 := rfl
  have hsnd : ((1 - l) • bend q + l • q).2 = (1 - l) * (bend q).2 := by
    show (1 - l) * (bend q).2 + l * q.2 = _
    rw [h0, mul_zero, add_zero]
  rcases bend_cases h with ⟨hc, hx, hy⟩ | ⟨w, hw, hs, hx, hy⟩ <;> rw [h0] at *
  · refine .inl ⟨?_, ?_⟩
    · rw [hfst, hsame, hx]
      nlinarith [hl.1, hl.2, h.1.2]
    · rw [hsnd, hy, mul_zero]
      simp
  · have hy' : ((1 - l) • bend q + l • q).2 = (1 - l) * (2 * w) := by rw [hsnd, hy]; ring
    have hx' : |((1 - l) • bend q + l • q).1| = 2 - w / 2 + l / 2 := by
      rw [hfst, hsame, hx, hs]
      ring
    rcases le_or_gt ((1 - l) * (2 * w)) 1 with h1 | h1
    · refine .inl ⟨by rw [hx']; linarith [hw.1, hl.2], ?_⟩
      rw [hy', abs_of_nonneg (mul_nonneg (sub_nonneg.2 hl.2) (by linarith [hw.1]))]
      exact h1
    · refine .inr ⟨?_, by rw [hy']; exact h1.le, by rw [hy']; nlinarith [hl.1, hw.1, hw.2]⟩
      rw [hx']
      by_contra hn
      nlinarith [sq_nonneg (2 * w - 1), mul_nonneg (sub_nonneg.2 hw.2) (sub_nonneg.2 hl.2)]

/-- The open ends go onto what is open in the band or the slab and off the notch. -/
theorem image_bend_open : bend '' (ends ∩ {q | |q.2| < 1}) =
    {p ∈ frame | p ∉ notch ∧ (|p.2| < 1 ∨ 1 ≤ p.2 ∧ |p.1| < 2)} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, ⟨hq, hv⟩, rfl⟩
    rw [mem_ofPred_eq, abs_lt] at hv
    refine ⟨mapsTo_bend hq, fun hn => ?_, ?_⟩
    · obtain ⟨⟨-, -⟩, hn⟩ := hn
      rcases bend_cases hq with ⟨hc, hx, hy⟩ | ⟨w, hw, -, hx, hy⟩ <;> rw [hx, hy] at hn
      · linarith [hv.1]
      · nlinarith [hw.2, hw.1, mul_nonneg (sub_nonneg.2 hw.2) (by linarith : (0 : ℝ) ≤ 1 + q.2)]
    · rcases bend_cases hq with ⟨-, -, hy⟩ | ⟨w, hw, -, hx, hy⟩
      · exact .inl (by rw [hy, abs_lt]; exact hv)
      · rcases lt_or_ge (bend q).2 1 with h1 | h1
        · refine .inl (abs_lt.2 ⟨?_, h1⟩)
          rw [hy]
          nlinarith [mul_pos hw.1 (by linarith : (0 : ℝ) < 2 - q.2)]
        · refine .inr ⟨h1, ?_⟩
          rw [hx]
          nlinarith [mul_pos hw.1 (by linarith : (0 : ℝ) < 1 - q.2)]
  · rintro p ⟨hpF, hpn, hp⟩
    have hsgn : ∀ a : ℝ, 0 < a → ∀ v, |v| < 1 → a ∈ Icc 2 3 →
        bend (a, v) = (|p.1|, p.2) → p ∈ bend '' (ends ∩ {q | |q.2| < 1}) :=
          fun a ha v hv ha' he => by
      rcases le_total 0 p.1 with h0 | h0
      · exact ⟨(a, v), ⟨⟨by rwa [abs_of_pos ha], hv.le⟩, hv⟩, by
          rw [he, abs_of_nonneg h0]⟩
      · refine ⟨(-a, v), ⟨⟨by rw [abs_neg, abs_of_pos ha]; exact ha', hv.le⟩, hv⟩, ?_⟩
        rw [abs_of_nonpos h0] at he
        obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
        simp only [bend, abs_neg] at he1 he2 ⊢
        exact Prod.ext (by linear_combination -he1) he2
    rcases lt_or_ge |p.1| 2 with hlt | hge
    swap
    · have hp2 : |p.2| < 1 := hp.resolve_right fun h => h.2.not_ge hge
      have hp1 : |p.1| ≤ 3 := hpF.elim (·.1) fun h => h.1.trans (by norm_num)
      refine hsgn ((|p.1| + 3) / 2) (by linarith) p.2 hp2 ⟨by linarith, by linarith⟩ ?_
      have hm : |((|p.1| + 3) / 2)| = (|p.1| + 3) / 2 := abs_of_pos (by linarith)
      refine Prod.ext ?_ ?_ <;> simp only [bend, hm] <;> rw [max_eq_left (a := (0 : ℝ))
        (by linarith)]
      · rw [max_eq_right (by linarith), div_self (by linarith : (|p.1| + 3) / 2 ≠ 0)]
        ring
      · ring
    have hy2 : p.2 ≤ 2 := hpF.elim (fun h => (abs_le.1 h.2).2.trans one_le_two) (·.2.2)
    have hy1 : -1 < p.2 := by
      rcases hp with h | h
      · exact (abs_lt.1 h).1
      · linarith [h.1]
    have hout : 2 - (p.2 + 1) / 3 < |p.1| := not_le.1 fun h => hpn ⟨⟨hy1.le, hy2⟩, h⟩
    -- the depth of the point
    set F : ℝ → ℝ := fun w => 2 * (2 - |p.1|) * (1 - w) - w * (1 + w - p.2)
    have h0 : 0 ≤ F 0 := by simp only [F]; linarith
    have h1 : F 1 ≤ 0 := by simp only [F]; linarith
    obtain ⟨w, hw, hFw⟩ :=
      intermediate_value_Icc' zero_le_one (by fun_prop : Continuous F).continuousOn ⟨h1, h0⟩
    simp only [F] at hFw
    have hw0 : 0 < w := hw.1.lt_of_ne fun e => by rw [← e] at hFw; linarith
    obtain ⟨v, hv1, hv2, hv3⟩ : ∃ v, |v| < 1 ∧ 2 - w * (1 - v) / 2 = |p.1| ∧
        v + w * (2 - v) = p.2 := by
      refine ⟨1 - 2 * (2 - |p.1|) / w, abs_lt.2 ⟨?_, ?_⟩, by field_simp; ring, ?_⟩
      · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hw0]
        by_contra hle
        nlinarith [mul_nonneg (sub_nonneg.2 hw.2) (by linarith : (0 : ℝ) ≤ 2 * (2 - |p.1|) - 2 * w)]
      · rw [sub_lt_self_iff]
        exact div_pos (by linarith) hw0
      · field_simp
        linear_combination -hFw
    refine hsgn ((5 - w) / 2) (by linarith [hw.2]) v hv1 ⟨by linarith [hw.2], by linarith⟩ ?_
    have hm : |(5 - w) / 2| = (5 - w) / 2 := abs_of_pos (by linarith [hw.2])
    refine Prod.ext ?_ ?_ <;> simp only [bend, hm] <;>
      rw [max_eq_right (a := (0 : ℝ)) (by linarith)]
    · rw [max_eq_left (by linarith), div_self (by linarith [hw.2] : (5 - w) / 2 ≠ 0)]
      linarith
    · linarith

/-- The sides of the ends go onto the sides of the band out there, the faces of the slab and the
slanted edges of the notch. -/
theorem image_bend_sides : bend '' (ends ∩ {q | |q.2| = 1}) =
    {p ∈ frame | (|p.2| = 1 ∧ 2 ≤ |p.1|) ∨ (|p.1| = 2 ∧ 1 ≤ p.2) ∨
      (p ∈ notch ∧ |p.1| = 2 - (p.2 + 1) / 3)} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, ⟨hq, hv⟩, rfl⟩
    refine ⟨mapsTo_bend hq, ?_⟩
    rcases bend_cases hq with ⟨hc, hx, hy⟩ | ⟨w, hw, -, hx, hy⟩
    · exact .inl ⟨by rw [hy]; exact hv, by rw [hx]; linarith⟩
    · rcases (abs_eq zero_le_one).1 hv with h1 | h1 <;> rw [h1] at hx hy
      · exact .inr (.inl ⟨by rw [hx]; ring, by rw [hy]; linarith [hw.1]⟩)
      · refine .inr (.inr ⟨⟨⟨by rw [hy]; linarith [hw.1], by rw [hy]; linarith [hw.2]⟩, ?_⟩,
          ?_⟩) <;>
          rw [hx, hy] <;> linarith
  · intro p hp
    have hsgn : ∀ a : ℝ, a ∈ Icc 2 3 → ∀ v, |v| = 1 →
        bend (a, v) = (|p.1|, p.2) → p ∈ bend '' (ends ∩ {q | |q.2| = 1}) := fun a ha' v hv he => by
      have ha : 0 < a := by linarith [ha'.1]
      rcases le_total 0 p.1 with h0 | h0
      · exact ⟨(a, v), ⟨⟨by rwa [abs_of_pos ha], hv.le⟩, hv⟩, by rw [he, abs_of_nonneg h0]⟩
      · refine ⟨(-a, v), ⟨⟨by rw [abs_neg, abs_of_pos ha]; exact ha', hv.le⟩, hv⟩, ?_⟩
        rw [abs_of_nonpos h0] at he
        obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
        simp only [bend, abs_neg] at he1 he2 ⊢
        exact Prod.ext (by linear_combination -he1) he2
    have hdeep : ∀ w ∈ Icc (0 : ℝ) 1, ∀ v, bend ((5 - w) / 2, v) =
        (2 - w * (1 - v) / 2, v + w * (2 - v)) := fun w hw v => by
      have hm : |(5 - w) / 2| = (5 - w) / 2 := abs_of_pos (by linarith [hw.2])
      refine Prod.ext ?_ ?_ <;> simp only [bend, hm] <;>
        rw [max_eq_right (a := (0 : ℝ)) (by linarith [hw.1])]
      · rw [max_eq_left (by linarith [hw.1]), div_self (by linarith [hw.2] : (5 - w) / 2 ≠ 0)]
        ring
      · ring
    obtain ⟨hpF, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨⟨h1, h1'⟩, -⟩, h2⟩⟩ := hp
    · have h3 : |p.1| ≤ 3 := hpF.elim (·.1) fun h => h.1.trans (by norm_num)
      refine hsgn ((|p.1| + 3) / 2) ⟨by linarith, by linarith⟩ p.2 h1 ?_
      have hm : |((|p.1| + 3) / 2)| = (|p.1| + 3) / 2 := abs_of_pos (by linarith)
      refine Prod.ext ?_ ?_ <;> simp only [bend, hm] <;> rw [max_eq_left (a := (0 : ℝ))
        (by linarith)]
      · rw [max_eq_right (by linarith), div_self (by linarith : (|p.1| + 3) / 2 ≠ 0)]
        ring
      · ring
    · have hw : p.2 - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith,
        by linarith [hpF.elim (fun h => (abs_le.1 h.2).2.trans one_le_two) (·.2.2)]⟩
      refine hsgn ((5 - (p.2 - 1)) / 2) ⟨by linarith [hw.2], by linarith [hw.1]⟩ 1 abs_one ?_
      rw [hdeep _ hw, h1]
      exact Prod.ext (by ring) (by ring)
    · have hw : (p.2 + 1) / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine hsgn ((5 - (p.2 + 1) / 3) / 2) ⟨by linarith [hw.2], by linarith [hw.1]⟩ (-1)
        (by simp) ?_
      rw [hdeep _ hw, h2]
      exact Prod.ext (by ring) (by ring)

end Canon.BandBend

end
