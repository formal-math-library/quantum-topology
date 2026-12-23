/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.StripBoxes

/-!
# Crossing two bands across the strip by homeomorphisms

The two straight bands `StripBox.box 0 b` of the thickened strip `([-1, 1] × ℝ) × (-1, 1)` are
carried onto the two crossed bands `StripBox.crossBox b` by a path of homeomorphisms of the
thickened strip which starts at the identity.  On the way the ends of the bands over one
boundary line pass through a common height, so the path is no isotopy of framed links with
boundary; it is what remains of such an isotopy when the condition on the ends is dropped.

## Main definitions and results

* `StripBox.stretch`: a homeomorphism of the open interval `(-1, 1)` onto the line which is the
  identity on `[-3/4, 3/4]`.
* `StripBox.crossHomeo τ`: the homeomorphism of the thickened strip which moves a point at the
  height `z` by `τ * lift z` along the strip and then changes its height, in the coordinate
  `stretch`, by `τ * (x + 1) / 4 * tilt y`; `StripBox.crossPath`: these maps for `τ` in the unit
  interval, in one map.
* `StripBox.crossHomeo_zero`, `StripBox.crossHomeo_one_box`: the path starts at the identity
  and ends at a map which carries the middle sheet of each straight band onto the middle sheet
  of the crossed band with the same label.
-/

open Set unitInterval Topology

noncomputable section

namespace StripBox

/-! ### The open interval stretched onto the line -/

/-- The open interval `(-1, 1)` stretched onto the line by `v ↦ v / min 1 (4 (1 - |v|))`, with
the inverse `u ↦ u / max 1 (|u| + 1/4)`: a homeomorphism which is the identity on
`[-3/4, 3/4]`. -/
def stretch : Ioo (-1 : ℝ) 1 ≃ₜ ℝ where
  toFun v := (v : ℝ) / min 1 (4 * (1 - |(v : ℝ)|))
  invFun u := ⟨u / max 1 (|u| + 1 / 4), by
    have hpos : 0 < max 1 (|u| + 1 / 4) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1 : |u / max 1 (|u| + 1 / 4)| < 1 := by
      rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2⟩⟩
  left_inv v := by
    apply Subtype.ext
    show (v : ℝ) / min 1 (4 * (1 - |(v : ℝ)|)) /
      max 1 (|(v : ℝ) / min 1 (4 * (1 - |(v : ℝ)|))| + 1 / 4) = v
    have hv : |(v : ℝ)| < 1 := abs_lt.2 ⟨v.2.1, v.2.2⟩
    rcases le_or_gt |(v : ℝ)| (3 / 4) with h | h
    · rw [min_eq_left (by linarith), div_one, max_eq_left (by linarith), div_one]
    · have hne : 1 - |(v : ℝ)| ≠ 0 := by linarith
      have hd : 0 < 4 * (1 - |(v : ℝ)|) := by linarith
      have e : |(v : ℝ)| / (4 * (1 - |(v : ℝ)|)) + 1 / 4 = 1 / (4 * (1 - |(v : ℝ)|)) := by
        field_simp
        ring
      rw [min_eq_right (by linarith), abs_div, abs_of_pos hd, e,
        max_eq_right ((one_le_div hd).2 (by linarith))]
      field_simp
  right_inv u := by
    show u / max 1 (|u| + 1 / 4) / min 1 (4 * (1 - |u / max 1 (|u| + 1 / 4)|)) = u
    rcases le_or_gt |u| (3 / 4) with h | h
    · rw [max_eq_left (by linarith), div_one, min_eq_left (by linarith), div_one]
    · have hm : 0 < |u| + 1 / 4 := by positivity
      have e : 4 * (1 - |u| / (|u| + 1 / 4)) = 1 / (|u| + 1 / 4) := by
        field_simp
        ring
      rw [max_eq_right (by linarith), abs_div, abs_of_pos hm, e,
        min_eq_right ((div_le_one hm).2 (by linarith))]
      field_simp
  continuous_toFun := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun v => ?_
    have hv : |(v : ℝ)| < 1 := abs_lt.2 ⟨v.2.1, v.2.2⟩
    exact (lt_min one_pos (by linarith)).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.div continuous_id (by fun_prop) fun u => ?_) _
    exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

/-- The homeomorphism `stretch` fixes the points of `[-3/4, 3/4]`. -/
theorem stretch_apply_of_abs_le {v : Ioo (-1 : ℝ) 1} (h : |(v : ℝ)| ≤ 3 / 4) :
    stretch v = v := by
  show (v : ℝ) / min 1 (4 * (1 - |(v : ℝ)|)) = v
  rw [min_eq_left (by linarith), div_one]

/-- The inverse of `stretch` fixes the points of `[-3/4, 3/4]`. -/
theorem stretch_symm_apply_of_abs_le {u : ℝ} (h : |u| ≤ 3 / 4) :
    ((stretch.symm u : Ioo (-1 : ℝ) 1) : ℝ) = u := by
  show u / max 1 (|u| + 1 / 4) = u
  rw [max_eq_left (by linarith), div_one]

/-! ### The path of homeomorphisms -/

/-- How far a point at the height `z` is moved along the strip: not at all up to the height
`1/8`, by `1` from the height `3/8` on. -/
def lift (z : ℝ) : ℝ := max 0 (min 1 (4 * z - 1 / 2))

/-- The points of the band at the elevation `elev b` are moved along the strip to the position
`crossPos b`. -/
theorem lift_elev_add (b : Bool) {d : ℝ} (h : |d| ≤ 1 / 8) : lift (elev b + d) = crossPos b := by
  have h1 := (abs_le.1 h).1
  have h2 := (abs_le.1 h).2
  cases b
  · rw [elev_false, crossPos_false, lift, min_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [elev_true, crossPos_true, lift, min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- The slope given to the points over the position `y` along the strip: `1` up to `y = 0`,
`-1` from `y = 1` on. -/
def tilt (y : ℝ) : ℝ := max (-1) (min 1 (1 - 2 * y))

/-- Over the position of the crossed band labelled `b` the slope is `1` or `-1`. -/
theorem tilt_crossPos (b : Bool) : tilt (crossPos b) = 1 - 4 * elev b := by
  cases b
  · rw [crossPos_false, elev_false, tilt]
    norm_num
  · rw [crossPos_true, elev_true, tilt]
    norm_num

/-- The homeomorphism of the thickened strip at the time `τ` of the crossing: a point at the
height `z` is moved by `τ * lift z` along the strip, to the position `y'`, and then its height
is changed by `τ * (x + 1) / 4 * tilt y'` in the coordinate `stretch`. -/
def crossHomeo (τ : ℝ) : ((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) ≃ₜ
    ((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) where
  toFun p := ((p.1.1, p.1.2 + τ * lift p.2),
    stretch.symm (stretch p.2 + τ * (((p.1.1 : ℝ) + 1) / 4 * tilt (p.1.2 + τ * lift p.2))))
  invFun p := ((p.1.1, p.1.2 - τ * lift
      (stretch.symm (stretch p.2 - τ * (((p.1.1 : ℝ) + 1) / 4 * tilt p.1.2)) : Ioo (-1 : ℝ) 1)),
    stretch.symm (stretch p.2 - τ * (((p.1.1 : ℝ) + 1) / 4 * tilt p.1.2)))
  left_inv p := by
    simp
  right_inv p := by
    simp
  continuous_toFun := by
    unfold lift tilt
    fun_prop
  continuous_invFun := by
    unfold lift tilt
    fun_prop

/-- The homeomorphisms `crossHomeo t`, for `t` in the unit interval, in one map. -/
def crossPath : C(I × ((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1),
    (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) where
  toFun q := crossHomeo q.1 q.2
  continuous_toFun := by
    show Continuous fun q : I × ((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) =>
      ((q.2.1.1, q.2.1.2 + (q.1 : ℝ) * lift q.2.2), stretch.symm (stretch q.2.2 +
        (q.1 : ℝ) * (((q.2.1.1 : ℝ) + 1) / 4 * tilt (q.2.1.2 + (q.1 : ℝ) * lift q.2.2))))
    unfold lift tilt
    fun_prop

/-- At the time `t`, the map `crossPath` is the homeomorphism `crossHomeo t`. -/
theorem crossPath_apply (t : I) (p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) :
    crossPath (t, p) = crossHomeo t p := rfl

/-- The path of homeomorphisms starts at the identity. -/
theorem crossHomeo_zero (p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) : crossHomeo 0 p = p := by
  show ((p.1.1, p.1.2 + 0 * lift p.2),
    stretch.symm (stretch p.2 + 0 * (((p.1.1 : ℝ) + 1) / 4 * tilt (p.1.2 + 0 * lift p.2)))) = p
  simp

/-- The last homeomorphism of the path carries the middle sheet of the straight band labelled
`b` over the segment `y = 0` onto the middle sheet of the crossed band labelled `b`, point by
point. -/
theorem crossHomeo_one_box (b : Bool) (t s : I) :
    crossHomeo 1 (box 0 b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))) =
      crossBox b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I)) := by
  have hs : |((s : ℝ) - 1 / 2) / 4| ≤ 1 / 8 :=
    abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  have hl : lift ((box 0 b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2 : ℝ) =
      crossPos b := by
    rw [box_snd]
    exact lift_elev_add b hs
  have hy : (box 0 b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1.2 + 1 * crossPos b =
      crossPos b := by
    rw [box_fst_snd]
    show (0 : ℝ) + ((1 / 2 : ℝ) - 1 / 2) / 4 + 1 * crossPos b = crossPos b
    ring
  have hst : stretch (box 0 b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2 =
      elev b + ((s : ℝ) - 1 / 2) / 4 := by
    rw [stretch_apply_of_abs_le, box_snd]
    rw [box_snd]
    exact abs_le.2 ⟨by linarith [(abs_le.1 hs).1, elev_nonneg b],
      by linarith [(abs_le.1 hs).2, elev_le b]⟩
  have he : elev b + ((s : ℝ) - 1 / 2) / 4 + 1 * ((2 * (t : ℝ) - 1 + 1) / 4 * (1 - 4 * elev b)) =
      crossElev b t + ((s : ℝ) - 1 / 2) / 4 := by
    cases b <;> simp only [crossElev, elev_false, elev_true, Bool.not_false, Bool.not_true] <;>
      ring
  refine Prod.ext (Prod.ext rfl ?_) (Subtype.ext ?_)
  · show (box 0 b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1.2 +
      1 * lift ((box 0 b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2 : ℝ) =
        (crossBox b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1.2
    rw [hl, hy, crossBox_fst_snd]
    show crossPos b = crossPos b + ((1 / 2 : ℝ) - 1 / 2) / 4
    ring
  · show ((stretch.symm (stretch (box 0 b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2 +
      1 * ((((box 0 b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1.1 : ℝ) + 1) / 4 *
        tilt ((box 0 b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1.2 +
          1 * lift ((box 0 b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2 : ℝ)))) :
            Ioo (-1 : ℝ) 1) : ℝ) = (crossBox b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2
    rw [hl, hy, hst, box_fst_fst, tilt_crossPos, he, crossBox_snd, stretch_symm_apply_of_abs_le]
    exact abs_le.2 ⟨by linarith [(abs_le.1 hs).1, crossElev_nonneg b t.2.1 t.2.2],
      by linarith [(abs_le.1 hs).2, crossElev_le b t.2.1 t.2.2]⟩

end StripBox
