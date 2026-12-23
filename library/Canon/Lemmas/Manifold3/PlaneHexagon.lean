/-
A hexagon in the plane whose sides lie alternately on three lower and three upper segments.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.HeegaardFloer.SphereCircles
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# A hexagon in the plane

The three linear forms `Re z`, `-Im z` and `Im z - Re z` of the plane add up to zero. The six
lines on which one of them is `1` or `-1` carry the sides of the open hexagon

`|Re z| < 1`, `|Im z| < 1`, `|Im z - Re z| < 1`,

with the corners `1 + i`, `1`, `-i`, `-1 - i`, `-1`, `i`. Going around the hexagon, the sides lie
alternately on a line with value `1` and on a line with value `-1`. Segments of the three lines
with value `1` (the lower circles) and of the three lines with value `-1` (the upper circles),
long enough to run beyond the corners, cut the plane so that the hexagon is one of the pieces:
a disc with six corners.

This file proves this without any notion of a diagram, for the segments
`u ↦ c k + 3 Re u · d k` with `c = (1, -1 - i, i)` and `d = (-i, -1, 1 + i)` and their
reflections in the origin.

## Main results

* `Manifold3.mem_inter_hexagon_iff`, `Manifold3.encard_inter_hexagon`: the lower segments meet
  the upper segments exactly at the six corners.
* `Manifold3.planeChart_hexagonHomeomorph`: around every corner there is an affine chart in
  which the lower segments are the real axis and the upper segments the imaginary axis.
* `Manifold3.cornerSet_planeChart_subset_iff`: of the four quarters of such a chart exactly one
  lies in the hexagon.
* `Manifold3.connectedComponentIn_hexagon`, `Manifold3.nonempty_homeomorph_hexagon`: the hexagon
  is a connected component of the complement of the segments, and an open disc.
* `Manifold3.hexagon_spec`: all of this in one statement.
-/

open Set Complex Metric

namespace Manifold3

/-- The three linear forms `Re z`, `-Im z` and `Im z - Re z` of the plane. -/
def hexagonForm (k : Fin 3) (z : ℂ) : ℝ :=
  ![z.re, -z.im, z.im - z.re] k

theorem hexagonForm_zero (z : ℂ) : hexagonForm 0 z = z.re := rfl

theorem hexagonForm_one (z : ℂ) : hexagonForm 1 z = -z.im := rfl

theorem hexagonForm_two (z : ℂ) : hexagonForm 2 z = z.im - z.re := rfl

/-- The three forms add up to zero. -/
theorem hexagonForm_add (z : ℂ) : hexagonForm 0 z + hexagonForm 1 z + hexagonForm 2 z = 0 := by
  rw [hexagonForm_zero, hexagonForm_one, hexagonForm_two]
  ring

/-- The three forms are continuous. -/
theorem continuous_hexagonForm (k : Fin 3) : Continuous (hexagonForm k) := by
  fin_cases k
  · exact Complex.continuous_re
  · exact Complex.continuous_im.neg
  · exact Complex.continuous_im.sub Complex.continuous_re

/-- The three forms are odd. -/
theorem hexagonForm_neg (k : Fin 3) (z : ℂ) : hexagonForm k (-z) = -hexagonForm k z := by
  fin_cases k
  · simp [hexagonForm]
  · simp [hexagonForm]
  · change (-z).im - (-z).re = -(z.im - z.re)
    rw [neg_im, neg_re]
    ring

/-- Three different indices are all the indices. -/
theorem sum_fin_three_of_ne (f : Fin 3 → ℝ) {k j m : Fin 3} (hkj : k ≠ j) (hmj : m ≠ j)
    (hmk : m ≠ k) : f k + f j + f m = f 0 + f 1 + f 2 := by
  fin_cases k <;> fin_cases j <;> fin_cases m <;> simp_all <;> ring

/-- The point of the plane at which the three forms have the values `g 0`, `g 1` and `g 2`,
when these add up to zero. -/
def hexagonPoint (g : Fin 3 → ℝ) : ℂ :=
  ⟨g 0, -g 1⟩

/-- The forms at the point with given values, when the values add up to zero. -/
theorem hexagonForm_hexagonPoint {g : Fin 3 → ℝ} (hg : g 0 + g 1 + g 2 = 0) (k : Fin 3) :
    hexagonForm k (hexagonPoint g) = g k := by
  fin_cases k
  · rfl
  · exact neg_neg (g 1)
  · change -g 1 - g 0 = g 2
    linarith

/-- A point is given by the values of the three forms. -/
theorem hexagonPoint_hexagonForm (z : ℂ) : hexagonPoint (fun k => hexagonForm k z) = z :=
  Complex.ext rfl (neg_neg z.im)

/-- The values of the three forms at the point with coordinate `w` in the chart around the
corner at which the form `k` is `1` and the form `j` is `-1`: the form `j` is `Re w / 2 - 1`,
the form `k` is `1 - Im w / 2`, and the three values add up to zero. -/
noncomputable def hexagonValues (k j : Fin 3) (w : ℂ) (m : Fin 3) : ℝ :=
  if m = j then w.re / 2 - 1 else if m = k then 1 - w.im / 2 else (w.im - w.re) / 2

/-- The value of the form `k` at the point with chart coordinate `w`. -/
theorem hexagonValues_left {k j : Fin 3} (h : k ≠ j) (w : ℂ) :
    hexagonValues k j w k = 1 - w.im / 2 := by
  rw [hexagonValues, if_neg h, if_pos rfl]

/-- The value of the form `j` at the point with chart coordinate `w`. -/
theorem hexagonValues_right (k j : Fin 3) (w : ℂ) : hexagonValues k j w j = w.re / 2 - 1 := by
  rw [hexagonValues, if_pos rfl]

/-- The value of the third form at the point with chart coordinate `w`. -/
theorem hexagonValues_of_ne {k j m : Fin 3} (hmj : m ≠ j) (hmk : m ≠ k) (w : ℂ) :
    hexagonValues k j w m = (w.im - w.re) / 2 := by
  rw [hexagonValues, if_neg hmj, if_neg hmk]

/-- The three values add up to zero. -/
theorem hexagonValues_add {k j : Fin 3} (h : k ≠ j) (w : ℂ) :
    hexagonValues k j w 0 + hexagonValues k j w 1 + hexagonValues k j w 2 = 0 := by
  obtain ⟨m, hmj, hmk⟩ : ∃ m : Fin 3, m ≠ j ∧ m ≠ k := by
    revert k j
    decide
  rw [← sum_fin_three_of_ne (hexagonValues k j w) h hmj hmk, hexagonValues_left h,
    hexagonValues_right, hexagonValues_of_ne hmj hmk]
  ring

/-- The affine chart of the plane around the corner at which the form `k` is `1` and the form
`j` is `-1`: the point `z` has the coordinate `2 (G j z + 1) + 2 (1 - G k z) i`, where `G` are
the three forms. -/
noncomputable def hexagonHomeomorph (k j : Fin 3) (h : k ≠ j) : ℂ ≃ₜ ℂ where
  toFun z := ⟨2 * (hexagonForm j z + 1), 2 * (1 - hexagonForm k z)⟩
  invFun w := hexagonPoint (hexagonValues k j w)
  left_inv z := by
    have h1 : hexagonValues k j ⟨2 * (hexagonForm j z + 1), 2 * (1 - hexagonForm k z)⟩ =
        fun m => hexagonForm m z := by
      funext m
      by_cases hmj : m = j
      · rw [hmj, hexagonValues_right]
        ring
      · by_cases hmk : m = k
        · rw [hmk, hexagonValues_left h]
          ring
        · have h2 := sum_fin_three_of_ne (fun m => hexagonForm m z) h hmj hmk
          have h3 := hexagonForm_add z
          rw [hexagonValues_of_ne hmj hmk]
          change hexagonForm k z + hexagonForm j z + hexagonForm m z = _ at h2
          linarith
    change hexagonPoint (hexagonValues k j
      ⟨2 * (hexagonForm j z + 1), 2 * (1 - hexagonForm k z)⟩) = z
    rw [h1, hexagonPoint_hexagonForm]
  right_inv w := by
    apply Complex.ext
    · change 2 * (hexagonForm j (hexagonPoint (hexagonValues k j w)) + 1) = w.re
      rw [hexagonForm_hexagonPoint (hexagonValues_add h w), hexagonValues_right]
      ring
    · change 2 * (1 - hexagonForm k (hexagonPoint (hexagonValues k j w))) = w.im
      rw [hexagonForm_hexagonPoint (hexagonValues_add h w), hexagonValues_left h]
      ring
  continuous_toFun := by
    have h1 : Continuous fun z : ℂ => ((2 * (hexagonForm j z + 1) : ℝ) : ℂ) +
        ((2 * (1 - hexagonForm k z) : ℝ) : ℂ) * I :=
      (Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_hexagonForm j).add continuous_const))).add
        ((Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_const.sub (continuous_hexagonForm k)))).mul continuous_const)
    refine h1.congr fun z => ?_
    apply Complex.ext <;> simp
  continuous_invFun := by
    have h0 : ∀ m, Continuous fun w : ℂ => hexagonValues k j w m := by
      intro m
      unfold hexagonValues
      split_ifs
      · exact (Complex.continuous_re.div_const _).sub continuous_const
      · exact continuous_const.sub (Complex.continuous_im.div_const _)
      · exact (Complex.continuous_im.sub Complex.continuous_re).div_const _
    have h1 : Continuous fun w : ℂ => ((hexagonValues k j w 0 : ℝ) : ℂ) +
        ((-hexagonValues k j w 1 : ℝ) : ℂ) * I :=
      (Complex.continuous_ofReal.comp (h0 0)).add
        ((Complex.continuous_ofReal.comp (h0 1).neg).mul continuous_const)
    refine h1.congr fun w => ?_
    apply Complex.ext <;> simp [hexagonPoint]

/-- A homeomorphism of the plane, restricted to the preimage of the open unit disc, as a chart
of the plane. -/
noncomputable def planeChart (e : ℂ ≃ₜ ℂ) : OpenPartialHomeomorph ↥(univ : Set ℂ) ℂ where
  toFun x := e x.1
  invFun w := ⟨e.symm w, mem_univ _⟩
  source := {x | e x.1 ∈ ball (0 : ℂ) 1}
  target := ball 0 1
  map_source' _ hx := hx
  map_target' w hw := by
    change e (e.symm w) ∈ ball (0 : ℂ) 1
    rw [e.apply_symm_apply]
    exact hw
  left_inv' x _ := Subtype.ext (e.symm_apply_apply x.1)
  right_inv' w _ := e.apply_symm_apply w
  open_source := isOpen_ball.preimage (e.continuous.comp continuous_subtype_val)
  open_target := isOpen_ball
  continuousOn_toFun := (e.continuous.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := (e.symm.continuous.subtype_mk _).continuousOn

/-- Every real number between `-1` and `1` is the real part of a point of the circle. -/
theorem exists_circle_re_eq {s : ℝ} (hs : |s| ≤ 1) : ∃ u : Circle, (u : ℂ).re = s := by
  refine ⟨Circle.exp (Real.arccos s), ?_⟩
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arccos (abs_le.1 hs).1 (abs_le.1 hs).2]

section Circles

variable {α β : Fin 3 → Circle → ℂ}

/-- The lower circle `k` is a segment of the line on which the form `k` is `1`. -/
theorem mem_range_hexagon_lower
    (hα : ∀ k u, α k u = ![1, -1 - I, I] k + 3 * ((u : ℂ).re : ℂ) * ![-I, -1, 1 + I] k)
    (k : Fin 3) (z : ℂ) :
    z ∈ range (α k) ↔ hexagonForm k z = 1 ∧ |hexagonForm (k + 1) z| ≤ 3 := by
  have hu : ∀ u : Circle, |3 * (u : ℂ).re| ≤ 3 := by
    intro u
    have h1 := Complex.abs_re_le_norm (u : ℂ)
    rw [Circle.norm_coe] at h1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  constructor
  · rintro ⟨u, rfl⟩
    rw [hα]
    have := hu u
    fin_cases k
    · simpa [hexagonForm] using this
    · simpa [hexagonForm] using this
    · simpa [hexagonForm] using this
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu'⟩ := exists_circle_re_eq (s := hexagonForm (k + 1) z / 3)
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
    refine ⟨u, ?_⟩
    rw [hα, hu']
    fin_cases k
    · simp [hexagonForm] at h1 h2 ⊢
      apply Complex.ext <;> simp <;> linarith
    · simp [hexagonForm] at h1 h2 ⊢
      apply Complex.ext <;> simp <;> linarith
    · simp [hexagonForm] at h1 h2 ⊢
      apply Complex.ext <;> simp <;> linarith

end Circles

section Hexagon

variable {α β : Fin 3 → Circle → ℂ}

/-- The upper circle `k` is a segment of the line on which the form `k` is `-1`. -/
theorem mem_range_hexagon_upper
    (hβ : ∀ k u, β k u = -(![1, -1 - I, I] k + 3 * ((u : ℂ).re : ℂ) * ![-I, -1, 1 + I] k))
    (k : Fin 3) (z : ℂ) :
    z ∈ range (β k) ↔ hexagonForm k z = -1 ∧ |hexagonForm (k + 1) z| ≤ 3 := by
  have h := mem_range_hexagon_lower (α := fun k u => -β k u)
    (fun k u => by rw [hβ, neg_neg]) k (-z)
  rw [hexagonForm_neg, hexagonForm_neg, abs_neg, neg_eq_iff_eq_neg] at h
  rw [← h]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, neg_injective hu⟩

/-- The open hexagon, in terms of the three forms. -/
theorem mem_hexagon_iff (z : ℂ) :
    z ∈ {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} ↔ ∀ k, |hexagonForm k z| < 1 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  change _ ↔ |z.re| < 1 ∧ |-z.im| < 1 ∧ |z.im - z.re| < 1 ∧ ∀ k : Fin 0, _
  rw [abs_neg]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2, fun k => k.elim0⟩, fun h => ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-- The form `k` at a point of the chart around the corner of `k` and `j`. -/
theorem hexagonForm_hexagonValues_left {k j : Fin 3} (h : k ≠ j) (w : ℂ) :
    hexagonForm k (hexagonPoint (hexagonValues k j w)) = 1 - w.im / 2 := by
  rw [hexagonForm_hexagonPoint (hexagonValues_add h w), hexagonValues_left h]

/-- The form `j` at a point of the chart around the corner of `k` and `j`. -/
theorem hexagonForm_hexagonValues_right {k j : Fin 3} (h : k ≠ j) (w : ℂ) :
    hexagonForm j (hexagonPoint (hexagonValues k j w)) = w.re / 2 - 1 := by
  rw [hexagonForm_hexagonPoint (hexagonValues_add h w), hexagonValues_right]

/-- The third form at a point of the chart around the corner of `k` and `j`. -/
theorem hexagonForm_hexagonValues_of_ne {k j m : Fin 3} (h : k ≠ j) (hmj : m ≠ j) (hmk : m ≠ k)
    (w : ℂ) : hexagonForm m (hexagonPoint (hexagonValues k j w)) = (w.im - w.re) / 2 := by
  rw [hexagonForm_hexagonPoint (hexagonValues_add h w), hexagonValues_of_ne hmj hmk]

/-- In the chart around a corner, the three forms stay small. -/
theorem abs_hexagonForm_hexagonValues_le {k j : Fin 3} (h : k ≠ j) {w : ℂ} (hw : ‖w‖ < 1)
    (m : Fin 3) : |hexagonForm m (hexagonPoint (hexagonValues k j w))| ≤ 3 := by
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt hw)
  by_cases hmj : m = j
  · rw [hmj, hexagonForm_hexagonValues_right h]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · by_cases hmk : m = k
    · rw [hmk, hexagonForm_hexagonValues_left h]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [hexagonForm_hexagonValues_of_ne h hmj hmk]
      exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The chart around the corner at which the form `k` is `1` and the form `j` is `-1` maps the
lower circles to the real axis and the upper circles to the imaginary axis. -/
theorem planeChart_hexagonHomeomorph
    (hα : ∀ k u, α k u = ![1, -1 - I, I] k + 3 * ((u : ℂ).re : ℂ) * ![-I, -1, 1 + I] k)
    (hβ : ∀ k u, β k u = -(![1, -1 - I, I] k + 3 * ((u : ℂ).re : ℂ) * ![-I, -1, 1 + I] k))
    {k j : Fin 3} (h : k ≠ j) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ((((planeChart (hexagonHomeomorph k j h)).symm w : ↥(univ : Set ℂ)) : ℂ) ∈
        ⋃ k, range (α k) ↔ w.im = 0) ∧
      ((((planeChart (hexagonHomeomorph k j h)).symm w : ↥(univ : Set ℂ)) : ℂ) ∈
        ⋃ k, range (β k) ↔ w.re = 0) := by
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw')
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt hw')
  change (hexagonPoint (hexagonValues k j w) ∈ ⋃ k, range (α k) ↔ w.im = 0) ∧
    (hexagonPoint (hexagonValues k j w) ∈ ⋃ k, range (β k) ↔ w.re = 0)
  constructor
  · constructor
    · intro hz
      obtain ⟨m, hm⟩ := mem_iUnion.1 hz
      have hm1 := ((mem_range_hexagon_lower hα m _).1 hm).1
      by_cases hmj : m = j
      · rw [hmj, hexagonForm_hexagonValues_right h] at hm1
        linarith
      · by_cases hmk : m = k
        · rw [hmk, hexagonForm_hexagonValues_left h] at hm1
          linarith
        · rw [hexagonForm_hexagonValues_of_ne h hmj hmk] at hm1
          linarith
    · intro h0
      refine mem_iUnion.2 ⟨k, (mem_range_hexagon_lower hα k _).2
        ⟨?_, abs_hexagonForm_hexagonValues_le h hw' _⟩⟩
      rw [hexagonForm_hexagonValues_left h, h0]
      norm_num
  · constructor
    · intro hz
      obtain ⟨m, hm⟩ := mem_iUnion.1 hz
      have hm1 := ((mem_range_hexagon_upper hβ m _).1 hm).1
      by_cases hmj : m = j
      · rw [hmj, hexagonForm_hexagonValues_right h] at hm1
        linarith
      · by_cases hmk : m = k
        · rw [hmk, hexagonForm_hexagonValues_left h] at hm1
          linarith
        · rw [hexagonForm_hexagonValues_of_ne h hmj hmk] at hm1
          linarith
    · intro h0
      refine mem_iUnion.2 ⟨j, (mem_range_hexagon_upper hβ j _).2
        ⟨?_, abs_hexagonForm_hexagonValues_le h hw' _⟩⟩
      rw [hexagonForm_hexagonValues_right h, h0]
      norm_num

/-- The lower circles meet the upper circles exactly at the six corners. -/
theorem mem_inter_hexagon_iff
    (hα : ∀ k u, α k u = ![1, -1 - I, I] k + 3 * ((u : ℂ).re : ℂ) * ![-I, -1, 1 + I] k)
    (hβ : ∀ k u, β k u = -(![1, -1 - I, I] k + 3 * ((u : ℂ).re : ℂ) * ![-I, -1, 1 + I] k))
    (z : ℂ) :
    z ∈ (⋃ k, range (α k)) ∩ ⋃ k, range (β k) ↔
      ∃ k j : Fin 3, k ≠ j ∧ z = hexagonPoint (hexagonValues k j 0) := by
  constructor
  · rintro ⟨hA, hB⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hA
    obtain ⟨j, hj⟩ := mem_iUnion.1 hB
    have hk1 := ((mem_range_hexagon_lower hα k z).1 hk).1
    have hj1 := ((mem_range_hexagon_upper hβ j z).1 hj).1
    have hkj : k ≠ j := by
      rintro rfl
      linarith
    refine ⟨k, j, hkj, ?_⟩
    have h1 : hexagonValues k j 0 = fun m => hexagonForm m z := by
      funext m
      by_cases hmj : m = j
      · rw [hmj, hexagonValues_right, hj1]
        norm_num
      · by_cases hmk : m = k
        · rw [hmk, hexagonValues_left hkj, hk1]
          norm_num
        · have h2 := sum_fin_three_of_ne (fun m => hexagonForm m z) hkj hmj hmk
          have h3 := hexagonForm_add z
          change hexagonForm k z + hexagonForm j z + hexagonForm m z = _ at h2
          rw [hexagonValues_of_ne hmj hmk]
          norm_num
          linarith
    rw [h1, hexagonPoint_hexagonForm]
  · rintro ⟨k, j, hkj, rfl⟩
    have h0 : ‖(0 : ℂ)‖ < 1 := by norm_num
    refine ⟨mem_iUnion.2 ⟨k, (mem_range_hexagon_lower hα k _).2
        ⟨?_, abs_hexagonForm_hexagonValues_le hkj h0 _⟩⟩,
      mem_iUnion.2 ⟨j, (mem_range_hexagon_upper hβ j _).2
        ⟨?_, abs_hexagonForm_hexagonValues_le hkj h0 _⟩⟩⟩
    · rw [hexagonForm_hexagonValues_left hkj]
      norm_num
    · rw [hexagonForm_hexagonValues_right hkj]
      norm_num

/-- The six corners are different. -/
theorem hexagonPoint_hexagonValues_injOn :
    InjOn (fun q : Fin 3 × Fin 3 => hexagonPoint (hexagonValues q.1 q.2 0))
      {q | q.1 ≠ q.2} := by
  rintro ⟨k, j⟩ hkj ⟨k', j'⟩ hkj' heq
  have hk : hexagonForm k (hexagonPoint (hexagonValues k' j' 0)) = 1 := by
    rw [← show hexagonPoint (hexagonValues k j 0) = hexagonPoint (hexagonValues k' j' 0) from heq,
      hexagonForm_hexagonValues_left hkj]
    norm_num
  have hj : hexagonForm j (hexagonPoint (hexagonValues k' j' 0)) = -1 := by
    rw [← show hexagonPoint (hexagonValues k j 0) = hexagonPoint (hexagonValues k' j' 0) from heq,
      hexagonForm_hexagonValues_right hkj]
    norm_num
  have hk' : k = k' := by
    by_contra hne
    by_cases h1 : k = j'
    · rw [h1, hexagonForm_hexagonValues_right hkj'] at hk
      norm_num at hk
    · rw [hexagonForm_hexagonValues_of_ne hkj' h1 hne] at hk
      norm_num at hk
  have hj' : j = j' := by
    by_contra hne
    by_cases h1 : j = k'
    · rw [h1, hexagonForm_hexagonValues_left hkj'] at hj
      norm_num at hj
    · rw [hexagonForm_hexagonValues_of_ne hkj' hne h1] at hj
      norm_num at hj
  rw [hk', hj']

/-- The lower circles meet the upper circles at six points. -/
theorem encard_inter_hexagon
    (hα : ∀ k u, α k u = ![1, -1 - I, I] k + 3 * ((u : ℂ).re : ℂ) * ![-I, -1, 1 + I] k)
    (hβ : ∀ k u, β k u = -(![1, -1 - I, I] k + 3 * ((u : ℂ).re : ℂ) * ![-I, -1, 1 + I] k)) :
    ((⋃ k, range (α k)) ∩ ⋃ k, range (β k)).encard = 6 := by
  have h1 : (⋃ k, range (α k)) ∩ ⋃ k, range (β k) =
      (fun q : Fin 3 × Fin 3 => hexagonPoint (hexagonValues q.1 q.2 0)) '' {q | q.1 ≠ q.2} := by
    ext z
    rw [mem_inter_hexagon_iff hα hβ]
    constructor
    · rintro ⟨k, j, hkj, rfl⟩
      exact ⟨(k, j), hkj, rfl⟩
    · rintro ⟨⟨k, j⟩, hkj, rfl⟩
      exact ⟨k, j, hkj, rfl⟩
  have h2 : ({q : Fin 3 × Fin 3 | q.1 ≠ q.2} : Set _) =
      ↑(Finset.univ.filter fun q : Fin 3 × Fin 3 => q.1 ≠ q.2) := by
    ext q
    simp
  rw [h1, hexagonPoint_hexagonValues_injOn.encard_image, h2, encard_coe_eq_coe_finsetCard]
  rfl

/-- A point of a quarter of the unit disc other than the first has a negative real or
imaginary part. -/
theorem re_neg_or_im_neg_of_mem_sector {m : ZMod 4} (hm : m ≠ 0) {w : ℂ}
    (hw : w ∈ HeegaardFloer.sector m) : w.re < 0 ∨ w.im < 0 := by
  obtain ⟨-, h1, h2⟩ := hw
  have key : ∀ n : ℕ, n < 4 → n ≠ 0 → 0 < (w * (-I) ^ n).re → 0 < (w * (-I) ^ n).im →
      w.re < 0 ∨ w.im < 0 := by
    intro n hn hn0 h1 h2
    interval_cases n
    · exact absurd rfl hn0
    · simp at h2
      exact Or.inl h2
    · simp [pow_two] at h1
      exact Or.inl h1
    · simp [pow_succ] at h1
      exact Or.inr h1
  exact key m.val (ZMod.val_lt m) (fun h => hm ((ZMod.val_eq_zero m).1 h)) h1 h2

/-- Of the four quarters of the chart around a corner, exactly the first lies in the hexagon. -/
theorem cornerSet_planeChart_subset_iff {k j : Fin 3} (h : k ≠ j) (m : ZMod 4) :
    HeegaardFloer.cornerSet (planeChart (hexagonHomeomorph k j h)) m ⊆
        {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} ↔ m = 0 := by
  constructor
  · intro hsub
    by_contra hm
    obtain ⟨w, hw⟩ := HeegaardFloer.exists_norm_lt_one_and_quarter m.val
    have hw' : w ∈ HeegaardFloer.sector m := hw
    have hz : hexagonPoint (hexagonValues k j w) ∈
        {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} := hsub ⟨w, hw', rfl⟩
    rw [mem_hexagon_iff] at hz
    rcases re_neg_or_im_neg_of_mem_sector hm hw' with h1 | h1
    · have h2 := abs_lt.1 (hz j)
      rw [hexagonForm_hexagonValues_right h] at h2
      linarith
    · have h2 := abs_lt.1 (hz k)
      rw [hexagonForm_hexagonValues_left h] at h2
      linarith
  · rintro rfl _ ⟨w, ⟨hw, h1, h2⟩, rfl⟩
    rw [ZMod.val_zero, pow_zero, mul_one] at h1 h2
    have h3 := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)
    have h4 := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt hw)
    change hexagonPoint (hexagonValues k j w) ∈ _
    rw [mem_hexagon_iff]
    intro n
    by_cases hnj : n = j
    · rw [hnj, hexagonForm_hexagonValues_right h]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · by_cases hnk : n = k
      · rw [hnk, hexagonForm_hexagonValues_left h]
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      · rw [hexagonForm_hexagonValues_of_ne h hnj hnk]
        exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The open hexagon is convex. -/
theorem convex_hexagon : Convex ℝ {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} := by
  have hl : IsLinearMap ℝ fun z : ℂ => z.im - z.re := (Complex.imLm - Complex.reLm).isLinear
  have h : {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} =
      ({z : ℂ | -1 < z.re} ∩ {z : ℂ | z.re < 1}) ∩ (({z : ℂ | -1 < z.im} ∩ {z : ℂ | z.im < 1}) ∩
        ({z : ℂ | -1 < z.im - z.re} ∩ {z : ℂ | z.im - z.re < 1})) := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, abs_lt]
  rw [h]
  exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
    (((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).inter
      ((convex_halfSpace_gt hl _).inter (convex_halfSpace_lt hl _)))

/-- The open hexagon is open. -/
theorem isOpen_hexagon : IsOpen {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).and
    ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).and
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub Complex.continuous_re))
        continuous_const))

/-- The open hexagon is an open disc. -/
theorem nonempty_homeomorph_hexagon :
    Nonempty (↥{z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} ≃ₜ ↥(ball (0 : ℂ) 1)) := by
  have hb : Bornology.IsBounded {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    have h2 : |z.re| < 1 := hz.1
    have h3 : |z.im| < 1 := hz.2.1
    linarith
  have h0 : (0 : ℂ) ∈ {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} := by
    simp
  obtain ⟨e, he, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_hexagon (by rw [isOpen_hexagon.interior_eq]; exact ⟨0, h0⟩) hb
  rw [isOpen_hexagon.interior_eq] at he
  exact ⟨(e.image _).trans (Homeomorph.setCongr he)⟩

/-- The open hexagon is the connected component of the origin in the complement of the six
segments. -/
theorem connectedComponentIn_hexagon
    (hα : ∀ k u, α k u = ![1, -1 - I, I] k + 3 * ((u : ℂ).re : ℂ) * ![-I, -1, 1 + I] k)
    (hβ : ∀ k u, β k u = -(![1, -1 - I, I] k + 3 * ((u : ℂ).re : ℂ) * ![-I, -1, 1 + I] k)) :
    connectedComponentIn (univ \ ((⋃ k, range (α k)) ∪ ⋃ k, range (β k))) 0 =
      {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} := by
  have h0 : (0 : ℂ) ∈ {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} := by
    simp
  have hsub : {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} ⊆
      univ \ ((⋃ k, range (α k)) ∪ ⋃ k, range (β k)) := by
    intro z hz
    rw [mem_hexagon_iff] at hz
    refine ⟨mem_univ _, ?_⟩
    rintro (hA | hB)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hA
      have h1 := hz k
      rw [((mem_range_hexagon_lower hα k z).1 hk).1] at h1
      norm_num at h1
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hB
      have h1 := hz k
      rw [((mem_range_hexagon_upper hβ k z).1 hk).1] at h1
      norm_num at h1
  refine Subset.antisymm ?_ (convex_hexagon.isPreconnected.subset_connectedComponentIn h0 hsub)
  have hv : IsOpen {z : ℂ | ∃ k, 1 < |hexagonForm k z|} := by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun k =>
      isOpen_lt continuous_const (continuous_abs.comp (continuous_hexagonForm k))
  refine IsPreconnected.subset_left_of_subset_union isOpen_hexagon hv ?_ ?_
    ⟨0, mem_connectedComponentIn (hsub h0), h0⟩ isPreconnected_connectedComponentIn
  · refine disjoint_left.2 fun z hz ⟨k, hk⟩ => ?_
    rw [mem_hexagon_iff] at hz
    exact absurd (hz k) (not_lt.2 hk.le)
  · intro z hz
    have hz' := (connectedComponentIn_subset _ _ hz).2
    by_contra hcon
    rw [mem_union, not_or, mem_hexagon_iff] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hle : ∀ k, |hexagonForm k z| ≤ 1 := fun k => not_lt.1 fun hk => h2 ⟨k, hk⟩
    obtain ⟨k, hk⟩ := not_forall.1 h1
    have hk1 : |hexagonForm k z| = 1 := le_antisymm (hle k) (not_lt.1 hk)
    have hle3 : ∀ k, |hexagonForm k z| ≤ 3 := fun k => (hle k).trans (by norm_num)
    rcases (abs_eq zero_le_one).1 hk1 with h3 | h3
    · exact hz' (Or.inl (mem_iUnion.2 ⟨k, (mem_range_hexagon_lower hα k z).2 ⟨h3, hle3 _⟩⟩))
    · exact hz' (Or.inr (mem_iUnion.2 ⟨k, (mem_range_hexagon_upper hβ k z).2 ⟨h3, hle3 _⟩⟩))

/-- The open hexagon `|Re z| < 1`, `|Im z| < 1`, `|Im z - Re z| < 1` of the plane, with its six
sides carried alternately by three lower and three upper segments: it is a connected component
of the complement of the segments, it is an open disc, and for suitable charts at the six
points common to a lower and an upper segment it contains exactly six of their quarters. -/
theorem hexagon_spec
    (hα : ∀ k u, α k u = ![1, -1 - I, I] k + 3 * ((u : ℂ).re : ℂ) * ![-I, -1, 1 + I] k)
    (hβ : ∀ k u, β k u = -(![1, -1 - I, I] k + 3 * ((u : ℂ).re : ℂ) * ![-I, -1, 1 + I] k)) :
    (∃ y ∈ univ \ ((⋃ k, range (α k)) ∪ ⋃ k, range (β k)),
        {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} =
          connectedComponentIn (univ \ ((⋃ k, range (α k)) ∪ ⋃ k, range (β k))) y) ∧
      Nonempty (↥{z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} ≃ₜ ↥(ball (0 : ℂ) 1)) ∧
      ∃ c : ↥((⋃ k, range (α k)) ∩ ⋃ k, range (β k)) → OpenPartialHomeomorph ↥(univ : Set ℂ) ℂ,
        (∀ p : ↥((⋃ k, range (α k)) ∩ ⋃ k, range (β k)),
          (c p).target = ball 0 1 ∧ (((c p).symm 0 : ↥(univ : Set ℂ)) : ℂ) = p ∧
            ∀ z ∈ ball (0 : ℂ) 1,
              ((((c p).symm z : ↥(univ : Set ℂ)) : ℂ) ∈ ⋃ k, range (α k) ↔ z.im = 0) ∧
                ((((c p).symm z : ↥(univ : Set ℂ)) : ℂ) ∈ ⋃ k, range (β k) ↔ z.re = 0)) ∧
          {d : ↥((⋃ k, range (α k)) ∩ ⋃ k, range (β k)) × ZMod 4 |
            HeegaardFloer.cornerSet (c d.1) d.2 ⊆
              {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1}}.encard = 6 := by
  have h0 : (0 : ℂ) ∈ {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1} := by
    simp
  have hcomp := connectedComponentIn_hexagon hα hβ
  choose K J hK using fun p : ↥((⋃ k, range (α k)) ∩ ⋃ k, range (β k)) =>
    (mem_inter_hexagon_iff hα hβ p.1).1 p.2
  refine ⟨⟨0, ?_, hcomp.symm⟩, nonempty_homeomorph_hexagon,
    fun p => planeChart (hexagonHomeomorph (K p) (J p) (hK p).1),
    fun p => ⟨rfl, (hK p).2.symm, fun z hz => planeChart_hexagonHomeomorph hα hβ (hK p).1 hz⟩, ?_⟩
  · have h1 : (0 : ℂ) ∈ connectedComponentIn
        (univ \ ((⋃ k, range (α k)) ∪ ⋃ k, range (β k))) 0 := by
      rw [hcomp]
      exact h0
    exact connectedComponentIn_subset _ _ h1
  · have h1 : {d : ↥((⋃ k, range (α k)) ∩ ⋃ k, range (β k)) × ZMod 4 |
        HeegaardFloer.cornerSet (planeChart (hexagonHomeomorph (K d.1) (J d.1) (hK d.1).1)) d.2 ⊆
          {z : ℂ | |z.re| < 1 ∧ |z.im| < 1 ∧ |z.im - z.re| < 1}} =
        (fun p : ↥((⋃ k, range (α k)) ∩ ⋃ k, range (β k)) => (p, (0 : ZMod 4))) '' univ := by
      ext d
      rw [mem_ofPred_eq, cornerSet_planeChart_subset_iff, image_univ, mem_range]
      constructor
      · intro hd
        exact ⟨d.1, Prod.ext rfl hd.symm⟩
      · rintro ⟨p, rfl⟩
        rfl
    have h2 : Function.Injective
        fun p : ↥((⋃ k, range (α k)) ∩ ⋃ k, range (β k)) => (p, (0 : ZMod 4)) :=
      fun p q hpq => (Prod.ext_iff.1 hpq).1
    rw [h1, h2.encard_image, encard_univ]
    exact encard_inter_hexagon hα hβ

end Hexagon

end Manifold3
