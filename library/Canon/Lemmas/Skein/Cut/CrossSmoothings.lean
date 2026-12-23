/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CrossChart
import Canon.Lemmas.Skein.RibbonPictures

/-!
# The two smoothings of the crossing at the boundary

The crossed strands `Skein.crossStrands` of the thickened half-plane meet the ball of the chart
`Skein.crossModel` in the image of the standard crossing of two ribbons.  This file computes the
two smoothings of that crossing, as sets of the thickened half-plane: the crossed strands with
their part in the ball replaced by the image of a standard smoothing.

In the rotated coordinates `d = p₁ - p₀`, `s = p₀ + p₁` of the plane of the ball the chart is
`(d, s) ↦ (11/8 - d/16, twistCoord d s)`; it sends the arcs `s = ± smoothAbs d` of the
`B`-smoothing to the lines `x₁ = ± 1`, and the arcs `d = ± smoothAbs s` of the `A`-smoothing to
the curves of the arc `Skein.crossArc` and of the cap `Skein.crossCap`.

## Main statements

* `Skein.mem_crossModel_image_iff`: the image of a part of the standard ball under the chart, in
  the rotated coordinates.
* `Skein.mem_crossModel_image_bSmoothing_iff`, `Skein.mem_crossModel_image_aSmoothing_iff`: the
  images of the two standard smoothings.
* `Skein.mem_crossStrands_diff_iff`: the crossed strands outside the ball.
* `Skein.crossStrands_diff_union_bSmoothing`: the `B`-smoothing of the crossed strands is the
  pair of standard strands `Skein.endStrands`.
* `Skein.crossStrands_diff_union_aSmoothing`: the `A`-smoothing of the crossed strands is the
  union of the cap `Skein.crossCap` and of the arc `Skein.crossArc`.
* `Skein.IsOrientedHalfDisc.inter_image_crossModel`,
  `Skein.IsOrientedHalfDisc.diff_union_image_bSmoothing`,
  `Skein.IsOrientedHalfDisc.diff_union_image_aSmoothing`: the same three pictures for a set of a
  thickened surface which is the crossed strands in the half-ball of a chart at the boundary.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

/-! ### The chart on the standard ball -/

/-- The chart of the crossing at the point of the standard ball with the rotated plane
coordinates `d`, `s` and the height `h`. -/
theorem crossModel_rotated {d s h : ℝ} (hd : |d| ≤ 6) :
    crossModel !₂[(s - d) / 2, (s + d) / 2, h] =
      (HalfPlaneBand.pt (11 / 8 - d / 16) (twistCoord d s), h) := by
  have e1 : (s + d) / 2 - (s - d) / 2 = d := by ring
  have e2 : (s - d) / 2 + (s + d) / 2 = s := by ring
  have e3 : (11 : ℝ) / 8 + ((s - d) / 2 - (s + d) / 2) / 16 = 11 / 8 - d / 16 := by ring
  have e4 : scaledCompress (11 / 8) (1 / 8) 1 (11 / 8 - d / 16) = 11 / 8 - d / 16 := by
    refine scaledCompress_of_abs_le (by norm_num) one_pos ?_
    rw [show (11 : ℝ) / 8 - d / 16 - 11 / 8 = -(d / 16) by ring, abs_neg, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  simp only [crossModel, crossHalfPlane, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e1, e2, e3, e4]

/-- **The image of a part of the standard ball under the chart of the crossing**, in the rotated
coordinates `d = p₁ - p₀`, `s = p₀ + p₁` of the plane of the ball. -/
theorem mem_crossModel_image_iff (P : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanHalfSpace 2 × ℝ) :
    q ∈ crossModel '' (P ∩ standardBall) ↔ ∃ d s : ℝ,
      (!₂[(s - d) / 2, (s + d) / 2, q.2] : EuclideanSpace ℝ (Fin 3)) ∈ P ∧ |d| + |s| ≤ 6 ∧
        |q.2| ≤ 3 ∧ q.1.1 0 = 11 / 8 - d / 16 ∧ q.1.1 1 = twistCoord d s := by
  constructor
  · rintro ⟨p, ⟨hpP, hpB⟩, rfl⟩
    have hp : p = !₂[(p 0 + p 1 - (p 1 - p 0)) / 2, (p 0 + p 1 + (p 1 - p 0)) / 2, p 2] := by
      ext i
      fin_cases i <;> simp <;> ring
    have h0 := abs_le.1 (hpB 0)
    have h1 := abs_le.1 (hpB 1)
    have hd : |p 1 - p 0| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
    have hq : crossModel p = (HalfPlaneBand.pt (11 / 8 - (p 1 - p 0) / 16)
        (twistCoord (p 1 - p 0) (p 0 + p 1)), p 2) := by
      conv_lhs => rw [hp]
      exact crossModel_rotated hd
    refine ⟨p 1 - p 0, p 0 + p 1, ?_, ?_, hpB 2, ?_, ?_⟩
    · rw [hq, ← hp]
      exact hpP
    · rcases abs_cases (p 1 - p 0) with ⟨h, -⟩ | ⟨h, -⟩ <;>
        rcases abs_cases (p 0 + p 1) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h, h'] <;> linarith
    · rw [hq, HalfPlaneBand.pt_val_zero, max_eq_left]
      have := abs_le.1 hd
      linarith
    · rw [hq, HalfPlaneBand.pt_val_one]
  · rintro ⟨d, s, hP, hds, hh, hx, hy⟩
    have hd : |d| ≤ 6 := by linarith [abs_nonneg s]
    have hd' := abs_le.1 hd
    refine ⟨!₂[(s - d) / 2, (s + d) / 2, q.2], ⟨hP, fun k => ?_⟩, ?_⟩
    · fin_cases k
      · change |(s - d) / 2| ≤ 3
        rw [abs_le]
        constructor <;> cases abs_cases d <;> cases abs_cases s <;> linarith
      · change |(s + d) / 2| ≤ 3
        rw [abs_le]
        constructor <;> cases abs_cases d <;> cases abs_cases s <;> linarith
      · exact hh
    · rw [crossModel_rotated hd]
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      ext i
      fin_cases i
      · change (HalfPlaneBand.pt (11 / 8 - d / 16) (twistCoord d s)).val 0 = q.1.1 0
        rw [HalfPlaneBand.pt_val_zero, hx, max_eq_left (by linarith)]
      · change (HalfPlaneBand.pt (11 / 8 - d / 16) (twistCoord d s)).val 1 = q.1.1 1
        rw [HalfPlaneBand.pt_val_one, hy]

/-- The standard `B`-smoothing in the rotated coordinates of the plane of the ball. -/
private theorem mem_ribbonBSmoothing_rotated (d s h : ℝ) :
    (!₂[(s - d) / 2, (s + d) / 2, h] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonBSmoothing ↔
      |h| ≤ 1 / 4 ∧ |s| = smoothAbs d := by
  have e1 : (s + d) / 2 - (s - d) / 2 = d := by ring
  have e2 : (s - d) / 2 + (s + d) / 2 = s := by ring
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, e1, e2]

/-- The standard `A`-smoothing in the rotated coordinates of the plane of the ball. -/
private theorem mem_ribbonASmoothing_rotated (d s h : ℝ) :
    (!₂[(s - d) / 2, (s + d) / 2, h] : EuclideanSpace ℝ (Fin 3)) ∈ ribbonASmoothing ↔
      |h| ≤ 1 / 4 ∧ |d| = smoothAbs s := by
  have e1 : (s + d) / 2 - (s - d) / 2 = d := by ring
  have e2 : (s - d) / 2 + (s + d) / 2 = s := by ring
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, e1, e2]

/-- **The `B`-smoothing in the chart of the crossing**: the image of the standard `B`-smoothing
in the standard ball consists of the flat ribbons over the two segments `x₁ = ± 1`,
`19/16 ≤ x₀ ≤ 25/16`. -/
theorem mem_crossModel_image_bSmoothing_iff (q : EuclideanHalfSpace 2 × ℝ) :
    q ∈ crossModel '' (ribbonBSmoothing ∩ standardBall) ↔
      |16 * q.1.1 0 - 22| ≤ 3 ∧ (q.1.1 1 = 1 ∨ q.1.1 1 = -1) ∧ |q.2| ≤ 1 / 4 := by
  rw [mem_crossModel_image_iff]
  constructor
  · rintro ⟨d, s, hB, hds, -, hx, hy⟩
    obtain ⟨hh, hs⟩ := (mem_ribbonBSmoothing_rotated d s q.2).1 hB
    have hd := abs_le_smoothAbs d
    refine ⟨?_, ?_, hh⟩
    · rw [hx, show 16 * (11 / 8 - d / 16) - 22 = -d by ring, abs_neg]
      linarith
    · rcases (abs_eq (smoothAbs_pos d).le).1 hs with h | h
      · exact Or.inl (hy.trans (twistCoord_eq_one_iff.2 h))
      · exact Or.inr (hy.trans (twistCoord_eq_neg_one_iff.2 h))
  · rintro ⟨ht, hy, hh⟩
    have hd : |22 - 16 * q.1.1 0| ≤ 3 := by rwa [abs_sub_comm]
    have hsa := smoothAbs_le_three hd
    have hsp := smoothAbs_pos (22 - 16 * q.1.1 0)
    have hh3 : |q.2| ≤ 3 := by linarith
    have hx : q.1.1 0 = 11 / 8 - (22 - 16 * q.1.1 0) / 16 := by ring
    rcases hy with hy | hy
    · refine ⟨22 - 16 * q.1.1 0, smoothAbs (22 - 16 * q.1.1 0),
        (mem_ribbonBSmoothing_rotated _ _ _).2 ⟨hh, abs_of_pos hsp⟩, ?_, hh3, hx, ?_⟩
      · rw [abs_of_pos hsp]
        linarith
      · rw [hy, twistCoord_eq_one_iff.2 rfl]
    · refine ⟨22 - 16 * q.1.1 0, -smoothAbs (22 - 16 * q.1.1 0),
        (mem_ribbonBSmoothing_rotated _ _ _).2 ⟨hh, by rw [abs_neg, abs_of_pos hsp]⟩, ?_, hh3,
        hx, ?_⟩
      · rw [abs_neg, abs_of_pos hsp]
        linarith
      · rw [hy, twistCoord_eq_neg_one_iff.2 rfl]

/-- **The `A`-smoothing in the chart of the crossing**: the image of the standard `A`-smoothing
in the standard ball consists of the flat ribbons over the two arcs
`s ↦ (11/8 ∓ smoothAbs s / 16, twistCoord (± smoothAbs s) s)`, `|s| ≤ 3`. -/
theorem mem_crossModel_image_aSmoothing_iff (q : EuclideanHalfSpace 2 × ℝ) :
    q ∈ crossModel '' (ribbonASmoothing ∩ standardBall) ↔ ∃ s : ℝ, |s| ≤ 3 ∧ |q.2| ≤ 1 / 4 ∧
      ((q.1.1 0 = 11 / 8 - smoothAbs s / 16 ∧ q.1.1 1 = twistCoord (smoothAbs s) s) ∨
        (q.1.1 0 = 11 / 8 + smoothAbs s / 16 ∧ q.1.1 1 = twistCoord (-smoothAbs s) s)) := by
  rw [mem_crossModel_image_iff]
  constructor
  · rintro ⟨d, s, hA, hds, -, hx, hy⟩
    obtain ⟨hh, hd⟩ := (mem_ribbonASmoothing_rotated d s q.2).1 hA
    have hs := abs_le_smoothAbs s
    refine ⟨s, by linarith, hh, ?_⟩
    rcases (abs_eq (smoothAbs_pos s).le).1 hd with h | h
    · exact Or.inl ⟨by rw [hx, h], by rw [hy, h]⟩
    · exact Or.inr ⟨by rw [hx, h]; ring, by rw [hy, h]⟩
  · rintro ⟨s, hs, hh, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · refine ⟨smoothAbs s, s, (mem_ribbonASmoothing_rotated _ _ _).2
        ⟨hh, abs_of_pos (smoothAbs_pos s)⟩, ?_, by linarith, hx, hy⟩
      rw [abs_of_pos (smoothAbs_pos s)]
      linarith [smoothAbs_le_three hs]
    · refine ⟨-smoothAbs s, s, (mem_ribbonASmoothing_rotated _ _ _).2
        ⟨hh, by rw [abs_neg, abs_of_pos (smoothAbs_pos s)]⟩, ?_, by linarith, ?_, hy⟩
      · rw [abs_neg, abs_of_pos (smoothAbs_pos s)]
        linarith [smoothAbs_le_three hs]
      · rw [hx]
        ring

/-! ### The crossed strands outside the ball -/

/-- Before the ball of the crossing the crossed strands are the standard strands. -/
private theorem mem_crossStrands_iff_of_lt {q : EuclideanHalfSpace 2 × ℝ}
    (ht : 16 * q.1.1 0 - 22 < -3) :
    q ∈ crossStrands ↔
      (q.1.1 1 = -1 ∧ |q.2 - Real.smoothTransition (1 - q.1.1 0)| ≤ 1 / 4) ∨
        (q.1.1 1 = 1 ∧ |q.2| ≤ 1 / 4) := by
  simp only [mem_union, mem_ofPred_eq, crossUpperY, crossUpperZ, crossLowerY, crossLowerZ]
  rw [twistCoord_self_of_le_neg (by linarith), hill_eq_zero (by nlinarith), neg_neg, neg_zero,
    add_zero, sub_zero]

/-- Beyond the ball of the crossing the crossed strands are two flat ribbons over the lines
`x₁ = ± 1`. -/
private theorem mem_crossStrands_iff_of_gt {q : EuclideanHalfSpace 2 × ℝ}
    (ht : 3 < 16 * q.1.1 0 - 22) :
    q ∈ crossStrands ↔ (q.1.1 1 = 1 ∨ q.1.1 1 = -1) ∧ |q.2| ≤ 1 / 4 := by
  simp only [mem_union, mem_ofPred_eq, crossUpperY, crossUpperZ, crossLowerY, crossLowerZ]
  rw [twistCoord_self_of_le (by linarith), hill_eq_zero (by nlinarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), neg_zero, add_zero, sub_zero]
  tauto

/-- The part of the crossed strands over `19/16 ≤ x₀ ≤ 25/16` lies in the ball of the
crossing. -/
private theorem mem_crossModel_image_of_mem_crossStrands {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ crossStrands) (ht : |16 * q.1.1 0 - 22| ≤ 3) : q ∈ crossModel '' standardBall := by
  rw [← univ_inter standardBall, mem_crossModel_image_iff]
  have ht' := abs_le.1 ht
  have hρ : Real.smoothTransition (1 - q.1.1 0) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hh0 := hill_nonneg (16 * q.1.1 0 - 22)
  have hh1 := hill_le_one (16 * q.1.1 0 - 22)
  rcases hq with ⟨hy, hh⟩ | ⟨hy, hh⟩
  · simp only [crossUpperY, crossUpperZ] at hy hh
    rw [hρ, zero_add] at hh
    have hh' := abs_le.1 hh
    refine ⟨-(16 * q.1.1 0 - 22), 16 * q.1.1 0 - 22, mem_univ _, ?_, ?_, by ring, ?_⟩
    · rw [abs_neg]
      linarith
    · rw [abs_le]
      constructor <;> linarith
    · rw [twistCoord_neg_left, hy]
  · simp only [crossLowerY, crossLowerZ] at hy hh
    have hh' := abs_le.1 hh
    refine ⟨-(16 * q.1.1 0 - 22), -(16 * q.1.1 0 - 22), mem_univ _, ?_, ?_, by ring, ?_⟩
    · rw [abs_neg]
      linarith
    · rw [abs_le]
      constructor <;> linarith
    · rw [twistCoord_neg_left, twistCoord_neg, hy]

/-- A point of the ball of the crossing over one of the lines `x₁ = ± 1` lies over
`19/16 ≤ x₀ ≤ 25/16`. -/
private theorem abs_le_of_mem_crossModel_image {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ crossModel '' standardBall) (hy : q.1.1 1 = 1 ∨ q.1.1 1 = -1) :
    |16 * q.1.1 0 - 22| ≤ 3 := by
  rw [← univ_inter standardBall, mem_crossModel_image_iff] at hq
  obtain ⟨d, s, -, hds, -, hx, hy'⟩ := hq
  have hd := abs_le_smoothAbs d
  have hs : |s| = smoothAbs d := by
    rcases hy with hy | hy
    · rw [twistCoord_eq_one_iff.1 (hy'.symm.trans hy), abs_of_pos (smoothAbs_pos d)]
    · rw [twistCoord_eq_neg_one_iff.1 (hy'.symm.trans hy), abs_neg,
        abs_of_pos (smoothAbs_pos d)]
  rw [hx, show 16 * (11 / 8 - d / 16) - 22 = -d by ring, abs_neg]
  linarith

/-- **The crossed strands outside the ball of the crossing**: before the ball, where
`x₀ < 19/16`, they are the standard strands, and beyond it, where `x₀ > 25/16`, two flat ribbons
over the lines `x₁ = ± 1`. -/
theorem mem_crossStrands_diff_iff (q : EuclideanHalfSpace 2 × ℝ) :
    q ∈ crossStrands \ crossModel '' standardBall ↔
      (16 * q.1.1 0 - 22 < -3 ∧
          ((q.1.1 1 = -1 ∧ |q.2 - Real.smoothTransition (1 - q.1.1 0)| ≤ 1 / 4) ∨
            (q.1.1 1 = 1 ∧ |q.2| ≤ 1 / 4))) ∨
        (3 < 16 * q.1.1 0 - 22 ∧ (q.1.1 1 = 1 ∨ q.1.1 1 = -1) ∧ |q.2| ≤ 1 / 4) := by
  constructor
  · rintro ⟨hq, hnot⟩
    have ht : 3 < |16 * q.1.1 0 - 22| := by
      by_contra ht
      exact hnot (mem_crossModel_image_of_mem_crossStrands hq (not_lt.1 ht))
    rcases lt_abs.1 ht with ht | ht
    · exact Or.inr ⟨ht, (mem_crossStrands_iff_of_gt ht).1 hq⟩
    · have ht' : 16 * q.1.1 0 - 22 < -3 := by linarith
      exact Or.inl ⟨ht', (mem_crossStrands_iff_of_lt ht').1 hq⟩
  · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
    · refine ⟨(mem_crossStrands_iff_of_lt ht).2 h, fun hq => ?_⟩
      have := abs_le.1 (abs_le_of_mem_crossModel_image hq
        (by rcases h with h | h <;> [exact Or.inr h.1; exact Or.inl h.1]))
      linarith
    · refine ⟨(mem_crossStrands_iff_of_gt ht).2 h, fun hq => ?_⟩
      have := abs_le.1 (abs_le_of_mem_crossModel_image hq h.1)
      linarith

/-! ### The two smoothings of the crossing -/

/-- **The `B`-smoothing of the crossed strands is the pair of standard strands**: the crossed
strands, with their part in the ball of the crossing replaced by the image of the standard
`B`-smoothing, are the standard strands `Skein.endStrands`. -/
theorem crossStrands_diff_union_bSmoothing :
    crossStrands \ crossModel '' standardBall ∪ crossModel '' (ribbonBSmoothing ∩ standardBall) =
      endStrands := by
  ext q
  rw [mem_union, mem_crossStrands_diff_iff, mem_crossModel_image_bSmoothing_iff]
  simp only [mem_union, mem_ofPred_eq]
  have hρ : -3 ≤ 16 * q.1.1 0 - 22 → Real.smoothTransition (1 - q.1.1 0) = 0 := fun h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  constructor
  · rintro ((⟨-, h⟩ | ⟨ht, hy | hy, hh⟩) | ⟨ht, hy | hy, hh⟩)
    · exact h
    · exact Or.inr ⟨hy, hh⟩
    · refine Or.inl ⟨hy, ?_⟩
      rwa [hρ (by linarith), sub_zero]
    · exact Or.inr ⟨hy, hh⟩
    · refine Or.inl ⟨hy, ?_⟩
      rwa [hρ (abs_le.1 ht).1, sub_zero]
  · intro h
    rcases lt_or_ge (16 * q.1.1 0 - 22) (-3) with ht | ht
    · exact Or.inl (Or.inl ⟨ht, h⟩)
    · have h' : (q.1.1 1 = 1 ∨ q.1.1 1 = -1) ∧ |q.2| ≤ 1 / 4 := by
        rcases h with ⟨hy, hh⟩ | ⟨hy, hh⟩
        · rw [hρ ht, sub_zero] at hh
          exact ⟨Or.inr hy, hh⟩
        · exact ⟨Or.inl hy, hh⟩
      rcases le_or_gt (16 * q.1.1 0 - 22) 3 with ht' | ht'
      · exact Or.inr ⟨abs_le.2 ⟨ht, ht'⟩, h'⟩
      · exact Or.inl (Or.inr ⟨ht', h'⟩)

/-- The rounded absolute value beyond `3`. -/
private theorem smoothAbs_of_three_lt {s : ℝ} (hs : 3 < s) : smoothAbs s = s := by
  have h0 : 0 < s := by linarith
  rw [smoothAbs_eq_abs_of_le (by rw [abs_of_pos h0]; linarith), abs_of_pos h0]

/-- The rounded absolute value before `-3`. -/
private theorem smoothAbs_of_lt_neg_three {s : ℝ} (hs : s < -3) : smoothAbs s = -s := by
  have h0 : s < 0 := by linarith
  rw [smoothAbs_eq_abs_of_le (by rw [abs_of_neg h0]; linarith), abs_of_neg h0]

/-- **The `A`-smoothing of the crossed strands is a cap and an arc at the boundary**: the
crossed strands, with their part in the ball of the crossing replaced by the image of the
standard `A`-smoothing, are the union of the cap `Skein.crossCap` and of the arc
`Skein.crossArc`, which returns to the boundary. -/
theorem crossStrands_diff_union_aSmoothing :
    crossStrands \ crossModel '' standardBall ∪ crossModel '' (ribbonASmoothing ∩ standardBall) =
      crossCap ∪ crossArc := by
  ext q
  rw [mem_union, mem_crossStrands_diff_iff, mem_crossModel_image_aSmoothing_iff]
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro ((⟨ht, ⟨hy, hh⟩ | ⟨hy, hh⟩⟩ | ⟨ht, hy | hy, hh⟩) |
      ⟨s, hs, hh, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩)
    · -- before the ball, on the line `x₁ = -1`: the arc, with `s = 16 x₀ - 22`
      refine Or.inr ⟨16 * q.1.1 0 - 22, ?_, ?_, ?_⟩
      · rw [smoothAbs_of_lt_neg_three ht]
        ring
      · rw [smoothAbs_of_lt_neg_three ht, twistCoord_neg_left,
          twistCoord_self_of_le_neg (by linarith), hy]
      · rwa [show -(3 / 8) - (16 * q.1.1 0 - 22) / 16 = 1 - q.1.1 0 by ring]
    · -- before the ball, on the line `x₁ = 1`: the arc, with `s = 22 - 16 x₀`
      have ht' : 3 < -(16 * q.1.1 0 - 22) := by linarith
      refine Or.inr ⟨-(16 * q.1.1 0 - 22), ?_, ?_, ?_⟩
      · rw [smoothAbs_of_three_lt ht']
        ring
      · rw [smoothAbs_of_three_lt ht', twistCoord_self_of_le (by linarith), hy]
      · rwa [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    · -- beyond the ball, on the line `x₁ = 1`: the cap, with `s = 16 x₀ - 22`
      refine Or.inl ⟨16 * q.1.1 0 - 22, ?_, ?_, hh⟩
      · rw [smoothAbs_of_three_lt ht]
        ring
      · rw [smoothAbs_of_three_lt ht, twistCoord_neg_left,
          twistCoord_self_of_le (by linarith), hy]
    · -- beyond the ball, on the line `x₁ = -1`: the cap, with `s = 22 - 16 x₀`
      have ht' : -(16 * q.1.1 0 - 22) < -3 := by linarith
      refine Or.inl ⟨-(16 * q.1.1 0 - 22), ?_, ?_, hh⟩
      · rw [smoothAbs_of_lt_neg_three ht']
        ring
      · rw [smoothAbs_of_lt_neg_three ht', neg_neg,
          twistCoord_self_of_le_neg (by linarith), hy]
    · -- in the ball, the arc nearer to the boundary
      refine Or.inr ⟨s, hx, hy, ?_⟩
      rwa [Real.smoothTransition.zero_of_nonpos (by linarith [(abs_le.1 hs).1]), sub_zero]
    · -- in the ball, the other arc
      exact Or.inl ⟨s, hx, hy, hh⟩
  · rintro (⟨s, hx, hy, hh⟩ | ⟨s, hx, hy, hh⟩)
    · -- the cap
      rcases lt_or_ge s (-3) with hs | hs
      · rw [smoothAbs_of_lt_neg_three hs] at hx hy
        rw [neg_neg, twistCoord_self_of_le_neg (by linarith)] at hy
        exact Or.inl (Or.inr ⟨by rw [hx]; linarith, Or.inr hy, hh⟩)
      · rcases le_or_gt s 3 with hs' | hs'
        · exact Or.inr ⟨s, abs_le.2 ⟨hs, hs'⟩, hh, Or.inr ⟨hx, hy⟩⟩
        · rw [smoothAbs_of_three_lt hs'] at hx hy
          rw [twistCoord_neg_left, twistCoord_self_of_le (by linarith)] at hy
          exact Or.inl (Or.inr ⟨by rw [hx]; linarith, Or.inl hy, hh⟩)
    · -- the arc
      rcases lt_or_ge s (-3) with hs | hs
      · rw [smoothAbs_of_lt_neg_three hs] at hx hy
        rw [twistCoord_neg_left, twistCoord_self_of_le_neg (by linarith)] at hy
        refine Or.inl (Or.inl ⟨by rw [hx]; linarith, Or.inl ⟨hy, ?_⟩⟩)
        rwa [show 1 - q.1.1 0 = -(3 / 8) - s / 16 by rw [hx]; ring]
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero] at hh
        rcases le_or_gt s 3 with hs' | hs'
        · exact Or.inr ⟨s, abs_le.2 ⟨hs, hs'⟩, hh, Or.inl ⟨hx, hy⟩⟩
        · rw [smoothAbs_of_three_lt hs'] at hx hy
          rw [twistCoord_self_of_le (by linarith)] at hy
          exact Or.inl (Or.inl ⟨by rw [hx]; linarith, Or.inr ⟨hy, hh⟩⟩)

/-! ### The smoothings in a chart at the boundary -/

/-- Replacing a part of a picture in a chart: if the set `A` is the picture `Pic` in the image
of the box `B` under `Q`, which is injective on `B`, and replacing the part of `Pic` in `C ⊆ B`
by `G ⊆ C` gives the picture `Pic'`, then replacing the part of `A` in the image of `C` by the
image of `G` gives the set which is `A` outside the image of `B` and `Pic'` inside. -/
private theorem diff_union_image_of_picture {M N : Type*} {Q : M → N} {B C G Pic Pic' : Set M}
    (hQ : InjOn Q B) (hC : C ⊆ B) (hG : G ⊆ C) {A : Set N}
    (hA : A ∩ Q '' B = Q '' (Pic ∩ B)) (hpic : Pic \ C ∪ G = Pic') :
    A \ Q '' C ∪ Q '' G = A \ Q '' B ∪ Q '' (Pic' ∩ B) := by
  subst hpic
  ext y
  constructor
  · rintro (⟨hyA, hyC⟩ | ⟨g, hg, rfl⟩)
    · by_cases hyB : y ∈ Q '' B
      · have hy : y ∈ Q '' (Pic ∩ B) := by
          rw [← hA]
          exact ⟨hyA, hyB⟩
        obtain ⟨p, ⟨hpP, hpB⟩, rfl⟩ := hy
        exact Or.inr ⟨p, ⟨Or.inl ⟨hpP, fun hpC => hyC ⟨p, hpC, rfl⟩⟩, hpB⟩, rfl⟩
      · exact Or.inl ⟨hyA, hyB⟩
    · exact Or.inr ⟨g, ⟨Or.inr hg, hC (hG hg)⟩, rfl⟩
  · rintro (⟨hyA, hyB⟩ | ⟨p, ⟨⟨hpP, hpC⟩ | hg, hpB⟩, rfl⟩)
    · exact Or.inl ⟨hyA, fun hyC => hyB (image_mono hC hyC)⟩
    · have hy : Q p ∈ A ∩ Q '' B := by
        rw [hA]
        exact ⟨p, ⟨hpP, hpB⟩, rfl⟩
      refine Or.inl ⟨hy.1, ?_⟩
      rintro ⟨c, hc, hcp⟩
      exact hpC (hQ (hC hc) hpB hcp ▸ hc)
    · exact Or.inr ⟨p, hg, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- A chart at the boundary with a change of heights is injective on the standard half-ball. -/
private theorem IsOrientedHalfDisc.injOn_prodMap (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) : InjOn (Prod.map ψ f) standardHalfBall := fun _ hp _ hq hpq =>
  Prod.ext (hψ.2.2.1 hp.1 hq.1 (congrArg Prod.fst hpq))
    ((strictMono_of_deriv_pos hf.2).injective (congrArg Prod.snd hpq))

/-- **The crossing in a chart at the boundary.**  A set which is the crossed strands in the
half-ball of a chart `ψ × f` at the boundary is the standard crossing of two ribbons in the ball
of the crossing of that chart. -/
theorem IsOrientedHalfDisc.inter_image_crossModel (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {A : Set (S × ℝ)}
    (hA : A ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (crossStrands ∩ standardHalfBall)) :
    A ∩ (fun p => Prod.map ψ f (crossModel p)) '' standardBall =
      (fun p => Prod.map ψ f (crossModel p)) '' (ribbonCrossing ∩ standardBall) := by
  have hQ := hψ.injOn_prodMap hf
  rw [← image_image (Prod.map ψ f) crossModel, ← image_image (Prod.map ψ f) crossModel,
    ← crossStrands_inter_image_crossModel]
  ext y
  constructor
  · rintro ⟨hyA, c, hc, rfl⟩
    have hy : Prod.map ψ f c ∈ Prod.map ψ f '' (crossStrands ∩ standardHalfBall) := by
      rw [← hA]
      exact ⟨hyA, c, image_crossModel_standardBall_subset hc, rfl⟩
    obtain ⟨p, ⟨hpP, hpB⟩, hpc⟩ := hy
    exact ⟨c, ⟨hQ hpB (image_crossModel_standardBall_subset hc) hpc ▸ hpP, hc⟩, rfl⟩
  · rintro ⟨c, ⟨hcP, hc⟩, rfl⟩
    have hy : Prod.map ψ f c ∈ A ∩ Prod.map ψ f '' standardHalfBall := by
      rw [hA]
      exact ⟨c, ⟨hcP, image_crossModel_standardBall_subset hc⟩, rfl⟩
    exact ⟨hy.1, c, hc, rfl⟩

/-- **The `B`-smoothing in a chart at the boundary.**  Let the set `A` be the crossed strands in
the half-ball of a chart `ψ × f` at the boundary.  Replacing its part in the ball of the
crossing by the image of the standard `B`-smoothing gives the set which is `A` outside the
half-ball and the standard strands inside. -/
theorem IsOrientedHalfDisc.diff_union_image_bSmoothing (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {A : Set (S × ℝ)}
    (hA : A ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (crossStrands ∩ standardHalfBall)) :
    A \ (fun p => Prod.map ψ f (crossModel p)) '' standardBall ∪
        (fun p => Prod.map ψ f (crossModel p)) '' (ribbonBSmoothing ∩ standardBall) =
      A \ Prod.map ψ f '' standardHalfBall ∪ Prod.map ψ f '' (endStrands ∩ standardHalfBall) := by
  rw [← image_image (Prod.map ψ f) crossModel, ← image_image (Prod.map ψ f) crossModel]
  exact diff_union_image_of_picture (hψ.injOn_prodMap hf) image_crossModel_standardBall_subset
    (image_mono inter_subset_right) hA crossStrands_diff_union_bSmoothing

/-- **The `A`-smoothing in a chart at the boundary.**  Let the set `A` be the crossed strands in
the half-ball of a chart `ψ × f` at the boundary.  Replacing its part in the ball of the
crossing by the image of the standard `A`-smoothing gives the set which is `A` outside the
half-ball and, inside, the cap `Skein.crossCap` and the arc `Skein.crossArc`. -/
theorem IsOrientedHalfDisc.diff_union_image_aSmoothing (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {A : Set (S × ℝ)}
    (hA : A ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (crossStrands ∩ standardHalfBall)) :
    A \ (fun p => Prod.map ψ f (crossModel p)) '' standardBall ∪
        (fun p => Prod.map ψ f (crossModel p)) '' (ribbonASmoothing ∩ standardBall) =
      A \ Prod.map ψ f '' standardHalfBall ∪
        Prod.map ψ f '' ((crossCap ∪ crossArc) ∩ standardHalfBall) := by
  rw [← image_image (Prod.map ψ f) crossModel, ← image_image (Prod.map ψ f) crossModel]
  exact diff_union_image_of_picture (hψ.injOn_prodMap hf) image_crossModel_standardBall_subset
    (image_mono inter_subset_right) hA crossStrands_diff_union_aSmoothing

end Skein
