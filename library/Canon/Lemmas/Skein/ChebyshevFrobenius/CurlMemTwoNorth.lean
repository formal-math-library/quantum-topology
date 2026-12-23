import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcImage
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlModel

/-!
# The second strand of the curl in its cell: the finger and the northern arc

The second cell of the curl of the corner model is, in the cube, the slab `|z| ≤ 1/10` over the
region of the plan between two levels of the function `x + y - smoothAbs (80 (y - x)) / 80`,
cut by the two faces of the cube.  This file gives a criterion for a point to satisfy the
conditions of that description, and applies it to four pieces of the second strand of the
`0`-smoothing of the corner model: the finger from its bottom back to the western arm, the sag
from its bottom back to the southern arm, and the two bands of the flat cross around the
corners from the western to the northern arm and from the eastern to the southern arm.

* `Skein.KCF.curlCellTwo_level_of_bounds`: the criterion.
* `Skein.KCF.cornerFinger_curlCellTwo_level`: the finger, for the parameters `1/2 ≤ τ ≤ 16`.
* `Skein.KCF.smoothingStrip_north_curlCellTwo_level`: the northern arc, for `-5/2 ≤ T ≤ 11/4`.
* `Skein.KCF.cornerSag_curlCellTwo_level`: the sag, for the parameters `1/2 ≤ τ ≤ 16`.
* `Skein.KCF.smoothingStrip_east_curlCellTwo_level`: the eastern arc, for `-11/4 ≤ T ≤ 5/2`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-- **A criterion for the second cell of the curl.**  A point of the cube at a height `|z| ≤ 1/10`
whose plan has one coordinate at most `4/5`, and both coordinates at least `-(14/5)`, or both at
least `-(449/160)` and different by at least `3/160`, satisfies the four conditions which
describe the image of the second cell. -/
theorem curlCellTwo_level_of_bounds {x : EuclideanSpace ℝ (Fin 3)} (hz : |x 2| ≤ 1 / 10)
    (h0 : x 0 ≤ 3) (h1 : x 1 ≤ 3) (hmin : x 0 ≤ 4 / 5 ∨ x 1 ≤ 4 / 5)
    (hlow : (-(14 / 5) ≤ x 0 ∧ -(14 / 5) ≤ x 1) ∨
      (3 / 160 ≤ |x 1 - x 0| ∧ -(449 / 160) ≤ x 0 ∧ -(449 / 160) ≤ x 1)) :
    |x 2| ≤ 1 / 10 ∧
      -(449 / 80) ≤ x 0 + x 1 - smoothAbs (80 * (x 1 - x 0)) / 80 ∧
      x 0 + x 1 - smoothAbs (80 * (x 1 - x 0)) / 80 ≤ 8 / 5 ∧
      |x 1 - x 0| ≤ 3 - (x 0 + x 1 - smoothAbs (80 * (x 1 - x 0)) / 80) / 2 := by
  have habs : |80 * (x 1 - x 0)| = 80 * |x 1 - x 0| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 80)]
  have hge : |x 1 - x 0| ≤ smoothAbs (80 * (x 1 - x 0)) / 80 := by
    have := abs_le_smoothAbs (80 * (x 1 - x 0))
    rw [habs] at this
    linarith
  have hle : smoothAbs (80 * (x 1 - x 0)) / 80 ≤ |x 1 - x 0| + 1 / 80 := by
    have := smoothAbs_le (80 * (x 1 - x 0))
    rw [habs] at this
    linarith
  have hd := abs_le.1 (le_refl |x 1 - x 0|)
  have hd' := le_abs_self (x 1 - x 0)
  have hd'' := neg_abs_le (x 1 - x 0)
  refine ⟨hz, ?_, ?_, ?_⟩
  · rcases hlow with ⟨l0, l1⟩ | ⟨hfar, l0, l1⟩
    · rcases abs_cases (x 1 - x 0) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
    · have heq : smoothAbs (80 * (x 1 - x 0)) / 80 = |x 1 - x 0| := by
        rw [smoothAbs_eq_abs_of_le (by rw [habs]; linarith), habs]
        ring
      rw [heq]
      rcases abs_cases (x 1 - x 0) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  · rcases abs_cases (x 1 - x 0) with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases hmin with hm | hm <;> linarith
  · rcases abs_cases (x 1 - x 0) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

/-- **The finger in the second cell of the curl.**  From its bottom back to the western arm,
the finger of the corner model satisfies the four conditions which describe the image of the
second cell. -/
theorem cornerFinger_curlCellTwo_level {τ s : ℝ} (hτ : τ ∈ Icc (1 / 2 : ℝ) 16)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    |cornerFinger (τ, s) 2| ≤ 1 / 10 ∧
      -(449 / 80) ≤ cornerFinger (τ, s) 0 + cornerFinger (τ, s) 1 -
        smoothAbs (80 * (cornerFinger (τ, s) 1 - cornerFinger (τ, s) 0)) / 80 ∧
      cornerFinger (τ, s) 0 + cornerFinger (τ, s) 1 -
        smoothAbs (80 * (cornerFinger (τ, s) 1 - cornerFinger (τ, s) 0)) / 80 ≤ 8 / 5 ∧
      |cornerFinger (τ, s) 1 - cornerFinger (τ, s) 0| ≤ 3 - (cornerFinger (τ, s) 0 +
        cornerFinger (τ, s) 1 -
          smoothAbs (80 * (cornerFinger (τ, s) 1 - cornerFinger (τ, s) 0)) / 80) / 2 := by
  have hz := cornerFinger_two_mem (τ, s)
  have hy := cornerFinger_one_mem (q := (τ, s)) (abs_le.2 hs)
  have hx : cornerFinger (τ, s) 0 = -(14 / 5) + 1 / 20 * τ := rfl
  refine curlCellTwo_level_of_bounds (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    (by rw [hx]; linarith [hτ.2]) (by linarith [hy.2]) (Or.inl (by rw [hx]; linarith [hτ.2])) ?_
  rcases le_total (-(14 / 5)) (cornerFinger (τ, s) 1) with h | h
  · exact Or.inl ⟨by rw [hx]; linarith [hτ.1], h⟩
  · refine Or.inr ⟨?_, by rw [hx]; linarith [hτ.1], by linarith [hy.1]⟩
    rw [abs_of_nonpos (by rw [hx]; linarith [hτ.1]), hx]
    linarith [hτ.1]

/-- **The northern arc in the second cell of the curl.**  The band of the flat cross around the
corner from the western to the northern arm satisfies, from the place `x = -(11/4)` of the
western arm on, the four conditions which describe the image of the second cell. -/
theorem smoothingStrip_north_curlCellTwo_level {T s : ℝ} (hT : T ∈ Icc (-(5 / 2) : ℝ) (11 / 4))
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    |smoothingStrip (axis 2) (axis 1) (T, s) 2| ≤ 1 / 10 ∧
      -(449 / 80) ≤ smoothingStrip (axis 2) (axis 1) (T, s) 0 +
        smoothingStrip (axis 2) (axis 1) (T, s) 1 -
          smoothAbs (80 * (smoothingStrip (axis 2) (axis 1) (T, s) 1 -
            smoothingStrip (axis 2) (axis 1) (T, s) 0)) / 80 ∧
      smoothingStrip (axis 2) (axis 1) (T, s) 0 + smoothingStrip (axis 2) (axis 1) (T, s) 1 -
        smoothAbs (80 * (smoothingStrip (axis 2) (axis 1) (T, s) 1 -
          smoothingStrip (axis 2) (axis 1) (T, s) 0)) / 80 ≤ 8 / 5 ∧
      |smoothingStrip (axis 2) (axis 1) (T, s) 1 - smoothingStrip (axis 2) (axis 1) (T, s) 0| ≤
        3 - (smoothingStrip (axis 2) (axis 1) (T, s) 0 +
          smoothingStrip (axis 2) (axis 1) (T, s) 1 -
            smoothAbs (80 * (smoothingStrip (axis 2) (axis 1) (T, s) 1 -
              smoothingStrip (axis 2) (axis 1) (T, s) 0)) / 80) / 2 := by
  have hmem : smoothingStrip (axis 2) (axis 1) (T, s) ∈
      smoothingStrip (axis 2) (axis 1) '' (Icc (-(5 / 2) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨(T, s), ⟨hT, hs⟩, rfl⟩
  rw [image_smoothingStrip_Icc (d := 2) (d' := 1) (by decide) (by norm_num) (by norm_num)]
    at hmem
  obtain ⟨⟨hz, hreg⟩, hA, hB⟩ := hmem
  set p := smoothingStrip (axis 2) (axis 1) (T, s) with hp
  have e1 : (axis 2).1 = -1 := rfl
  have e2 : (axis 2).2 = 0 := rfl
  have e3 : (axis 1).1 = 0 := rfl
  have e4 : (axis 1).2 = 1 := rfl
  simp only [e1, e2, e3, e4] at hreg hA hB
  have hsa := abs_le_smoothAbs (p 0 * 0 + p 1 * 1 - (p 0 * -1 + p 1 * 0))
  have hr := abs_le.1 hreg
  have hsa' := abs_le.1 hsa
  refine curlCellTwo_level_of_bounds (by rw [hz]; norm_num) (by linarith [hr.1, hsa'.1])
    (by linarith) (Or.inl (by linarith [hr.1, hsa'.1])) (Or.inl ⟨by linarith, ?_⟩)
  linarith [hr.1, hsa'.2]

/-- **The sag in the second cell of the curl.**  From its bottom back to the southern arm, the
sag of the corner model satisfies the four conditions which describe the image of the second
cell. -/
theorem cornerSag_curlCellTwo_level {τ s : ℝ} (hτ : τ ∈ Icc (1 / 2 : ℝ) 16)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    |cornerSag (τ, s) 2| ≤ 1 / 10 ∧
      -(449 / 80) ≤ cornerSag (τ, s) 0 + cornerSag (τ, s) 1 -
        smoothAbs (80 * (cornerSag (τ, s) 1 - cornerSag (τ, s) 0)) / 80 ∧
      cornerSag (τ, s) 0 + cornerSag (τ, s) 1 -
        smoothAbs (80 * (cornerSag (τ, s) 1 - cornerSag (τ, s) 0)) / 80 ≤ 8 / 5 ∧
      |cornerSag (τ, s) 1 - cornerSag (τ, s) 0| ≤ 3 - (cornerSag (τ, s) 0 +
        cornerSag (τ, s) 1 -
          smoothAbs (80 * (cornerSag (τ, s) 1 - cornerSag (τ, s) 0)) / 80) / 2 := by
  have hz := cornerSag_two_mem (τ, s)
  have hx := cornerSag_zero_mem (q := (τ, s)) (abs_le.2 hs)
  have hy : cornerSag (τ, s) 1 = -(14 / 5) + 1 / 20 * τ := cornerSag_apply_one (τ, s)
  refine curlCellTwo_level_of_bounds (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    (by linarith [hx.2]) (by rw [hy]; linarith [hτ.2]) (Or.inr (by rw [hy]; linarith [hτ.2])) ?_
  rcases le_total (-(14 / 5)) (cornerSag (τ, s) 0) with h | h
  · exact Or.inl ⟨h, by rw [hy]; linarith [hτ.1]⟩
  · refine Or.inr ⟨?_, by linarith [hx.1], by rw [hy]; linarith [hτ.1]⟩
    rw [abs_of_nonneg (by rw [hy]; linarith [hτ.1]), hy]
    linarith [hτ.1]

/-- **The eastern arc in the second cell of the curl.**  The band of the flat cross around the
corner from the eastern to the southern arm satisfies, up to the place `y = -(11/4)` of the
southern arm, the four conditions which describe the image of the second cell. -/
theorem smoothingStrip_east_curlCellTwo_level {T s : ℝ} (hT : T ∈ Icc (-(11 / 4) : ℝ) (5 / 2))
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    |smoothingStrip (axis 0) (axis 3) (T, s) 2| ≤ 1 / 10 ∧
      -(449 / 80) ≤ smoothingStrip (axis 0) (axis 3) (T, s) 0 +
        smoothingStrip (axis 0) (axis 3) (T, s) 1 -
          smoothAbs (80 * (smoothingStrip (axis 0) (axis 3) (T, s) 1 -
            smoothingStrip (axis 0) (axis 3) (T, s) 0)) / 80 ∧
      smoothingStrip (axis 0) (axis 3) (T, s) 0 + smoothingStrip (axis 0) (axis 3) (T, s) 1 -
        smoothAbs (80 * (smoothingStrip (axis 0) (axis 3) (T, s) 1 -
          smoothingStrip (axis 0) (axis 3) (T, s) 0)) / 80 ≤ 8 / 5 ∧
      |smoothingStrip (axis 0) (axis 3) (T, s) 1 - smoothingStrip (axis 0) (axis 3) (T, s) 0| ≤
        3 - (smoothingStrip (axis 0) (axis 3) (T, s) 0 +
          smoothingStrip (axis 0) (axis 3) (T, s) 1 -
            smoothAbs (80 * (smoothingStrip (axis 0) (axis 3) (T, s) 1 -
              smoothingStrip (axis 0) (axis 3) (T, s) 0)) / 80) / 2 := by
  have hmem : smoothingStrip (axis 0) (axis 3) (T, s) ∈
      smoothingStrip (axis 0) (axis 3) '' (Icc (-(11 / 4) : ℝ) (5 / 2) ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨(T, s), ⟨hT, hs⟩, rfl⟩
  rw [image_smoothingStrip_Icc (d := 0) (d' := 3) (by decide) (by norm_num) (by norm_num)]
    at hmem
  obtain ⟨⟨hz, hreg⟩, hA, hB⟩ := hmem
  set p := smoothingStrip (axis 0) (axis 3) (T, s) with hp
  have e1 : (axis 0).1 = 1 := rfl
  have e2 : (axis 0).2 = 0 := rfl
  have e3 : (axis 3).1 = 0 := rfl
  have e4 : (axis 3).2 = -1 := rfl
  simp only [e1, e2, e3, e4] at hreg hA hB
  have hsa := abs_le_smoothAbs (p 0 * 0 + p 1 * -1 - (p 0 * 1 + p 1 * 0))
  have hr := abs_le.1 hreg
  have hsa' := abs_le.1 hsa
  refine curlCellTwo_level_of_bounds (by rw [hz]; norm_num) (by linarith)
    (by linarith [hr.1, hsa'.1]) (Or.inr (by linarith [hr.1, hsa'.1]))
    (Or.inl ⟨?_, by linarith⟩)
  linarith [hr.1, hsa'.2]

end Skein.KCF
