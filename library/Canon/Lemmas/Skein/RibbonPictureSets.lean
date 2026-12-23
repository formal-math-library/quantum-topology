/-
The three ribbon pictures of the skein relation of tangles as explicit subsets of `ℝ³`: their
images under the flattening diffeomorphism and under the reflection in the first coordinate.
-/
import Canon.Lemmas.Skein.RibbonSmoothingLinking
import Canon.Lemmas.Skein.Mirror

/-!
# The ribbon pictures as explicit sets

The skein relation of tangles is drawn with three subsets of `ℝ³`: the crossing of two vertical
ribbons over the coordinate axes, and the vertical ribbons over the two smoothings of the
crossing of the axes.  Here these subsets are written out as sets of points, without the names
they carry in the skein relation, and two facts on them are proved.

* The flattening diffeomorphism `Skein.ribbonFlatten` maps the part of each picture in the
  standard ball onto the flattened picture of the same name, a union of two rectangles.
* The reflection `Skein.crossingMirror` in the first coordinate maps the crossing of ribbons onto
  itself and exchanges the two smoothings.

## Main statements

* `Skein.image_ribbonFlatten_crossing`, `Skein.image_ribbonFlatten_zeroSmoothing`,
  `Skein.image_ribbonFlatten_inftySmoothing`: the three flattened pictures.
* `Skein.image_crossingMirror_ribbonCrossing`, `Skein.image_crossingMirror_ribbonZero`,
  `Skein.image_crossingMirror_ribbonInfty`: the three reflected pictures.
-/

open Set

noncomputable section

namespace Skein

/-! ### The pictures inside the standard ball as unions of rectangles -/

/-- Inside the standard ball the crossing of the two vertical ribbons over the coordinate axes
is the union of the rectangles `[-3, 3] × [-1, 1]` of its upper and of its lower ribbon. -/
theorem ribbonCrossingSet_inter_standardBall :
    ({p : EuclideanSpace ℝ (Fin 3) |
          p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
        {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩
          standardBall =
      (fun p : ℝ × ℝ => (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ''
          (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        (fun p : ℝ × ℝ => (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ''
          (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  ext p
  constructor
  · rintro ⟨hp | hp, hC⟩
    · left
      rw [mem_standardBall_iff] at hC
      obtain ⟨h1, h2⟩ := hp
      have h2' := abs_le.mp h2
      refine ⟨(p 0, 4 * (p 2 - hill (p 0))), ⟨abs_le.mp hC.1, ?_⟩, ?_⟩
      · constructor <;> simp only [hill] <;> linarith [h2'.1, h2'.2]
      · ext i
        fin_cases i
        · simp
        · simp [h1]
        · simp
    · right
      rw [mem_standardBall_iff] at hC
      obtain ⟨h1, h2⟩ := hp
      have h2' := abs_le.mp h2
      refine ⟨(p 1, 4 * (p 2 + hill (p 1))), ⟨abs_le.mp hC.2.1, ?_⟩, ?_⟩
      · constructor <;> simp only [hill] <;> linarith [h2'.1, h2'.2]
      · ext i
        fin_cases i
        · simp [h1]
        · simp
        · simp
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
      have e0 : (!₂[q.1, 0, hill q.1 + q.2 / 4] : EuclideanSpace ℝ (Fin 3)) 0 = q.1 := by simp
      have e1 : (!₂[q.1, 0, hill q.1 + q.2 / 4] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by simp
      have e2 : (!₂[q.1, 0, hill q.1 + q.2 / 4] : EuclideanSpace ℝ (Fin 3)) 2 =
          hill q.1 + q.2 / 4 := by simp
      refine ⟨Or.inl ⟨e1, ?_⟩, ?_⟩
      · rw [e2, e0]
        change |hill q.1 + q.2 / 4 - hill q.1| ≤ 1 / 4
        rw [add_sub_cancel_left]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [mem_standardBall_iff, e0, e1, e2]
        refine ⟨abs_le.mpr ⟨h1, h2⟩, by norm_num, abs_le.mpr ⟨?_, ?_⟩⟩
        · linarith [hill_nonneg q.1]
        · linarith [hill_le_one q.1]
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
      have e0 : (!₂[0, q.1, -hill q.1 + q.2 / 4] : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by simp
      have e1 : (!₂[0, q.1, -hill q.1 + q.2 / 4] : EuclideanSpace ℝ (Fin 3)) 1 = q.1 := by simp
      have e2 : (!₂[0, q.1, -hill q.1 + q.2 / 4] : EuclideanSpace ℝ (Fin 3)) 2 =
          -hill q.1 + q.2 / 4 := by simp
      refine ⟨Or.inr ⟨e0, ?_⟩, ?_⟩
      · rw [e2, e1]
        change |-hill q.1 + q.2 / 4 + hill q.1| ≤ 1 / 4
        rw [show -hill q.1 + q.2 / 4 + hill q.1 = q.2 / 4 by ring]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [mem_standardBall_iff, e0, e1, e2]
        refine ⟨by norm_num, abs_le.mpr ⟨h1, h2⟩, abs_le.mpr ⟨?_, ?_⟩⟩
        · linarith [hill_le_one q.1]
        · linarith [hill_nonneg q.1]

/-- Inside the standard ball the vertical ribbon over the `0`-smoothing of the crossing of the
axes is the union of the ribbons over its two arcs. -/
theorem ribbonZeroSet_inter_standardBall :
    {p : EuclideanSpace ℝ (Fin 3) | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩
        standardBall =
      ribbonArc (-1) 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        ribbonArc 1 (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  rw [image_ribbonArc (by norm_num) (by norm_num), image_ribbonArc (by norm_num) (by norm_num),
    ← union_inter_distrib_right]
  congr 1
  ext p
  have hpos := smoothAbs_pos (p 0 + p 1)
  have e1 : (1 : ℝ) * p 1 - -1 * p 0 = p 0 + p 1 := by ring
  have e2 : (-1 : ℝ) * p 1 - 1 * p 0 = -(p 0 + p 1) := by ring
  simp only [mem_ofPred_eq, mem_union, e1, e2, smoothAbs_neg]
  constructor
  · rintro ⟨hz, h⟩
    rcases abs_cases (p 1 - p 0) with ⟨h', -⟩ | ⟨h', -⟩
    · exact Or.inl ⟨hz, by linarith⟩
    · exact Or.inr ⟨hz, by linarith⟩
  · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
    · exact ⟨hz, by rw [abs_of_nonneg (by linarith)]; linarith⟩
    · exact ⟨hz, by rw [abs_of_nonpos (by linarith)]; linarith⟩

/-- Inside the standard ball the vertical ribbon over the `∞`-smoothing of the crossing of the
axes is the union of the ribbons over its two arcs. -/
theorem ribbonInftySet_inter_standardBall :
    {p : EuclideanSpace ℝ (Fin 3) | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} ∩
        standardBall =
      ribbonArc (-1) (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        ribbonArc 1 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  rw [image_ribbonArc (by norm_num) (by norm_num), image_ribbonArc (by norm_num) (by norm_num),
    ← union_inter_distrib_right]
  congr 1
  ext p
  have hpos := smoothAbs_pos (p 1 - p 0)
  have e1 : (-1 : ℝ) * p 1 - -1 * p 0 = -(p 1 - p 0) := by ring
  have e2 : (1 : ℝ) * p 1 - 1 * p 0 = p 1 - p 0 := by ring
  simp only [mem_ofPred_eq, mem_union, e1, e2, smoothAbs_neg]
  constructor
  · rintro ⟨hz, h⟩
    rcases abs_cases (p 0 + p 1) with ⟨h', -⟩ | ⟨h', -⟩
    · exact Or.inr ⟨hz, by linarith⟩
    · exact Or.inl ⟨hz, by linarith⟩
  · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
    · exact ⟨hz, by rw [abs_of_nonpos (by linarith)]; linarith⟩
    · exact ⟨hz, by rw [abs_of_nonneg (by linarith)]; linarith⟩

/-! ### The flattened pictures -/

/-- **The flattened crossing of ribbons.**  The flattening diffeomorphism maps the part in the
standard ball of the crossing of the two vertical ribbons over the coordinate axes onto the
flattened crossing. -/
theorem image_ribbonFlatten_crossing :
    ribbonFlatten ''
        (({p : EuclideanSpace ℝ (Fin 3) |
              p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
            {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩
          standardBall) = flatCrossing := by
  rw [ribbonCrossingSet_inter_standardBall, image_union, image_image, image_image]
  rfl

/-- **The flattened `0`-smoothing.**  The flattening diffeomorphism maps the part in the standard
ball of the vertical ribbon over the `0`-smoothing onto the flattened `0`-smoothing. -/
theorem image_ribbonFlatten_zeroSmoothing :
    ribbonFlatten ''
        ({p : EuclideanSpace ℝ (Fin 3) |
            |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩ standardBall) =
      flatZeroSmoothing := by
  rw [ribbonZeroSet_inter_standardBall, image_union, image_image, image_image]
  rfl

/-- **The flattened `∞`-smoothing.**  The flattening diffeomorphism maps the part in the standard
ball of the vertical ribbon over the `∞`-smoothing onto the flattened `∞`-smoothing. -/
theorem image_ribbonFlatten_inftySmoothing :
    ribbonFlatten ''
        ({p : EuclideanSpace ℝ (Fin 3) |
            |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} ∩ standardBall) =
      flatInftySmoothing := by
  rw [ribbonInftySet_inter_standardBall, image_union, image_image, image_image]
  rfl

/-! ### The reflected pictures -/

/-- The reflection in the first coordinate reverses the direction of the upper ribbon of the
crossing. -/
theorem crossingMirror_ribbonOver (x s : ℝ) :
    crossingMirror (!₂[x, 0, hill x + s / 4] : EuclideanSpace ℝ (Fin 3)) =
      !₂[-x, 0, hill (-x) + s / 4] := by
  rw [crossingMirror_apply]
  ext k
  fin_cases k <;> simp [hill_neg]

/-- The reflection in the first coordinate fixes every point of the lower ribbon of the
crossing. -/
theorem crossingMirror_ribbonUnder (y s : ℝ) :
    crossingMirror (!₂[0, y, -hill y + s / 4] : EuclideanSpace ℝ (Fin 3)) =
      !₂[0, y, -hill y + s / 4] := by
  rw [crossingMirror_apply]
  ext k
  fin_cases k <;> simp

/-- The reflection in the first coordinate maps the crossing of the two vertical ribbons over
the coordinate axes onto itself. -/
theorem image_crossingMirror_ribbonCrossing :
    crossingMirror ''
        ({p : EuclideanSpace ℝ (Fin 3) |
            p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
          {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) =
      {p : EuclideanSpace ℝ (Fin 3) |
          p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
        {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4} := by
  rw [image_crossingMirror]
  ext p
  simp only [mem_ofPred_eq, mem_union]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [neg_mul_neg, neg_eq_zero]

/-- The reflection in the first coordinate carries the vertical ribbon over the `0`-smoothing
onto the vertical ribbon over the `∞`-smoothing. -/
theorem image_crossingMirror_ribbonZero :
    crossingMirror ''
        {p : EuclideanSpace ℝ (Fin 3) | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} =
      {p | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} := by
  rw [image_crossingMirror]
  ext p
  simp only [mem_ofPred_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [show p 1 - -p 0 = p 0 + p 1 by ring, show -p 0 + p 1 = p 1 - p 0 by ring]

/-- The reflection in the first coordinate carries the vertical ribbon over the `∞`-smoothing
onto the vertical ribbon over the `0`-smoothing. -/
theorem image_crossingMirror_ribbonInfty :
    crossingMirror ''
        {p : EuclideanSpace ℝ (Fin 3) | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} =
      {p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} := by
  rw [← image_crossingMirror_ribbonZero, ← image_comp]
  have : (crossingMirror ∘ crossingMirror : EuclideanSpace ℝ (Fin 3) → _) = id :=
    funext crossingMirror_crossingMirror
  rw [this, image_id]

end Skein
