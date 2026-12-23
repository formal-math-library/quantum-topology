import Canon.Models.TangleStacking.StraightZone

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w} (T₁ T₂ : RibbonTangle Lab)

/-- A common straight width of two tangles, at most `¼`. -/
def juxtWidth : ℝ :=
  min (min (exists_straightAt T₁).choose (exists_straightAt T₂).choose) (1 / 4)

/-- The common straight width is positive. -/
theorem juxtWidth_pos : 0 < juxtWidth T₁ T₂ :=
  lt_min (lt_min (exists_straightAt T₁).choose_spec.1 (exists_straightAt T₂).choose_spec.1)
    (by norm_num)

/-- The common straight width is at most `¼`. -/
theorem juxtWidth_le : juxtWidth T₁ T₂ ≤ 1 / 4 := min_le_right _ _

/-- The left tangle is straight at the common width. -/
theorem straightAt_juxtWidth_left : StraightAt T₁ (juxtWidth T₁ T₂) :=
  (exists_straightAt T₁).choose_spec.mono (juxtWidth_pos T₁ T₂)
    ((min_le_left _ _).trans (min_le_left _ _))

/-- The right tangle is straight at the common width. -/
theorem straightAt_juxtWidth_right : StraightAt T₂ (juxtWidth T₁ T₂) :=
  (exists_straightAt T₂).choose_spec.mono (juxtWidth_pos T₁ T₂)
    ((min_le_left _ _).trans (min_le_right _ _))

/-- A bound for the horizontal coordinate of a tangle. -/
def fstBound (T : RibbonTangle Lab) : ℝ := (exists_abs_fst_le T).choose

/-- The horizontal bound is nonnegative. -/
theorem fstBound_nonneg (T : RibbonTangle Lab) : 0 ≤ fstBound T :=
  (exists_abs_fst_le T).choose_spec.1

/-- Every point of the tangle lies within the horizontal bound. -/
theorem abs_fst_le_fstBound (T : RibbonTangle Lab) (x) : |(T.toFun x).1| ≤ fstBound T :=
  (exists_abs_fst_le T).choose_spec.2 x

/-- The far shift `M`, beyond both tangles. -/
def farShift : ℝ :=
  fstBound T₁ + fstBound T₂ + T₁.source.length + T₁.target.length + 1

/-- The horizontal shift `c h` of the right tangle at height `h`. -/
def juxtShift (h : ℝ) : ℝ :=
  farShift T₁ T₂ - (farShift T₁ T₂ - T₁.source.length) * cutoff (juxtWidth T₁ T₂ / 2) h -
    (farShift T₁ T₂ - T₁.target.length) * cutoff (juxtWidth T₁ T₂ / 2) (1 - h)

/-- The separating curve `x = g h`. -/
def juxtSep (h : ℝ) : ℝ :=
  (farShift T₁ T₂ - fstBound T₂ - 1 / 2) -
    (farShift T₁ T₂ - fstBound T₂ - T₁.source.length) * cutoff (juxtWidth T₁ T₂ / 2) h -
    (farShift T₁ T₂ - fstBound T₂ - T₁.target.length) * cutoff (juxtWidth T₁ T₂ / 2) (1 - h)

/-- The shift is smooth. -/
theorem contDiff_juxtShift : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (juxtShift T₁ T₂) := by
  unfold juxtShift
  have h1 := contDiff_cutoff (juxtWidth T₁ T₂ / 2)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun h : ℝ => cutoff (juxtWidth T₁ T₂ / 2) (1 - h) :=
    h1.comp (contDiff_const.sub contDiff_id)
  exact (contDiff_const.sub (contDiff_const.mul h1)).sub (contDiff_const.mul h2)

/-- The separating curve is continuous. -/
theorem continuous_juxtSep : Continuous (juxtSep T₁ T₂) := by
  unfold juxtSep
  have h1 := (contDiff_cutoff (juxtWidth T₁ T₂ / 2)).continuous
  fun_prop

/-- Near the bottom plane the shift is the number of bottom ends of the left tangle. -/
theorem juxtShift_of_le {h : ℝ} (hh : h ≤ juxtWidth T₁ T₂ / 2) :
    juxtShift T₁ T₂ h = T₁.source.length := by
  have hw := juxtWidth_pos T₁ T₂
  have hw' := juxtWidth_le T₁ T₂
  unfold juxtShift
  rw [cutoff_of_le (by linarith) hh, cutoff_of_ge (by linarith) (by linarith)]
  ring

/-- Near the top plane the shift is the number of top ends of the left tangle. -/
theorem juxtShift_of_ge {h : ℝ} (hh : 1 - juxtWidth T₁ T₂ / 2 ≤ h) :
    juxtShift T₁ T₂ h = T₁.target.length := by
  have hw := juxtWidth_pos T₁ T₂
  have hw' := juxtWidth_le T₁ T₂
  unfold juxtShift
  rw [cutoff_of_le (by linarith) (by linarith : 1 - h ≤ juxtWidth T₁ T₂ / 2),
    cutoff_of_ge (by linarith) (by linarith : 2 * (juxtWidth T₁ T₂ / 2) ≤ h)]
  ring

/-- The left tangle lies left of the separating curve. -/
theorem fst_lt_juxtSep (x : (Fin T₁.bands × I × I) ⊕ (Fin T₁.annuli × Circle × I)) :
    (T₁.toFun x).1 < juxtSep T₁ T₂ (T₁.toFun x).2.2 := by
  set h := (T₁.toFun x).2.2 with hh
  have hw := juxtWidth_pos T₁ T₂
  have hw' := juxtWidth_le T₁ T₂
  have hS := straightAt_juxtWidth_left T₁ T₂
  have hI := T₁.mem_Icc x
  have hR₁ := abs_le.1 (abs_fst_le_fstBound T₁ x)
  have hR₂ := fstBound_nonneg T₂
  have hR₁' := fstBound_nonneg T₁
  have hn : (0 : ℝ) ≤ T₁.source.length := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ T₁.target.length := Nat.cast_nonneg _
  set δ := juxtWidth T₁ T₂ / 2 with hδ
  have s0 := cutoff_nonneg δ h
  have s1 := cutoff_le_one δ h
  have t0 := cutoff_nonneg δ (1 - h)
  have t1 := cutoff_le_one δ (1 - h)
  unfold juxtSep farShift
  rcases lt_or_ge h (juxtWidth T₁ T₂) with hl | hl
  · have hb := bottom_fst_mem hS (by linarith) x hl
    rw [cutoff_of_ge (by linarith) (by linarith [hI.1] : 2 * δ ≤ 1 - h)]
    nlinarith
  rcases lt_or_ge (1 - juxtWidth T₁ T₂) h with hu | hu
  · have hb := top_fst_mem hS (by linarith) x hu
    rw [cutoff_of_ge (by linarith) (by linarith : 2 * δ ≤ h)]
    nlinarith
  · rw [cutoff_of_ge (by linarith) (by linarith : 2 * δ ≤ h),
      cutoff_of_ge (by linarith) (by linarith : 2 * δ ≤ 1 - h)]
    linarith

/-- The moved right tangle lies right of the separating curve. -/
theorem juxtSep_lt_shift (x : (Fin T₂.bands × I × I) ⊕ (Fin T₂.annuli × Circle × I)) :
    juxtSep T₁ T₂ (T₂.toFun x).2.2 < (T₂.toFun x).1 + juxtShift T₁ T₂ (T₂.toFun x).2.2 := by
  set h := (T₂.toFun x).2.2 with hh
  have hw := juxtWidth_pos T₁ T₂
  have hw' := juxtWidth_le T₁ T₂
  have hS := straightAt_juxtWidth_right T₁ T₂
  have hI := T₂.mem_Icc x
  have hR₂ := abs_le.1 (abs_fst_le_fstBound T₂ x)
  have hR₂' := fstBound_nonneg T₂
  have hR₁' := fstBound_nonneg T₁
  have hn : (0 : ℝ) ≤ T₁.source.length := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ T₁.target.length := Nat.cast_nonneg _
  set δ := juxtWidth T₁ T₂ / 2 with hδ
  have s0 := cutoff_nonneg δ h
  have s1 := cutoff_le_one δ h
  have t0 := cutoff_nonneg δ (1 - h)
  have t1 := cutoff_le_one δ (1 - h)
  unfold juxtSep juxtShift farShift
  rcases lt_or_ge h (juxtWidth T₁ T₂) with hl | hl
  · have hb := bottom_fst_mem hS (by linarith) x hl
    rw [cutoff_of_ge (by linarith) (by linarith [hI.1] : 2 * δ ≤ 1 - h)]
    nlinarith
  rcases lt_or_ge (1 - juxtWidth T₁ T₂) h with hu | hu
  · have hb := top_fst_mem hS (by linarith) x hu
    rw [cutoff_of_ge (by linarith) (by linarith : 2 * δ ≤ h)]
    nlinarith
  · rw [cutoff_of_ge (by linarith) (by linarith : 2 * δ ≤ h),
      cutoff_of_ge (by linarith) (by linarith : 2 * δ ≤ 1 - h)]
    linarith

end TangleStacking
