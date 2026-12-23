/-
Images of tangles made of strands: the points of the image on the top and on the bottom face,
the image of vertical strands, the position of the end points, and the two strands of a twist,
which are told apart by a continuous function.
-/
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Lemmas.Tangle.ReverseArcs
import Canon.Lemmas.Tangle.MapImage

open Set

namespace TangleB

variable {n : ℕ}

/-- The image of a tangle without closed components is the union of the images of its arcs. -/
theorem carrier_eq_iUnion_arc (T : TangleB n 0) :
    T.carrier = ⋃ i, T.arc i '' Icc (0 : ℝ) 1 := by
  simp [carrier]

/-- A point of the image of a tangle without closed components at which the height is `0` or the
height of the box is an end point of an arc: the other points lie in the open box. -/
theorem exists_eq_arc_end_of_mem_carrier (T : TangleB n 0) {q : ℝ × ℝ × ℝ} (hq : q ∈ T.carrier)
    (hz : q.2.2 = 0 ∨ q.2.2 = T.height) : ∃ i, q = T.arc i 0 ∨ q = T.arc i 1 := by
  rw [carrier_eq_iUnion_arc] at hq
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
  refine ⟨i, ?_⟩
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact Or.inl (by rw [← h0])
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exact Or.inr (by rw [h1])
  have hb := T.arc_mem_openBox i t ⟨h0, h1⟩
  rcases hz with hz | hz
  · exact absurd hz hb.2.2.2.2.1.ne'
  · exact absurd hz hb.2.2.2.2.2.ne

/-- The height of an end point of an arc is `0` or the height of the box. -/
theorem arc_zero_height (T : TangleB n 0) (i : Fin n) :
    (T.arc i 0).2.2 = 0 ∨ (T.arc i 0).2.2 = T.height :=
  (T.arc_zero_mem i).2.2.2

/-- The height of an end point of an arc is `0` or the height of the box. -/
theorem arc_one_height (T : TangleB n 0) (i : Fin n) :
    (T.arc i 1).2.2 = 0 ∨ (T.arc i 1).2.2 = T.height :=
  (T.arc_one_mem i).2.2.2

/-- Every point of the image of a tangle without closed components lies in the closed box. -/
theorem mem_closedBox_of_mem_carrier (T : TangleB n 0) {q : ℝ × ℝ × ℝ} (hq : q ∈ T.carrier) :
    (0 ≤ q.1 ∧ q.1 ≤ T.width) ∧ (-1 ≤ q.2.1 ∧ q.2.1 ≤ 1) ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ T.height := by
  rw [carrier_eq_iUnion_arc] at hq
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
  have hend : ∀ p ∈ endLines T.width T.height,
      (0 ≤ p.1 ∧ p.1 ≤ T.width) ∧ (-1 ≤ p.2.1 ∧ p.2.1 ≤ 1) ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ T.height := by
    rintro p ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1.le, h2.le⟩, ⟨by rw [h3]; norm_num, by rw [h3]; norm_num⟩, ?_⟩
    rcases h4 with h4 | h4
    · rw [h4]; exact ⟨le_rfl, T.height_pos.le⟩
    · rw [h4]; exact ⟨T.height_pos.le, le_rfl⟩
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]; exact hend _ (T.arc_zero_mem i)
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [h1]; exact hend _ (T.arc_one_mem i)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := T.arc_mem_openBox i t ⟨h0, h1⟩
  exact ⟨⟨b1.le, b2.le⟩, ⟨b3.le, b4.le⟩, b5.le, b6.le⟩

/-- The image of `TangleB.verticalStrands` is the union of the vertical segments over the
points `(p i, 0)`. -/
theorem carrier_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) :
    (verticalStrands w h hw hh p hp hpw).carrier =
      {q | ∃ i, q.1 = p i ∧ q.2.1 = 0 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ h} := by
  rw [carrier_eq_iUnion_arc]
  ext q
  simp only [mem_iUnion, mem_image, mem_ofPred_eq, verticalStrands_arc]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    exact ⟨i, rfl, rfl, mul_nonneg hh.le (by linarith [ht.2]),
      by nlinarith [ht.1, ht.2]⟩
  · rintro ⟨i, h1, h2, h3, h4⟩
    refine ⟨i, 1 - q.2.2 / h, ⟨by rw [sub_nonneg, div_le_one hh]; exact h4,
      by linarith [div_nonneg h3 hh.le]⟩, ?_⟩
    ext
    · exact h1.symm
    · exact h2.symm
    · show h * (1 - (1 - q.2.2 / h)) = q.2.2
      field_simp
      ring

/-- The translation by a vector takes the union of the vertical segments over the points
`(p i, 0)` between the heights `0` and `h` to the union of the vertical segments over the
translated points between the translated heights. -/
theorem image_add_verticalSegments (w₀ h₀ h : ℝ) (p : Fin n → ℝ) :
    (fun q : ℝ × ℝ × ℝ => q + (w₀, 0, h₀)) ''
        {q | ∃ i, q.1 = p i ∧ q.2.1 = 0 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ h} =
      {q | ∃ i, q.1 = p i + w₀ ∧ q.2.1 = 0 ∧ h₀ ≤ q.2.2 ∧ q.2.2 ≤ h + h₀} := by
  ext q
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨q', ⟨i, h1, h2, h3, h4⟩, rfl⟩
    exact ⟨i, by simp [h1], by simp [h2], by simp [h3], by simpa using h4⟩
  · rintro ⟨i, h1, h2, h3, h4⟩
    refine ⟨(q.1 - w₀, q.2.1, q.2.2 - h₀), ⟨i, by simp [h1], h2, by simpa using h3,
      by simpa [sub_le_iff_le_add] using h4⟩, ?_⟩
    ext <;> simp

/-- The continuous function that tells apart the two strands of `TangleB.twoHelix`: it takes
the value `r` on the strand of signed radius `r`. -/
noncomputable def helixSide (h a : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  (q.1 - 1 / 2) * Real.cos (a * (1 - q.2.2 / h)) + q.2.1 * Real.sin (a * (1 - q.2.2 / h))

/-- `TangleB.helixSide` is continuous. -/
theorem continuous_helixSide (h a : ℝ) : Continuous (helixSide h a) := by
  unfold helixSide
  fun_prop

/-- On a strand of `TangleB.twoHelix`, the function `TangleB.helixSide` is the signed radius. -/
theorem helixSide_helixStrand {h : ℝ} (hh : h ≠ 0) (a r t : ℝ) :
    helixSide h a (helixStrand (1 / 2) r h a t) = r := by
  have ht : 1 - h * (1 - t) / h = t := by field_simp; ring
  simp only [helixSide, helixStrand, ht]
  have := Real.cos_sq_add_sin_sq (a * t)
  linear_combination r * this

/-- On the image of `TangleB.twoHelix`, the function `TangleB.helixSide` takes the values
`1/4` and `-1/4` only. -/
theorem helixSide_of_mem_carrier_twoHelix (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ (twoHelix h hh a ha).carrier) :
    helixSide h a q = -(1 / 4) ∨ helixSide h a q = 1 / 4 := by
  rw [carrier_eq_iUnion_arc] at hq
  obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hq
  have : (twoHelix h hh a ha).arc i t = helixStrand (1 / 2) (twoHelixRadius i) h a t := rfl
  rw [this, helixSide_helixStrand hh.ne']
  unfold twoHelixRadius
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A continuous path in the image of `TangleB.twoHelix` stays on one strand: the function
`TangleB.helixSide` has the same value at its two ends. -/
theorem helixSide_eq_of_continuousOn (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (twoHelix h hh a ha).carrier) :
    helixSide h a (γ 0) = helixSide h a (γ 1) := by
  have hc : ContinuousOn (fun t => helixSide h a (γ t)) (Icc (0 : ℝ) 1) :=
    (continuous_helixSide h a).comp_continuousOn hγ
  have h0 := helixSide_of_mem_carrier_twoHelix h hh a ha (hmem 0 (by simp))
  have h1 := helixSide_of_mem_carrier_twoHelix h hh a ha (hmem 1 (by simp))
  by_contra hne
  have hzero : ∃ t ∈ Icc (0 : ℝ) 1, helixSide h a (γ t) = 0 := by
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · have := intermediate_value_Icc (zero_le_one' ℝ) hc
      exact this ⟨by rw [h0]; norm_num, by rw [h1]; norm_num⟩
    · have := intermediate_value_Icc' (zero_le_one' ℝ) hc
      exact this ⟨by rw [h1]; norm_num, by rw [h0]; norm_num⟩
    · exact absurd (h0.trans h1.symm) hne
  obtain ⟨t, ht, h0'⟩ := hzero
  rcases helixSide_of_mem_carrier_twoHelix h hh a ha (hmem t ht) with h' | h' <;>
    rw [h0'] at h' <;> norm_num at h'

/-- The value of `TangleB.helixSide` at a point of the top face in the plane `y = 0`. -/
theorem helixSide_top {h : ℝ} (hh : h ≠ 0) (a x : ℝ) : helixSide h a (x, 0, h) = x - 1 / 2 := by
  simp [helixSide, hh]

/-- The value of `TangleB.helixSide` at a point of the bottom face in the plane `y = 0`. -/
theorem helixSide_bottom (h a x : ℝ) :
    helixSide h a (x, 0, 0) = (x - 1 / 2) * Real.cos a := by
  simp [helixSide]

/-- The image of `TangleB.twoHelix` is the union of its two strands. -/
theorem carrier_twoHelix (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) :
    (twoHelix h hh a ha).carrier =
      helixStrand (1 / 2) (-(1 / 4)) h a '' Icc (0 : ℝ) 1 ∪
        helixStrand (1 / 2) (1 / 4) h a '' Icc (0 : ℝ) 1 := by
  rw [carrier_eq_iUnion_arc]
  ext q
  simp only [mem_iUnion, mem_union, Fin.exists_fin_two]
  rfl

/-- No interval of a tangle with the image of the half twist `TangleB.twoHelix` of angle `π`
joins a point of the top face in the plane `y = 0` with the point vertically below it on the
bottom face: the strands of the half twist exchange the two positions. -/
theorem not_vertical_ends_of_carrier_eq_halfTwist (h : ℝ) (hh : 0 < h) (T : TangleB n 0)
    (hc : T.carrier = (twoHelix h hh Real.pi Real.sin_pi).carrier) (i : Fin n) (x : ℝ)
    (he : ({T.arc i 0, T.arc i 1} : Set (ℝ × ℝ × ℝ)) = {(x, 0, h), (x, 0, 0)}) : False := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ (twoHelix h hh Real.pi Real.sin_pi).carrier :=
    fun t ht => hc ▸ T.arc_mem_carrier i ht
  have hside := helixSide_eq_of_continuousOn h hh Real.pi Real.sin_pi
    (T.arc_contDiff i).continuous.continuousOn hmem
  have htop : ((x, 0, h) : ℝ × ℝ × ℝ) ∈ ({T.arc i 0, T.arc i 1} : Set (ℝ × ℝ × ℝ)) := by
    rw [he]; exact mem_insert _ _
  have hbot : ((x, 0, 0) : ℝ × ℝ × ℝ) ∈ ({T.arc i 0, T.arc i 1} : Set (ℝ × ℝ × ℝ)) := by
    rw [he]; exact mem_insert_of_mem _ rfl
  have hne : ((x, 0, h) : ℝ × ℝ × ℝ) ≠ (x, 0, 0) := fun e =>
    hh.ne' (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e)
  have hval : helixSide h Real.pi (x, 0, h) = helixSide h Real.pi (x, 0, 0) := by
    rcases htop with h1 | h1 <;> rcases hbot with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]; exact hside
    · rw [h1, h2]; exact hside.symm
    · exact absurd (h1.trans h2.symm) hne
  rw [helixSide_top hh.ne', helixSide_bottom, Real.cos_pi] at hval
  have hx : x - 1 / 2 = 0 := by linarith
  have hin : ((x, 0, h) : ℝ × ℝ × ℝ) ∈ (twoHelix h hh Real.pi Real.sin_pi).carrier := by
    rcases htop with h1 | h1
    · rw [h1]; exact hmem 0 (by simp)
    · rw [h1]; exact hmem 1 (by simp)
  rcases helixSide_of_mem_carrier_twoHelix h hh Real.pi Real.sin_pi hin with h' | h' <;>
    rw [helixSide_top hh.ne', hx] at h' <;> norm_num at h'

/-- A tangle without closed components each of whose intervals joins a point of the top face
with the point vertically below it on the bottom face, in either direction, has the same image
as a tangle in the same box all of whose intervals run downwards. -/
theorem exists_descending_carrier_eq (T : TangleB n 0) (p : Fin n → ℝ)
    (hT : ∀ i, ({T.arc i 0, T.arc i 1} : Set (ℝ × ℝ × ℝ)) = {(p i, 0, T.height), (p i, 0, 0)}) :
    ∃ T' : TangleB n 0, T'.width = T.width ∧ T'.height = T.height ∧ T'.carrier = T.carrier ∧
      ∀ i, T'.arc i 0 = (p i, 0, T.height) ∧ T'.arc i 1 = (p i, 0, 0) := by
  classical
  refine ⟨T.reverseArcs fun i => decide (T.arc i 0 = (p i, 0, 0)), rfl, rfl,
    carrier_reverseArcs T _, fun i => ?_⟩
  have hne : ((p i, 0, T.height) : ℝ × ℝ × ℝ) ≠ (p i, 0, 0) := fun e =>
    T.height_pos.ne' (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e)
  have h0 : T.arc i 0 ∈ ({(p i, 0, T.height), (p i, 0, 0)} : Set (ℝ × ℝ × ℝ)) := by
    rw [← hT i]; exact mem_insert _ _
  have h1 : T.arc i 1 ∈ ({(p i, 0, T.height), (p i, 0, 0)} : Set (ℝ × ℝ × ℝ)) := by
    rw [← hT i]; exact mem_insert_of_mem _ rfl
  have hd : T.arc i 0 ≠ T.arc i 1 := fun e => by
    have := (T.arc_injective i i 0 (by simp) 1 (by simp) e).2
    norm_num at this
  simp only [reverseArcs_arc, decide_eq_true_eq]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hd
  · have h1' : T.arc i 1 = (p i, 0, 0) := h1
    have hd' : ¬ T.arc i 0 = (p i, 0, 0) := by rw [h0]; exact hne
    simp only [if_neg hd']
    exact ⟨h0, h1'⟩
  · have h0' : T.arc i 0 = (p i, 0, 0) := h0
    simp only [if_pos h0', sub_zero, sub_self]
    exact ⟨h1, h0'⟩
  · exact absurd (h0.trans h1.symm) hd

end TangleB
