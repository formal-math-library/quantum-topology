/-
Closed sets of the disc bounded by disjoint chords.
-/
import Canon.Lemmas.SkeinStructure.Guts.ChordCells

/-!
# Sections bounded by chords

A closed set of the disc that is the closure of its interior and has disjoint chords as its
frontier consists of finitely many disjoint cells, as a chord has the set on one side only.  So
its components are convex.

## Main results

* `SkeinStructure.Guts.segment_subset_of_mem_component`: the segment between two points of a
  component stays in it, and inside it when both points are inside.
* `SkeinStructure.Guts.segment_inter_nonempty`: chords with alternating ends meet.
-/

open Set Metric Topology

noncomputable section

namespace SkeinStructure.Guts

variable {ι : Type*} {p q : ι → ℂ} {T : Set (closedBall (0 : ℂ) 1)}

/-- The cells of points on the same sides of all chords are equal. -/
theorem chordCell_congr_point {x x' : ℂ}
    (h : ∀ j, 0 < chordMap (p j) (q j) x * chordMap (p j) (q j) x') :
    chordCell p q x = chordCell p q x' := by
  refine congrArg (closedBall 0 1 ∩ ·) (Set.ext fun z => forall_congr' fun j => ?_)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos (h j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [mul_nonneg_iff_of_pos_left h1, mul_nonneg_iff_of_pos_left h2]
  · exact ⟨fun hz => mul_nonneg_of_nonpos_of_nonpos h2.le (nonpos_of_mul_nonneg_right hz h1),
      fun hz => mul_nonneg_of_nonpos_of_nonpos h1.le (nonpos_of_mul_nonneg_right hz h2)⟩

/-- An inner point of the section is on no chord of the frontier. -/
theorem chordMap_ne_zero_of_mem_interior
    (hfr : frontier T = {z : closedBall (0 : ℂ) 1 | ∃ j, chordMap (p j) (q j) (z : ℂ) = 0})
    {a : closedBall (0 : ℂ) 1}
    (ha : a ∈ interior T) (j : ι) : chordMap (p j) (q j) a ≠ 0 := fun h0 =>
  (hfr.symm.subset ⟨j, h0⟩ : a ∈ frontier T).2 ha

/-- The open cell of an inner point of the section is inside it. -/
theorem mem_interior_of_sameSide (hT : IsClosed T)
    (hfr : frontier T = {z : closedBall (0 : ℂ) 1 | ∃ j, chordMap (p j) (q j) (z : ℂ) = 0})
    {a z : closedBall (0 : ℂ) 1}
    (ha : a ∈ interior T)
    (hz : ∀ j, 0 < chordMap (p j) (q j) a * chordMap (p j) (q j) z) : z ∈ interior T := by
  set O := closedBall (0 : ℂ) 1 ∩
    {w | ∀ j, 0 < chordMap (p j) (q j) a * chordMap (p j) (q j) w}
  have ha0 := chordMap_ne_zero_of_mem_interior hfr ha
  have hOc : IsPreconnected (Subtype.val ⁻¹' O : Set (closedBall (0 : ℂ) 1)) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 inter_subset_left,
      ← connectedComponentIn_chords (mem_closedBall_zero_iff.1 a.2) ha0]
    exact isPreconnected_connectedComponentIn
  have hsub : (Subtype.val ⁻¹' O : Set (closedBall (0 : ℂ) 1)) ⊆ interior T ∪ Tᶜ := by
    intro w hw
    by_contra hn
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
    obtain ⟨j, hj⟩ := hfr.subset (show w ∈ frontier T from ⟨subset_closure hn.2, hn.1⟩)
    exact absurd (hw.2 j) (by rw [hj, mul_zero]; exact lt_irrefl 0)
  exact (isPreconnected_iff_subset_of_disjoint.1 hOc _ _ isOpen_interior hT.isOpen_compl hsub
    (by rw [(disjoint_compl_right.mono_left interior_subset).inter_eq,
      inter_empty])).resolve_right (fun h => h (show a ∈ Subtype.val ⁻¹' O from ⟨a.2, fun j => mul_self_pos.2 (ha0 j)⟩)
        (interior_subset ha)) ⟨z.2, hz⟩

/-- The cell of an inner point of the section lies in it. -/
theorem mem_of_mem_chordCell (hT : IsClosed T)
    (hfr : frontier T = {z : closedBall (0 : ℂ) 1 | ∃ j, chordMap (p j) (q j) (z : ℂ) = 0})
    {a z : closedBall (0 : ℂ) 1}
    (ha : a ∈ interior T) (hz : (z : ℂ) ∈ chordCell p q a) : z ∈ T := by
  rw [← closure_chords (mem_closedBall_zero_iff.1 a.2) (chordMap_ne_zero_of_mem_interior hfr ha)]
    at hz
  refine hT.closure_subset (closure_subtype.2 (closure_mono ?_ hz))
  intro w hw
  exact ⟨⟨w, hw.1⟩, interior_subset (mem_interior_of_sameSide hT hfr ha (z := ⟨w, hw.1⟩) hw.2),
    rfl⟩

variable [Finite ι]
  (hp : ∀ j, ‖p j‖ = 1 ∧ ‖q j‖ = 1 ∧ p j ≠ q j)
  (hd : Pairwise fun i j => Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j)))

include hp hd in
/-- Cells of the section that meet are equal: a chord has the section on one side only. -/
theorem chordCell_eq_of_mem_of_mem (hT : IsClosed T)
    (hfr : frontier T = {z : closedBall (0 : ℂ) 1 | ∃ j, chordMap (p j) (q j) (z : ℂ) = 0})
    {a b w : closedBall (0 : ℂ) 1}
    (ha : a ∈ interior T) (hb : b ∈ interior T) (hwa : (w : ℂ) ∈ chordCell p q a)
    (hwb : (w : ℂ) ∈ chordCell p q b) : chordCell p q a = chordCell p q b := by
  refine chordCell_congr_point fun j => ?_
  have ha0 := chordMap_ne_zero_of_mem_interior hfr ha
  have hb0 := chordMap_ne_zero_of_mem_interior hfr hb
  by_contra! hj
  have hab : chordMap (p j) (q j) a * chordMap (p j) (q j) b < 0 :=
    hj.lt_of_ne (mul_ne_zero (ha0 j) (hb0 j))
  have hwj : chordMap (p j) (q j) w = 0 := by
    by_contra h0
    have h1 : 0 < chordMap (p j) (q j) a * chordMap (p j) (q j) w :=
      (hwa.2 j).lt_of_ne (mul_ne_zero (ha0 j) h0).symm
    have h2 : 0 < chordMap (p j) (q j) b * chordMap (p j) (q j) w :=
      (hwb.2 j).lt_of_ne (mul_ne_zero (hb0 j) h0).symm
    nlinarith [mul_pos h1 h2, mul_self_pos.2 h0]
  have hseg : ∀ l, chordMap (p l) (q l) w = 0 → (w : ℂ) ∈ segment ℝ (p l) (q l) :=
    fun l hl =>
    (setOf_chordMap_eq_zero (hp l).1 (hp l).2.1 (hp l).2.2).subset ⟨w.2, hl⟩
  have hwl : ∀ l, l ≠ j → chordMap (p l) (q l) w ≠ 0 := fun l hl h0 =>
    disjoint_left.1 (hd hl) (hseg l h0) (hseg j hwj)
  refine (hfr.symm.subset ⟨j, hwj⟩ : w ∈ frontier T).2 (interior_maximal
    (t := ⋂ l : {l // l ≠ j}, {u : closedBall (0 : ℂ) 1 |
      0 < chordMap (p l) (q l) w * chordMap (p l) (q l) u}) (fun u hu => ?_)
    (isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_const.mul
      ((continuous_chordMap _ _).comp continuous_subtype_val)))
    (mem_iInter.2 fun l => mul_self_pos.2 (hwl l.1 l.2)))
  have hrest : ∀ l, l ≠ j →
      0 ≤ chordMap (p l) (q l) a * chordMap (p l) (q l) u ∧
        0 ≤ chordMap (p l) (q l) b * chordMap (p l) (q l) u := fun l hl => by
    have hu' : 0 < chordMap (p l) (q l) w * chordMap (p l) (q l) u := mem_iInter.1 hu ⟨l, hl⟩
    have hw' := mul_self_pos.2 (hwl l hl)
    constructor
    · nlinarith [mul_nonneg (hwa.2 l) hu'.le]
    · nlinarith [mul_nonneg (hwb.2 l) hu'.le]
  rcases le_or_gt 0 (chordMap (p j) (q j) a * chordMap (p j) (q j) u) with h | h
  · exact mem_of_mem_chordCell hT hfr ha
      ⟨u.2, fun l => (eq_or_ne l j).elim (fun e => e.symm ▸ h) fun e => (hrest l e).1⟩
  · refine mem_of_mem_chordCell hT hfr hb ⟨u.2, fun l => ?_⟩
    rcases eq_or_ne l j with rfl | hl
    · nlinarith [mul_pos_of_neg_of_neg hab h, mul_self_pos.2 (ha0 l)]
    · exact (hrest l hl).2

/-- There are finitely many cells. -/
theorem finite_range_chordCell
    (hfr : frontier T = {z : closedBall (0 : ℂ) 1 | ∃ j, chordMap (p j) (q j) (z : ℂ) = 0}) :
    Finite (range fun a : interior T => chordCell p q (a.1 : ℂ)) := by
  classical
  refine Finite.of_injective
    (fun c (j : ι) => decide (0 < chordMap (p j) (q j) (c.2.choose.1 : ℂ))) fun c c' h => ?_
  refine Subtype.ext (c.2.choose_spec.symm.trans ((chordCell_congr_point fun j => ?_).trans
    c'.2.choose_spec))
  have h1 := congrFun h j
  simp only [decide_eq_decide] at h1
  have n1 := chordMap_ne_zero_of_mem_interior hfr c.2.choose.2 j
  have n2 := chordMap_ne_zero_of_mem_interior hfr c'.2.choose.2 j
  rcases n1.lt_or_gt with hl | hl
  · exact mul_pos_of_neg_of_neg hl (n2.lt_or_gt.resolve_right fun h2 => hl.not_gt (h1.2 h2))
  · exact mul_pos hl (h1.1 hl)

/-- A point of the section lies in a cell of one of its inner points. -/
theorem exists_mem_chordCell (hcl : T ⊆ closure (interior T))
    (hfr : frontier T = {z : closedBall (0 : ℂ) 1 | ∃ j, chordMap (p j) (q j) (z : ℂ) = 0})
    {w : closedBall (0 : ℂ) 1}
    (hw : w ∈ T) : ∃ a ∈ interior T, (w : ℂ) ∈ chordCell p q a := by
  have := finite_range_chordCell (ι := ι) hfr
  have hsub : interior T ⊆
      ⋃ c : range fun a : interior T => chordCell p q (a.1 : ℂ), Subtype.val ⁻¹' c.1 :=
    fun a ha =>
    mem_iUnion.2 ⟨⟨_, ⟨a, ha⟩, rfl⟩, mem_chordCell_self (mem_closedBall_zero_iff.1 a.2)⟩
  obtain ⟨⟨_, a, rfl⟩, h⟩ := mem_iUnion.1 (closure_minimal hsub (isClosed_iUnion_of_finite
    fun c => c.2.choose_spec ▸
      (isCompact_chordCell p q _).isClosed.preimage continuous_subtype_val)
      (hcl hw))
  exact ⟨a.1, a.2, h⟩

include hp hd in
/-- A component of the section lies in one cell. -/
theorem connectedComponentIn_subset_chordCell (hT : IsClosed T) (hcl : T ⊆ closure (interior T))
    (hfr : frontier T = {z : closedBall (0 : ℂ) 1 | ∃ j, chordMap (p j) (q j) (z : ℂ) = 0})
    {x a : closedBall (0 : ℂ) 1}
    (hx : x ∈ T) (ha : a ∈ interior T) (hxa : (x : ℂ) ∈ chordCell p q a) :
    connectedComponentIn T x ⊆ Subtype.val ⁻¹' chordCell p q a := by
  have := finite_range_chordCell (ι := ι) hfr
  set R : Set (closedBall (0 : ℂ) 1) := ⋃ c : {c : range fun b : interior T =>
    chordCell p q (b.1 : ℂ) // c.1 ≠ chordCell p q a}, Subtype.val ⁻¹' c.1.1 with hR
  have hRc : IsClosed R := isClosed_iUnion_of_finite fun c => by
    obtain ⟨b, hb⟩ := c.1.2
    exact hb ▸ (isCompact_chordCell p q _).isClosed.preimage continuous_subtype_val
  have hcover : connectedComponentIn T x ⊆ Subtype.val ⁻¹' chordCell p q a ∪ R :=
    fun w hw => by
    obtain ⟨b, hb, hwb⟩ := exists_mem_chordCell hcl hfr (connectedComponentIn_subset _ _ hw)
    rcases eq_or_ne (chordCell p q b) (chordCell p q a) with e | e
    · exact Or.inl (show (w : ℂ) ∈ chordCell p q a from e ▸ hwb)
    · exact Or.inr (mem_iUnion.2 ⟨⟨⟨_, ⟨b, hb⟩, rfl⟩, e⟩, hwb⟩)
  have hdis : ∀ w, w ∈ (Subtype.val ⁻¹' chordCell p q a : Set (closedBall (0 : ℂ) 1)) →
      w ∉ R := by
    intro w hwa hwR
    obtain ⟨⟨⟨_, b, rfl⟩, hne⟩, hwb⟩ := mem_iUnion.1 hwR
    exact hne (chordCell_eq_of_mem_of_mem hp hd hT hfr b.2 ha hwb hwa)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    ((isCompact_chordCell p q _).isClosed.preimage continuous_subtype_val) hRc hcover
    (eq_empty_of_forall_notMem fun w hw => hdis w hw.2.1 hw.2.2)).resolve_right fun h =>
      hdis x hxa (h (mem_connectedComponentIn hx))

include hp hd in
/-- **The components of a section bounded by chords are convex.**  The segment between two
points of one component stays in it, and inside the section when both points are inside. -/
theorem segment_subset_of_mem_component (hT : IsClosed T) (hcl : T ⊆ closure (interior T))
    (hfr : frontier T = {z : closedBall (0 : ℂ) 1 | ∃ j, chordMap (p j) (q j) (z : ℂ) = 0})
    {x y : closedBall (0 : ℂ) 1}
    (hx : x ∈ T) (hy : y ∈ connectedComponentIn T x) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) ∈ segment ℝ (x : ℂ) y) :
    z ∈ connectedComponentIn T x ∧ (x ∉ frontier T → y ∉ frontier T → z ∈ interior T) := by
  obtain ⟨a, ha, hxa⟩ := exists_mem_chordCell hcl hfr hx
  have hya : (y : ℂ) ∈ chordCell p q a :=
    connectedComponentIn_subset_chordCell hp hd hT hcl hfr hx ha hxa hy
  refine ⟨IsPreconnected.subset_connectedComponentIn
    (s := Subtype.val ⁻¹' chordCell p q a) ?_ hxa
    (fun w hw => mem_of_mem_chordCell hT hfr ha hw)
    (show z ∈ Subtype.val ⁻¹' chordCell p q a from
      (convex_chordCell p q a).segment_subset hxa hya hz), fun hxf hyf => ?_⟩
  · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe]
    exact ((convex_closedBall 0 1).inter (convex_chordCell p q a)).isPreconnected
  · have hne : ∀ v : closedBall (0 : ℂ) 1, v ∉ frontier T →
        ∀ j, chordMap (p j) (q j) v ≠ 0 :=
      fun v hv j h0 => hv (hfr.symm.subset ⟨j, h0⟩)
    refine mem_interior_of_sameSide hT hfr ha fun j => ?_
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := hz
    have ha0 := chordMap_ne_zero_of_mem_interior hfr ha j
    have h1 := (hxa.2 j).lt_of_ne (mul_ne_zero ha0 (hne x hxf j)).symm
    have h2 := (hya.2 j).lt_of_ne (mul_ne_zero ha0 (hne y hyf j)).symm
    rw [← ht, chordMap_lineMap]
    rcases ht0.eq_or_lt with rfl | ht0
    · simpa using h1
    · nlinarith [mul_pos ht0 h2, mul_nonneg (sub_nonneg.2 ht1) h1.le]

/-- **Chords with alternating ends meet.** -/
theorem segment_inter_nonempty {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < a + 2 * Real.pi) :
    (segment ℝ (Circle.exp a : ℂ) (Circle.exp c) ∩
      segment ℝ (Circle.exp b : ℂ) (Circle.exp d)).Nonempty := by
  have hc : c < a + 2 * Real.pi := hcd.trans hd
  have h1 : chordMap (Circle.exp a) (Circle.exp c) (Circle.exp b) < 0 :=
    (chordMap_exp_neg_iff (hab.trans hbc) hc hab.le (hbc.trans hc)).2 ⟨hab, hbc⟩
  have h2 : 0 ≤ chordMap (Circle.exp a) (Circle.exp c) (Circle.exp d) := not_lt.1 fun h =>
    ((chordMap_exp_neg_iff (hab.trans hbc) hc ((hab.trans hbc).trans hcd).le hd).1 h).2.not_gt hcd
  have hne : (Circle.exp a : ℂ) ≠ Circle.exp c := fun e => by
    have : chordMap (Circle.exp a) (Circle.exp c) (Circle.exp b) = 0 := by
      simp [chordMap_apply, e]
    linarith
  obtain ⟨z, hz, hz0⟩ := (convex_segment (Circle.exp b : ℂ) (Circle.exp d)).isPreconnected
    |>.intermediate_value₂ (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (continuous_chordMap _ _).continuousOn continuousOn_const h1.le h2
  refine ⟨z,
    (setOf_chordMap_eq_zero (Circle.norm_coe _) (Circle.norm_coe _) hne).subset ⟨?_, hz0⟩, hz⟩
  exact (convex_closedBall 0 1).segment_subset (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)
    (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le) hz

end SkeinStructure.Guts

end
