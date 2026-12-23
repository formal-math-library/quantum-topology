/-
The curves that bound a cell of the complex cut along a normal pattern.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutSides
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Census

/-!
# The far sides of the bounding curves of a cut cell

A cell of the complex cut along a normal pattern lies on one side of every curve.  Beyond each of
its bounding curves lies a far side; these far sides are disjoint, and the rest of the old cell
consists of the darts whose tails are in the cut cell.

## Main results

* `PatternedComplex.Pattern.IsNormal.label_eq_of_sameCutCell`: a cell is on one side of a curve.
* `PatternedComplex.Pattern.IsNormal.disjoint_farSide`: far sides are disjoint.
* `PatternedComplex.Pattern.IsNormal.exists_seg_iff`: the edges that enter a cut cell.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern}

/-- A dart is in its own cell. -/
theorem SameCutCell.refl (u : P.CutDart) : P.SameCutCell u u :=
  Setoid.refl' _ _

/-- Being of one cell is symmetric. -/
theorem SameCutCell.symm {u v : P.CutDart} (h : P.SameCutCell u v) : P.SameCutCell v u :=
  Setoid.symm' _ h

/-- Being of one cell is transitive. -/
theorem SameCutCell.trans {u v w : P.CutDart} (h : P.SameCutCell u v) (h' : P.SameCutCell v w) :
    P.SameCutCell u w :=
  Setoid.trans' _ h h'

/-- The other end of an edge is in the same cell. -/
theorem sameCutCell_cutFlip (u : P.CutDart) : P.SameCutCell u (P.cutFlip u) := by
  have := circleSetoid_right (C.cut P).rot (C.cut P).flip (cutEquiv P u)
  rwa [cut_flip] at this

/-- The next dart along a rim is in the same cell. -/
theorem sameCutCell_cutNext (u : P.CutDart) : P.SameCutCell u (P.cutNext u) := by
  have := circleSetoid_left (C.cut P).rot (C.cut P).flip (cutEquiv P (P.cutFlip u))
  rw [cut_rot, P.cutFlip_cutFlip] at this
  exact (sameCutCell_cutFlip u).trans this

/-- The two sides of an arc are in one cell. -/
theorem sameCutCell_along_beside (q : Point P.count) :
    P.SameCutCell (.along q) (.beside q) :=
  sameCutCell_cutFlip (CutDart.along q)

/-- The segment ending at a point is in the cell of the lake beside it. -/
theorem sameCutCell_seg_beforePlace (q : Point P.count) :
    P.SameCutCell (.seg (P.gapBefore q)) (.beside q) := by
  have := sameCutCell_cutNext (CutDart.seg (P.gapBefore q))
  rw [cutNext_seg_beforePlace] at this
  exact this.trans (sameCutCell_along_beside q)

/-- The segment after a point is in the cell of the lake beside its other side. -/
theorem sameCutCell_seg_place (q : Point P.count) :
    P.SameCutCell (.seg q.place) (.beside (P.flipPoint q)) := by
  have := sameCutCell_cutFlip (CutDart.seg q.place)
  rw [cutFlip_seg_place] at this
  exact this.trans (sameCutCell_seg_beforePlace _)

/-- A value kept along rims and edges is one on every cell. -/
theorem SameCutCell.apply_eq {α : Type*} {f : P.CutDart → α} (hn : ∀ u, f (P.cutNext u) = f u)
    (hf : ∀ u, f (P.cutFlip u) = f u) {u v : P.CutDart} (h : P.SameCutCell u v) : f u = f v := by
  have hle : (C.cut P).cellSetoid ≤ Setoid.ker fun e => f ((cutEquiv P).symm e) := by
    refine circleSetoid_le (fun e => ?_) fun e => ?_ <;>
      obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e <;> rw [Setoid.ker_def]
    · rw [cut_rot, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hn, hf]
    · rw [cut_flip, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hf]
  simpa [Setoid.ker_def] using hle h

/-- A cell of the cut complex comes from one old cell. -/
theorem SameCutCell.cellSetoid_origin {u v : P.CutDart} (h : P.SameCutCell u v) :
    C.cellSetoid (P.origin u) (P.origin v) := by
  refine Quotient.exact (h.apply_eq (f := fun w => Quotient.mk C.cellSetoid (P.origin w))
    (fun w => Quotient.sound (Setoid.symm' _ ?_)) fun w => Quotient.sound (Setoid.symm' _ ?_))
  · rcases w with x | q | q
    · simp only [cutNext]
      split_ifs
      · exact Setoid.refl' _ _
      · exact cellSetoid_of_sameRegion (sameRegion_iterate_next 1 x.1)
    · exact cellSetoid_of_sameRegion (P.sameRegion_arc q)
    · exact Setoid.trans' _ (circleSetoid_right C.rot C.flip q.1)
        (P.fst_flipPoint q ▸ cellSetoid_of_sameRegion (P.sameRegion_arc (P.flipPoint q)))
  · rcases w with x | q | q
    · exact circleSetoid_right C.rot C.flip x.1
    · exact Setoid.refl' _ _
    · exact Setoid.refl' _ _

/-- A dart of the cut cell starts in the old cell. -/
theorem SameCutCell.mem_cellDarts {u v : P.CutDart} (h : P.SameCutCell u v) :
    P.origin v ∈ cellDarts (P.origin u) :=
  PatternedComplex.mem_cellDarts.2 h.cellSetoid_origin

/-- The new lake bounding a cell goes on. -/
theorem Bounds.arc_flipPoint {u : P.CutDart} {q : Point P.count} (h : P.Bounds u q) :
    P.Bounds u (P.arc (P.flipPoint q)) :=
  SameCutCell.trans h (sameCutCell_cutNext (CutDart.beside q))

/-- The new lake bounding a cell comes from behind. -/
theorem Bounds.flipPoint_arc {u : P.CutDart} {q : Point P.count} (h : P.Bounds u q) :
    P.Bounds u (P.flipPoint (P.arc q)) := by
  have hn := sameCutCell_cutNext (CutDart.beside (P.flipPoint (P.arc q)))
  simp only [cutNext, flipPoint_flipPoint, P.arc_arc] at hn
  exact SameCutCell.trans h hn.symm

/-- A bounding curve has at each of its points a side that bounds. -/
theorem Bounds.or_flipPoint {u : P.CutDart} {q r : Point P.count} (h : P.Bounds u q)
    (hr : P.SameCurve q r) : P.Bounds u r ∨ P.Bounds u (P.flipPoint r) := by
  have hle : circleSetoid P.arc P.flipPoint ≤
      Setoid.ker fun r => P.Bounds u r ∨ P.Bounds u (P.flipPoint r) := by
    refine circleSetoid_le (fun r => propext ?_) fun r => propext ?_
    · constructor
      · rintro (hb | hb)
        · exact Or.inr hb.flipPoint_arc
        · exact Or.inl (by simpa using hb.arc_flipPoint)
      · rintro (hb | hb)
        · exact Or.inr (by simpa [P.arc_arc] using hb.flipPoint_arc)
        · exact Or.inl (by simpa [P.arc_arc] using hb.arc_flipPoint)
    · dsimp only
      rw [flipPoint_flipPoint]
      exact or_comm
  exact (iff_of_eq (hle hr)).1 (Or.inl h)

/-- The side of the lake beside a point on the curve through it. -/
theorem IsNormal.label_beside_self (hP : P.IsNormal) (q : Point P.count) :
    P.label q (.beside q) = crossingPotential (P.curveDarts q) q.1 := by
  have h : ∀ i ∈ ({i | i.1 < q.2.1} : Finset (Fin (P.count q.1))), P.onCurve q ⟨q.1, i⟩ = 0 :=
    fun i hi => onCurve_eq_zero fun h => by
      have := congrArg (fun r : Point P.count => r.2.1) (hP.eq_of_sameCurve h rfl)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only at this
      omega
  exact (congrArg (crossingPotential (P.curveDarts q) q.1 + ·)
    (Finset.sum_eq_zero h)).trans (add_zero _)

/-- Every cut cell has a bounding lake or is a whole cell with uncrossed edges. -/
theorem exists_seg_zero_of_forall_not_bounds {u : P.CutDart} (h : ∀ q, ¬ P.Bounds u q) :
    ∃ d, P.SameCutCell u (.seg ⟨d, 0⟩) := by
  rcases u with x | q | q
  · by_cases hx : x.2.1 = 0
    · exact ⟨x.1, by rw [show (⟨x.1, 0⟩ : Place P.count) = x from Place.ext_val rfl hx.symm]
                     exact SameCutCell.refl _⟩
    · exfalso
      obtain ⟨q, rfl⟩ : ∃ q : Point P.count, q.place = x := by
        refine ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl ?_⟩
        simp only [Point.place, Fin.val_succ]
        omega
      exact h _ (sameCutCell_seg_place q)
  · exact absurd (sameCutCell_along_beside q) (h q)
  · exact absurd (SameCutCell.refl (CutDart.beside q)) (h q)

namespace IsNormal

variable (hP : P.IsNormal) (hC : C.IsSpherical)
include hP hC

/-- A cell of the cut complex is on one side of every curve. -/
theorem label_eq_of_sameCutCell (p : Point P.count) {u v : P.CutDart} (h : P.SameCutCell u v) :
    P.label p u = P.label p v := by
  refine h.apply_eq (f := P.label p) (fun w => ?_) fun w => ?_
  · rcases w with x | q | q
    · by_cases hi : x.2.1 < P.count x.1
      · rw [P.cutNext_seg_eq_along (q := ⟨x.1, ⟨x.2.1, hi⟩⟩) rfl rfl]
        exact congrArg (P.placeLabel p) (Place.ext_val rfl rfl)
      · have := x.2.2
        rw [P.cutNext_seg_eq_seg (y := ⟨C.next x.1, 0⟩) (by omega) rfl rfl]
        exact hP.placeLabel_corner hC p (by omega) rfl rfl
    · exact hP.placeLabel_arc hC p q
    · show P.placeLabel p (P.gapBefore (P.arc (P.flipPoint q))) =
        P.placeLabel p (P.gapBefore q)
      rw [← hP.placeLabel_arc hC p (P.arc (P.flipPoint q)), P.arc_arc,
        ← hP.placeLabel_beforePlace_flipPoint hC p (P.flipPoint q), flipPoint_flipPoint]
  · rcases w with x | q | q
    · exact hP.label_cutFlip_seg hC p x
    · rfl
    · rfl

/-- A bounding point is on the near side of its curve and its edge leads to the far side. -/
theorem farSide_at_point {u : P.CutDart} {q : Point P.count} (h : P.Bounds u q) :
    q.1 ∈ cellDarts (P.origin u) ∧ q.1 ∉ P.farSide u q ∧ C.flip q.1 ∈ P.farSide u q := by
  have hmem : q.1 ∈ cellDarts (P.origin u) := SameCutCell.mem_cellDarts h
  have hl : P.label q u = crossingPotential (P.curveDarts q) q.1 :=
    (hP.label_eq_of_sameCutCell hC q h).trans (hP.label_beside_self q)
  refine ⟨hmem, fun hf => (Finset.mem_filter.1 hf).2 hl.symm, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
  · exact PatternedComplex.mem_cellDarts.2 (Setoid.trans' _
      (PatternedComplex.mem_cellDarts.1 hmem) (circleSetoid_right C.rot C.flip q.1))
  · rw [hl, (hP.isCrossingPotential hC q).2, if_pos (fst_mem_curveDarts (SameCurve.refl q))]
    exact fun e => one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))

/-- A point of a bounding curve bounds exactly if it is on the near side. -/
theorem bounds_iff {u : P.CutDart} {q r : Point P.count} (h : P.Bounds u q)
    (hr : P.SameCurve q r) : P.Bounds u r ↔ r.1 ∉ P.farSide u q := by
  refine ⟨fun hb => hr.farSide_eq u ▸ (hP.farSide_at_point hC hb).2.1, fun hn => ?_⟩
  refine (h.or_flipPoint hr).resolve_right fun hb => hn ?_
  have := (hP.farSide_at_point hC hb).2.2
  rw [fst_flipPoint, C.flip_flip, ← (hr.trans (P.sameCurve_flipPoint r)).farSide_eq] at this
  exact this

/-- The other side of a point bounds exactly if it is on the far side. -/
theorem bounds_flipPoint_iff {u : P.CutDart} {q r : Point P.count} (h : P.Bounds u q)
    (hr : P.SameCurve q r) : P.Bounds u (P.flipPoint r) ↔ r.1 ∈ P.farSide u q := by
  refine ⟨fun hb => ?_, fun hf => (h.or_flipPoint hr).resolve_left fun hb =>
    (hP.bounds_iff hC h hr).1 hb hf⟩
  have := (hP.farSide_at_point hC hb).2.2
  rwa [fst_flipPoint, C.flip_flip, ← (hr.trans (P.sameCurve_flipPoint r)).farSide_eq] at this

/-- Two segments of one edge are not in one cell. -/
theorem eq_of_sameCutCell_seg {x y : Place P.count} (h : P.SameCutCell (.seg x) (.seg y))
    (hd : x.1 = y.1) : x = y := by
  have key : ∀ x y : Place P.count, P.SameCutCell (.seg x) (.seg y) → x.1 = y.1 →
      ¬ x.2.1 < y.2.1 := by
    intro x y h hd hlt
    obtain ⟨d, a⟩ := x
    obtain ⟨e, b⟩ := y
    obtain rfl : d = e := hd
    have hy := b.2
    let q : Point P.count := ⟨d, ⟨a.1, by simp only at hlt; omega⟩⟩
    have hq : P.SameCutCell (.seg ⟨d, a⟩) (.beside q) := sameCutCell_seg_beforePlace q
    have h₁ := hP.label_eq_of_sameCutCell hC q h
    have h₂ := hP.label_eq_of_sameCutCell hC q hq
    rw [hP.label_beside_self] at h₂
    have hs : P.label q (.seg ⟨d, b⟩) = crossingPotential (P.curveDarts q) d + 1 := by
      refine congrArg (crossingPotential (P.curveDarts q) d + ·) ?_
      have h0 : ∀ i ∈ ({i | i.1 < b.1} : Finset (Fin (P.count d))), i ≠ q.2 →
          P.onCurve q ⟨d, i⟩ = 0 := fun i _ hi =>
        onCurve_eq_zero fun h' => hi (hP.edge_once d q.2 i h').symm
      have hq2 : q.2 ∈ ({i | i.1 < b.1} : Finset (Fin (P.count d))) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ q.2, hlt⟩
      exact (Finset.sum_eq_single q.2 h0 fun hn => absurd hq2 hn).trans
        (if_pos (SameCurve.refl q))
    rw [h₂, hs] at h₁
    exact one_ne_zero (add_left_cancel (h₁.symm.trans (add_zero _).symm))
  rcases lt_trichotomy x.2.1 y.2.1 with hlt | heq | hlt
  · exact absurd hlt (key x y h hd)
  · exact Place.ext_val hd heq
  · exact absurd hlt (key y x h.symm hd.symm)

/-- On one edge at most one point has a bounding lake. -/
theorem eq_of_bounds {u : P.CutDart} {q r : Point P.count} (hq : P.Bounds u q)
    (hr : P.Bounds u r) (hd : q.1 = r.1) : q = r := by
  have := hP.eq_of_sameCutCell_seg hC ((sameCutCell_seg_beforePlace q).trans
    ((SameCutCell.symm hq).trans (SameCutCell.trans hr (sameCutCell_seg_beforePlace r).symm))) hd
  exact Point.ext_val hd
    (by simpa [gapBefore] using congrArg (fun z : Place P.count => z.2.1) this)

/-- A far side is a side of its curve. -/
theorem isCurveSide_farSide (u : P.CutDart) (q : Point P.count) :
    C.IsCurveSide (P.curveDarts q) (P.farSide u q) := by
  have hs := hP.isCrossingPotential hC q
  constructor
  · intro d hd
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_filter.1 hd
    refine Finset.mem_filter.2 ⟨?_, by rwa [hs.1]⟩
    exact PatternedComplex.mem_cellDarts.2 (Setoid.trans' _
      (PatternedComplex.mem_cellDarts.1 hd₁) (circleSetoid_left C.rot C.flip d))
  · intro d hd
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_filter.1 hd
    have hcell : C.flip d ∈ cellDarts (P.origin u) := PatternedComplex.mem_cellDarts.2
      (Setoid.trans' _ (PatternedComplex.mem_cellDarts.1 hd₁)
        (circleSetoid_right C.rot C.flip d))
    rw [farSide, Finset.mem_filter, hs.2]
    simp only [hcell, true_and]
    generalize crossingPotential (P.curveDarts q) d = a at hd₂
    generalize P.label q u = b at hd₂
    split_ifs with hX <;> simp only [hX, not_true, not_false_iff, iff_false, iff_true] <;>
      revert hd₂ <;> revert a b <;> decide

/-- On the far side of a curve seen from a point of another, the first comes before it. -/
theorem exists_lt_of_mem_farSide {u : P.CutDart} {q q' : Point P.count} (hq : P.Bounds u q)
    (hne : ¬ P.SameCurve q q') {d : Fin C.size} {i : Fin (P.count d)}
    (hi : P.SameCurve q ⟨d, i⟩) (hd : d ∈ P.farSide u q') :
    ∃ j : Fin (P.count d), j < i ∧ P.SameCurve q' ⟨d, j⟩ := by
  have hoff : P.onCurve q' ⟨d, i⟩ = 0 := onCurve_eq_zero fun h => hne (hi.trans h.symm)
  have hl : P.label q' u = P.placeLabel q' (P.gapBefore ⟨d, i⟩) := by
    rcases hq.or_flipPoint hi with h | h <;> rw [hP.label_eq_of_sameCutCell hC q' h]
    · rfl
    · show P.placeLabel q' _ = _
      rw [hP.placeLabel_beforePlace_flipPoint hC, placeLabel_place, hoff, add_zero]
  by_contra hno
  refine (Finset.mem_filter.1 hd).2 (Eq.trans ?_ hl.symm)
  have h0 : ∀ j ∈ ({j | j.1 < i.1} : Finset (Fin (P.count d))), P.onCurve q' ⟨d, j⟩ = 0 :=
    fun j hj => onCurve_eq_zero fun h => hno ⟨j, (Finset.mem_filter.1 hj).2, h⟩
  exact ((congrArg (crossingPotential (P.curveDarts q') d + ·) (Finset.sum_eq_zero h0)).trans
    (add_zero _)).symm

/-- **Two curves of a cell cut off disjoint sides**, each seen from a cell beside the other. -/
theorem disjoint_farSide_of_bounds {u v : P.CutDart} {q q' : Point P.count} (hq : P.Bounds u q)
    (hq' : P.Bounds v q') (hcell : C.cellSetoid (P.origin u) (P.origin v))
    (hne : ¬ P.SameCurve q q') : Disjoint (P.farSide v q) (P.farSide u q') := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hY
  obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.2 hY
  have hclean : ∀ d ∈ P.farSide v q, d ∈ P.farSide u q' →
      d ∉ P.curveDarts q ∧ d ∉ P.curveDarts q' := by
    have key : ∀ {u v : P.CutDart} {q q' : Point P.count}, P.Bounds u q → P.Bounds v q' →
        ¬ P.SameCurve q q' → ∀ d ∈ P.farSide v q, d ∈ P.farSide u q' → d ∉ P.curveDarts q := by
      intro u v q q' hq hq' hne d hd hd' hX
      obtain ⟨i, hi⟩ := mem_curveDarts.1 hX
      obtain ⟨j, hji, hj⟩ := hP.exists_lt_of_mem_farSide hC hq hne hi hd'
      obtain ⟨k, hkj, hk⟩ :=
        hP.exists_lt_of_mem_farSide hC hq' (fun h => hne h.symm) hj hd
      obtain rfl := hP.edge_once d k i (hk.symm.trans hi)
      exact lt_irrefl _ (hkj.trans hji)
    exact fun d hd hd' =>
      ⟨key hq hq' hne d hd hd', key hq' hq (fun h => hne h.symm) d hd' hd⟩
  have hside := hP.isCurveSide_farSide hC v q
  have hside' := hP.isCurveSide_farSide hC u q'
  have hsub : cellDarts d₀ ⊆ P.farSide v q ∩ P.farSide u q' := by
    refine cellDarts_subset_of_closed (fun e he => ?_) (fun e he => ?_) hd₀ <;>
      obtain ⟨he, he'⟩ := Finset.mem_inter.1 he
    · exact Finset.mem_inter.2 ⟨hside.rot_mem e he, hside'.rot_mem e he'⟩
    · exact Finset.mem_inter.2 ⟨(hside.flip_mem_iff e he).2 (hclean e he he').1,
        (hside'.flip_mem_iff e he').2 (hclean e he he').2⟩
  have hmem : C.cellSetoid d₀ q.1 := Setoid.trans' _ (Setoid.symm' _
    (PatternedComplex.mem_cellDarts.1 (Finset.mem_filter.1 (Finset.mem_inter.1 hd₀).1).1))
    (Setoid.trans' _ (Setoid.symm' _ hcell) (SameCutCell.cellSetoid_origin hq))
  have h₁ := (Finset.mem_inter.1 (hsub (PatternedComplex.mem_cellDarts.2 hmem))).1
  have h₂ := (Finset.mem_inter.1 (hsub (PatternedComplex.mem_cellDarts.2
    (Setoid.trans' _ hmem (circleSetoid_right C.rot C.flip q.1))))).1
  exact (hside.flip_mem_iff _ h₁).1 h₂ (fst_mem_curveDarts (SameCurve.refl q))

/-- **The far sides of two curves bounding a cell are disjoint.** -/
theorem disjoint_farSide {u : P.CutDart} {q q' : Point P.count} (hq : P.Bounds u q)
    (hq' : P.Bounds u q') (hne : ¬ P.SameCurve q q') :
    Disjoint (P.farSide u q) (P.farSide u q') :=
  hP.disjoint_farSide_of_bounds hC hq hq' (Setoid.refl' _ _) hne

/-- The tails in a cut cell are beyond no curve. -/
theorem notMem_farSide_of_seg_zero {u : P.CutDart} {d : Fin C.size}
    (hd : P.SameCutCell u (.seg ⟨d, 0⟩)) (q : Point P.count) : d ∉ P.farSide u q := fun hf => by
  refine (Finset.mem_filter.1 hf).2 ?_
  rw [hP.label_eq_of_sameCutCell hC q hd]
  show _ = crossingPotential _ _ + _
  rw [Finset.filter_false_of_mem (fun i _ => by simp), Finset.sum_empty, add_zero]

/-- A segment in a cut cell lies in the old cell, off the inner darts of all far sides. -/
theorem notMem_innerDarts_of_seg {u : P.CutDart} {x : Place P.count}
    (hx : P.SameCutCell u (.seg x)) (q : Point P.count) :
    x.1 ∉ innerDarts (P.curveDarts q) (P.farSide u q) := by
  intro h
  obtain ⟨hf, hX⟩ := Finset.mem_filter.1 h
  refine (Finset.mem_filter.1 hf).2 ?_
  rw [hP.label_eq_of_sameCutCell hC q hx]
  exact (placeLabel_of_notMem hX).symm

/-- Off all far sides the tails are in the cut cell. -/
theorem sameCutCell_seg_zero {u : P.CutDart} {d : Fin C.size} (hd : d ∈ cellDarts (P.origin u))
    (hn : ∀ q, P.Bounds u q → d ∉ P.farSide u q) : P.SameCutCell u (.seg ⟨d, 0⟩) := by
  by_contra hd₀
  let S : Finset (Fin C.size) := {e ∈ cellDarts (P.origin u) |
    (∀ q, P.Bounds u q → e ∉ P.farSide u q) ∧ ¬ P.SameCutCell u (.seg ⟨e, 0⟩)}
  have hback : ∀ (e : Fin C.size) (i : ℕ) (hi : i < P.count e),
      (∀ q, P.Bounds u q → e ∉ P.farSide u q) →
        P.Bounds u ⟨e, ⟨i, hi⟩⟩ → P.SameCutCell u (.seg ⟨e, 0⟩) := by
    intro e i
    induction i with
    | zero =>
      intro hi _ hb
      have hs : P.SameCutCell (.seg ⟨e, 0⟩) (.beside ⟨e, ⟨0, hi⟩⟩) :=
        sameCutCell_seg_beforePlace (⟨e, ⟨0, hi⟩⟩ : Point P.count)
      exact SameCutCell.trans hb hs.symm
    | succ i _ =>
      intro hi hne hb
      refine absurd ?_ (hne (P.flipPoint ⟨e, ⟨i, by omega⟩⟩) ?_)
      · have := (hP.farSide_at_point hC (u := u) (q := P.flipPoint ⟨e, ⟨i, by omega⟩⟩) ?_).2.2
        · rwa [fst_flipPoint, C.flip_flip] at this
        all_goals
          refine SameCutCell.trans hb ((sameCutCell_seg_beforePlace _).symm.trans ?_)
          exact sameCutCell_seg_place (⟨e, ⟨i, by omega⟩⟩ : Point P.count)
      · refine SameCutCell.trans hb ((sameCutCell_seg_beforePlace _).symm.trans ?_)
        exact sameCutCell_seg_place (⟨e, ⟨i, by omega⟩⟩ : Point P.count)
  have hclean : ∀ e ∈ S, ∀ q, P.Bounds u q → e ∉ P.curveDarts q := fun e he q hq hX => by
    obtain ⟨-, he₂, he₃⟩ := Finset.mem_filter.1 he
    obtain ⟨i, hi⟩ := mem_curveDarts.1 hX
    exact he₃ (hback e i.1 i.2 he₂ ((hP.bounds_iff hC hq hi).2 (he₂ q hq)))
  have hsub : cellDarts d ⊆ S := by
    refine cellDarts_subset_of_closed (fun e he => ?_) (fun e he => ?_)
      (Finset.mem_filter.2 ⟨hd, hn, hd₀⟩) <;> obtain ⟨he₁, he₂, he₃⟩ := Finset.mem_filter.1 he
    · refine Finset.mem_filter.2 ⟨PatternedComplex.mem_cellDarts.2 (Setoid.trans' _
        (PatternedComplex.mem_cellDarts.1 he₁) (circleSetoid_left C.rot C.flip e)),
        fun q hq h => he₂ q hq ((hP.isCurveSide_farSide hC u q).rot_mem_iff e |>.1 h),
        fun h => he₃ ?_⟩
      have hs : P.SameCutCell (.seg ⟨e, 0⟩) (.seg ⟨C.rot e, 0⟩) := by
        have hr := (sameCutCell_cutFlip (CutDart.seg (⟨e, 0⟩ : Place P.count))).trans
          (sameCutCell_cutNext _)
        rwa [cutFlip, P.cutNext_seg_eq_seg (y := ⟨C.rot e, 0⟩) (by simp [P.count_flip])
          (C.next_flip e).symm rfl] at hr
      exact SameCutCell.trans h hs.symm
    · have hne : ∀ q, P.Bounds u q → C.flip e ∉ P.farSide u q := fun q hq h => by
        have := ((hP.isCurveSide_farSide hC u q).flip_mem_iff _ h).2
          fun hX => hclean e he q hq (((hP.isNormalCrossing q).flip_mem_iff e).1 hX)
        rw [C.flip_flip] at this
        exact he₂ q hq this
      refine Finset.mem_filter.2 ⟨PatternedComplex.mem_cellDarts.2 (Setoid.trans' _
        (PatternedComplex.mem_cellDarts.1 he₁) (circleSetoid_right C.rot C.flip e)), hne,
        fun h => ?_⟩
      by_cases hc : P.count e = 0
      · refine he₃ (SameCutCell.trans h ?_)
        have := sameCutCell_cutFlip (CutDart.seg (⟨C.flip e, 0⟩ : Place P.count))
        rwa [show P.cutFlip (.seg ⟨C.flip e, 0⟩) = .seg ⟨e, 0⟩ from congrArg CutDart.seg
          (Place.ext_val (C.flip_flip e) (by simp [P.count_flip, hc]))] at this
      · have hq : P.Bounds u ⟨C.flip e, ⟨0, by rw [P.count_flip]; omega⟩⟩ :=
          SameCutCell.trans h (sameCutCell_seg_beforePlace
            (⟨C.flip e, ⟨0, by rw [P.count_flip]; omega⟩⟩ : Point P.count))
        exact hclean e he _ hq (((hP.isNormalCrossing _).flip_mem_iff e).1
          (fst_mem_curveDarts (SameCurve.refl _)))
  by_cases hb : ∃ q, P.Bounds u q
  · obtain ⟨q, hq⟩ := hb
    refine hclean q.1 (hsub ?_) q hq (fst_mem_curveDarts (SameCurve.refl q))
    exact PatternedComplex.mem_cellDarts.2 (Setoid.trans' _
      (Setoid.symm' _ (PatternedComplex.mem_cellDarts.1 hd)) (SameCutCell.cellSetoid_origin hq))
  · obtain ⟨e, he⟩ := exists_seg_zero_of_forall_not_bounds (not_exists.1 hb)
    refine (Finset.mem_filter.1 (hsub ?_)).2.2 he
    exact PatternedComplex.mem_cellDarts.2 (Setoid.trans' _
      (Setoid.symm' _ (PatternedComplex.mem_cellDarts.1 hd)) (SameCutCell.cellSetoid_origin he))

/-- **The edges entering a cut cell** are those of the old cell off the inner darts of all far
sides. -/
theorem exists_seg_iff {u : P.CutDart} {d : Fin C.size} :
    (∃ x : Place P.count, x.1 = d ∧ P.SameCutCell u (.seg x)) ↔
      d ∈ cellDarts (P.origin u) ∧
        ∀ q, P.Bounds u q → d ∉ innerDarts (P.curveDarts q) (P.farSide u q) := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    exact ⟨hx.mem_cellDarts, fun q _ => hP.notMem_innerDarts_of_seg hC hx q⟩
  · rintro ⟨hd, hin⟩
    by_cases h : ∀ q, P.Bounds u q → d ∉ P.farSide u q
    · exact ⟨⟨d, 0⟩, rfl, hP.sameCutCell_seg_zero hC hd h⟩
    · obtain ⟨q, hq, hf⟩ : ∃ q, P.Bounds u q ∧ d ∈ P.farSide u q := by simpa using h
      have hX : d ∈ P.curveDarts q := by
        by_contra hX
        exact hin q hq (Finset.mem_filter.2 ⟨hf, hX⟩)
      obtain ⟨i, hi⟩ := mem_curveDarts.1 hX
      exact ⟨Point.place ⟨d, i⟩, rfl, SameCutCell.trans
        ((hP.bounds_flipPoint_iff hC hq hi).2 hf) (sameCutCell_seg_place _).symm⟩

end IsNormal

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
