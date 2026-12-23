/-
The pieces into which a normal pattern cuts a prism.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.PrismCrossing

/-!
# Pieces of prisms

A normal curve on the sphere of a prism either misses both ends, and then both its sides are prism
sides, or crosses both ends, and then no vertical. In both cases the cells into which it cuts the
prism are prisms again, so that a cell of a cut complex that is no prism comes from one that is
none.

## Main results

* `Pattern.IsNormal.isBesidePrism_of_not_crosses`: a curve that misses an end cuts off prisms over
  new lakes alone.
* `PatternedComplex.Pattern.IsNormal.isPrismCell_cut`: the pieces of a prism are prisms.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern} {u : P.CutDart}

/-- The dart above a dart of the cut complex. -/
theorem crossEnd_cutEquiv (w : P.CutDart) : crossEnd (cutEquiv P w) =
    cutEquiv P (P.cutNext (P.cutFlip (P.cutNext (P.cutNext (P.cutFlip w))))) := by
  rw [crossEnd, cut_rot, cut_flip, cut_rot, cutFlip_cutFlip, cut_rot]

/-- The next dart at a corner. -/
theorem cutNext_cutFlip_seg_zero (e : Fin C.size) :
    P.cutNext (P.cutFlip (.seg ⟨e, 0⟩)) = .seg ⟨C.rot e, 0⟩ :=
  P.cutNext_seg_eq_seg (by simp [P.count_flip]) (C.next_flip e).symm rfl

/-- The iterates of a rim in the cut complex. -/
theorem iterate_next_cutEquiv (n : ℕ) (w : P.CutDart) :
    (C.cut P).next^[n] (cutEquiv P w) = cutEquiv P (P.cutNext^[n] w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, cut_next]

/-- The points of a curve are in one old cell. -/
theorem SameCurve.cellSetoid {q r : Point P.count} (h : P.SameCurve q r) :
    C.cellSetoid q.1 r.1 := by
  rcases (show P.Bounds (.beside q) q from SameCutCell.refl _).or_flipPoint h with hb | hb
  · exact SameCutCell.cellSetoid_origin hb
  · refine Setoid.trans' _ (SameCutCell.cellSetoid_origin hb) ?_
    have := circleSetoid_right C.rot C.flip (C.flip r.1)
    rw [C.flip_flip] at this
    simp only [origin, fst_flipPoint]
    exact this

namespace IsNormal

variable (hP : P.IsNormal) (hC : C.IsSpherical) (hS : (C.cut P).IsSpherical)
include hP hC hS

omit hC hS in
/-- Along the side at a point of a curve through both ends one end of a prism is exchanged for
the other. -/
theorem sameRegion_flip_arc_of_crossed_ends {V : Finset (Fin C.size)} (h : IsPrism (P.origin u) V)
    (hvert : ∀ q, P.Bounds u q → ∀ x ∈ P.curveDarts q, x ∉ V) {a b : Fin C.size}
    (hVe : ∀ e, C.SameRegion a e → C.rot e ∈ V)
    (hA : ∀ e, C.SameRegion a e → C.SameRegion b (crossEnd e)) {p : Point P.count}
    (hp : C.SameRegion a p.1) (hb : P.Bounds u p ∨ P.Bounds u (P.flipPoint p)) :
    C.SameRegion b (C.flip (P.arc (P.flipPoint p)).1) := by
  have hv : C.rot p.1 ∈ V := hVe _ hp
  have hs : ∀ q, P.SameCurve p q → q.1 ∉ V := fun q hq => hb.elim
    (fun hb => hvert p hb _ (fst_mem_curveDarts hq))
    fun hb => hvert _ hb _ (fst_mem_curveDarts ((P.sameCurve_flipPoint p).symm.trans hq))
  have hg := P.sameRegion_arc (P.flipPoint p)
  have hne := hP.arc_fst_ne (P.flipPoint p)
  have hgV := hs _ ((P.sameCurve_flipPoint p).trans (P.sameCurve_arc _))
  rw [fst_flipPoint] at hg hne
  have hrot : C.next (C.flip p.1) = C.rot p.1 := C.next_flip _
  have hreg : C.SameRegion (C.rot p.1) (P.arc (P.flipPoint p)).1 :=
    (sameRegion_flip_rot p.1).symm.trans hg
  generalize (P.arc (P.flipPoint p)).1 = g at hreg hne hgV
  have hrim := h.rim _ hv
  obtain ⟨n, hn⟩ := SameRegion.exists_iterate hreg
  have hfour : ∀ m, C.next^[m] (C.rot p.1) = C.rot p.1 ∨
      C.next^[m] (C.rot p.1) = C.next (C.rot p.1) ∨
      C.next^[m] (C.rot p.1) = C.next (C.next (C.rot p.1)) ∨
      C.next^[m] (C.rot p.1) = C.next (C.next (C.next (C.rot p.1))) := fun m => by
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [iterate_succ_apply']
      rcases ih with e | e | e | e <;> rw [e]
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
        Or.inr (Or.inr (Or.inr rfl)), Or.inl hrim]
  rcases hn ▸ hfour n with e | e | e | e
  · exact absurd (e ▸ hv) hgV
  · rw [e, next_apply, show C.flip (C.rot p.1) = C.rot (crossEnd p.1) from flip_rot_eq _]
    exact (hA _ hp).trans (sameRegion_flip_rot_rot _).symm
  · exact absurd (e ▸ h.next_next_mem _ hv) hgV
  · exact absurd (e.trans (C.next.injective (hrot.trans hrim.symm)).symm) hne

omit hP hC hS in
/-- An old dart of the cut cell leads to a segment of it. -/
private theorem exists_seg_of_old : ∀ c w,
    (P.SameCutCell u w ∧ (∀ q, w ≠ .beside q) ∧ C.SameRegion c (P.origin w)) →
      ∃ x : Place P.count,
        (P.SameCutCell u (.seg x) ∧ (∀ q, (.seg x : P.CutDart) ≠ .beside q) ∧
          C.SameRegion c (P.origin (.seg x))) ∧
        (C.cut P).SameRegion (cutEquiv P w) (cutEquiv P (.seg x)) := by
  rintro c (x | q | q) ⟨hw, hne, hr⟩
  · exact ⟨x, ⟨hw, hne, hr⟩, Perm.SameCycle.refl _ _⟩
  · refine ⟨(P.arc q).place, ⟨SameCutCell.trans hw (sameCutCell_cutNext (CutDart.along q)),
      fun _ => by simp, hr.trans (P.sameRegion_arc q)⟩, ?_⟩
    have h₁ := (Perm.SameCycle.refl (C.cut P).next (cutEquiv P (.along q))).apply_right
    rwa [cut_next] at h₁
  · exact absurd rfl (hne q)

omit hS in
/-- An end crossed by the bounding curves reaches into the cut cell. -/
private theorem exists_seg_of_end {V : Finset (Fin C.size)} (h : IsPrism (P.origin u) V)
    (hcr : ∀ q, P.Bounds u q → ∀ e, C.rot e ∈ V → C.Crosses (P.curveDarts q) e) (c : Fin C.size)
    (hc : C.rot c ∈ V) :
    ∃ x : Place P.count, P.SameCutCell u (.seg x) ∧ (∀ q, (.seg x : P.CutDart) ≠ .beside q) ∧
      C.SameRegion c (P.origin (.seg x)) := by
  by_cases hq : ∃ q, P.Bounds u q
  · obtain ⟨q, hq⟩ := hq
    obtain ⟨x, hx, hcx⟩ := hcr q hq c hc
    obtain ⟨i, hi⟩ := mem_curveDarts.1 hx
    rcases hq.or_flipPoint hi with hb | hb
    · exact ⟨P.gapBefore ⟨x, i⟩, SameCutCell.trans hb
        (sameCutCell_seg_beforePlace _).symm, fun _ => by simp, hcx⟩
    · exact ⟨Point.place ⟨x, i⟩, SameCutCell.trans hb
        (sameCutCell_seg_place _).symm, fun _ => by simp, hcx⟩
  · exact ⟨⟨c, 0⟩, hP.sameCutCell_seg_zero hC (h.mem_cellDarts_of_rot_mem hc)
      fun q hb => absurd ⟨q, hb⟩ hq, fun _ => by simp, Perm.SameCycle.refl _ _⟩

omit hC hS in
/-- Crossing from one end of the cut prism leads to the other. -/
private theorem crossEnd_of_ends {V : Finset (Fin C.size)} (h : IsPrism (P.origin u) V)
    (hvert : ∀ q, P.Bounds u q → ∀ x ∈ P.curveDarts q, x ∉ V)
    (hcount : ∀ v ∈ V, P.SameCutCell u (.seg ⟨v, 0⟩) → P.count v = 0) :
    ∀ a b : Fin C.size, (∀ e, C.SameRegion a e → C.rot e ∈ V) →
      (∀ e, C.SameRegion a e → C.SameRegion b (crossEnd e)) → ∀ w,
      (P.SameCutCell u w ∧ (∀ q, w ≠ .beside q) ∧ C.SameRegion a (P.origin w)) →
        P.SameCutCell u (P.cutNext (P.cutFlip (P.cutNext (P.cutNext (P.cutFlip w))))) ∧
          (∀ q, P.cutNext (P.cutFlip (P.cutNext (P.cutNext (P.cutFlip w)))) ≠ .beside q) ∧
          C.SameRegion b
            (P.origin (P.cutNext (P.cutFlip (P.cutNext (P.cutNext (P.cutFlip w)))))) := by
  rintro a b hVe hA w ⟨hw, hne, hr⟩
  have hz := SameCutCell.trans hw ((sameCutCell_cutFlip w).trans (sameCutCell_cutNext _))
  refine ⟨SameCutCell.trans hz ((sameCutCell_cutNext _).trans
    ((sameCutCell_cutFlip _).trans (sameCutCell_cutNext _))), ?_⟩
  rcases w with x | p | p
  · by_cases hx : x.2.1 = 0
    · obtain ⟨d, i⟩ := x
      obtain rfl : i = 0 := Fin.ext hx
      rw [cutNext_cutFlip_seg_zero] at hz ⊢
      rw [P.cutNext_seg_eq_seg (y := ⟨C.next (C.rot d), 0⟩)
        (by simp [hcount _ (hVe d hr) hz]) rfl rfl, cutNext_cutFlip_seg_zero]
      exact ⟨fun _ => by simp, by simpa [origin, crossEnd, next_apply] using hA d hr⟩
    · obtain ⟨p, rfl⟩ := (eq_zero_or_exists_place x).resolve_left hx
      rw [cutFlip_seg_place, cutNext_seg_beforePlace]
      simp only [cutNext.eq_2]
      rw [cutFlip_seg_place, cutNext_seg_beforePlace]
      refine ⟨fun _ => by simp, ?_⟩
      simpa [origin] using
        hP.sameRegion_flip_arc_of_crossed_ends h hvert hVe hA (p := p) hr
        (Or.inr (SameCutCell.trans hw (sameCutCell_seg_place p)))
  · simp only [cutFlip, cutNext, P.arc_arc]
    refine ⟨fun _ => by simp, ?_⟩
    simpa [origin, Point.place] using
      hP.sameRegion_flip_arc_of_crossed_ends h hvert hVe hA (p := p) hr
      (Or.inl (SameCutCell.trans hw (sameCutCell_along_beside p)))
  · exact absurd rfl (hne p)

omit hP hC hS in
/-- An uncut dart of the cut cell has an end dart at its tail. -/
private theorem exists_end_of_seg {V : Finset (Fin C.size)} (h : IsPrism (P.origin u) V)
    {d : Fin C.size} (hd : P.SameCutCell u (.seg ⟨d, 0⟩)) :
    ∃ w, (P.SameCutCell u w ∧ (∀ q, w ≠ .beside q) ∧ C.rot (P.origin w) ∈ V) ∧
      AtTail (cutEquiv P (.seg ⟨d, 0⟩)) (cutEquiv P w) := by
  obtain ⟨e, hde, he⟩ := h.exists_end_atTail (x := d) (SameCutCell.mem_cellDarts hd)
  have ht : AtTail (cutEquiv P (.seg ⟨d, 0⟩)) (cutEquiv P (.seg ⟨e, 0⟩)) := by
    rcases hde with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (rot_seg_zero d).symm)
    · exact Or.inr (Or.inr (by rw [rot_seg_zero, rot_seg_zero]))
  refine ⟨.seg ⟨e, 0⟩, ⟨?_, fun _ => by simp, he⟩, ht⟩
  have h₁ := SameCutCell.trans hd ((sameCutCell_cutFlip _).trans (sameCutCell_cutNext _))
  rw [cutNext_cutFlip_seg_zero] at h₁
  have h₂ := SameCutCell.trans h₁ ((sameCutCell_cutFlip _).trans (sameCutCell_cutNext _))
  rw [cutNext_cutFlip_seg_zero] at h₂
  rcases hde with rfl | rfl | rfl
  exacts [hd, h₁, h₂]

/-- **Cut along curves through both ends a prism gives a prism.** -/
theorem isPrismCell_of_crossed_ends {V : Finset (Fin C.size)} (h : IsPrism (P.origin u) V)
    (hcr : ∀ q, P.Bounds u q → ∀ e, C.rot e ∈ V → C.Crosses (P.curveDarts q) e) :
    IsPrismCell (cutEquiv P u) := by
  obtain ⟨a, b, hac, hbc, hka, hkb, hab, hends, hA, hB⟩ := h.exists_ends hC
  have hVa : C.rot a ∈ V := (hends a).2 (Or.inl (Perm.SameCycle.refl _ _))
  have hVb : C.rot b ∈ V := (hends b).2 (Or.inr (Perm.SameCycle.refl _ _))
  have hvert : ∀ q, P.Bounds u q → ∀ x ∈ P.curveDarts q, x ∉ V := fun q hq x hx hxV =>
    h.notMem_of_crosses (hP.isNormalCrossing q) (hP.isCrossingPotential hC q) (hcr q hq) hxV hx
  have hcount : ∀ v ∈ V, P.SameCutCell u (.seg ⟨v, 0⟩) → P.count v = 0 := fun v hv hv₀ => by
    by_contra hne
    exact hvert _ (SameCutCell.trans hv₀ (sameCutCell_seg_beforePlace
      (⟨v, ⟨0, Nat.pos_of_ne_zero hne⟩⟩ : Point P.count))) v
      (fst_mem_curveDarts (SameCurve.refl _)) hv
  -- the parts of the ends in the cell
  let At : Fin C.size → P.CutDart → Prop := fun c w =>
    P.SameCutCell u w ∧ (∀ q, w ≠ .beside q) ∧ C.SameRegion c (P.origin w)
  have hseg := exists_seg_of_old (P := P) (u := u)
  have hexists := hP.exists_seg_of_end hC h hcr
  have hregion : ∀ c, C.rot c ∈ V → ∀ x, At c (.seg x) → ∀ w,
      ((C.cut P).SameRegion (cutEquiv P (.seg x)) (cutEquiv P w) ↔ At c w) := by
    refine fun c hc x hx w => ⟨fun hw => ⟨SameCutCell.trans hx.1 (cellSetoid_of_sameRegion hw),
      ?_⟩, fun hw => ?_⟩
    · obtain ⟨n, hn⟩ := SameRegion.exists_iterate hw
      rw [iterate_next_cutEquiv] at hn
      obtain rfl := (cutEquiv P).injective hn
      exact ⟨(P.sameRegion_origin_iterate hx.2.1 n).2,
        hx.2.2.trans (P.sameRegion_origin_iterate hx.2.1 n).1⟩
    · obtain ⟨y, hy, hwy⟩ := hseg c w hw
      refine (hP.sameRegion_seg_of_lake hC hx.1 hy.1 ?_ (hx.2.2.symm.trans hy.2.2)).trans hwy.symm
      exact (C.kind_eq_of_sameRegion hx.2.2).trans (h.kind_end_dart hc)
  obtain ⟨xa, hxa⟩ := hexists a hVa
  obtain ⟨xb, hxb⟩ := hexists b hVb
  have hend : ∀ w, At a w ∨ At b w ↔
      P.SameCutCell u w ∧ (∀ q, w ≠ .beside q) ∧ C.rot (P.origin w) ∈ V := fun w => by
    simp only [At, hends]
    tauto
  have hcross := hP.crossEnd_of_ends h hvert hcount
  have hcov : ∀ d, P.SameCutCell u (.seg ⟨d, 0⟩) →
      ∃ w, (At a w ∨ At b w) ∧ AtTail (cutEquiv P (.seg ⟨d, 0⟩)) (cutEquiv P w) := fun d hd =>
    (exists_end_of_seg h hd).imp fun w hw => ⟨(hend w).2 hw.1, hw.2⟩
  refine isPrismCell_of_ends hS (a := cutEquiv P (.seg xa)) (b := cutEquiv P (.seg xb))
    (PatternedComplex.mem_cellDarts.2 hxa.1) (PatternedComplex.mem_cellDarts.2 hxb.1)
    ((cut_kind P _).trans ((C.kind_eq_of_sameRegion hxa.2.2).trans hka))
    ((cut_kind P _).trans ((C.kind_eq_of_sameRegion hxb.2.2).trans hkb))
    (fun hab' => hab ?_) (fun x hx => ?_) (fun e he he' => ?_) (fun e he => ?_) fun e he => ?_
  · exact ((hregion a hVa xa hxa _).1 hab').2.2.trans hxb.2.2.symm
  · obtain ⟨w, rfl⟩ := (cutEquiv P).surjective x
    have hw : P.SameCutCell u w := PatternedComplex.mem_cellDarts.1 hx
    obtain ⟨z, hz, hwz⟩ : ∃ z, (At a z ∨ At b z) ∧ AtTail (cutEquiv P w) (cutEquiv P z) := by
      rcases exists_atTail_beside w with ⟨r, hwr, hsame⟩ | ⟨d, rfl⟩
      · have hb : P.Bounds u r := SameCutCell.trans hw hsame
        have h₁ := SameCutCell.trans hb ((sameCutCell_cutFlip _).trans (sameCutCell_cutNext _))
        have h₂ := SameCutCell.trans h₁ ((sameCutCell_cutFlip _).trans (sameCutCell_cutNext _))
        simp only [cutFlip.eq_3, cutNext.eq_2] at h₁ h₂
        rw [cutFlip_seg_place, cutNext_seg_beforePlace] at h₂
        have hg : (P.arc r).1 ∈ cellDarts (P.origin u) := SameCutCell.mem_cellDarts h₁
        rcases h.cases_of_mem hg with hg | hg | hg
        · refine ⟨_, (hend _).2 ⟨h₁, fun _ => by simp, hg⟩,
            (atTail_iff_of_atTail hwr _).1 (Or.inr (Or.inl ?_))⟩
          rw [cut_rot]
          rfl
        · exact absurd hg (hvert r hb _ (fst_mem_curveDarts (P.sameCurve_arc r)))
        · refine ⟨_, (hend _).2 ⟨h₂, fun _ => by simp, by simpa [origin] using hg⟩,
            (atTail_iff_of_atTail hwr _).1 (Or.inr (Or.inr ?_))⟩
          rw [cut_rot, cut_rot]
          simp only [cutFlip.eq_3, cutNext.eq_2]
          rw [cutFlip_seg_place, cutNext_seg_beforePlace]
      · exact hcov d hw
    exact ⟨_, hwz, hz.imp (hregion a hVa xa hxa _).2 (hregion b hVb xb hxb _).2⟩
  · obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
    obtain ⟨hw, hne, hr⟩ :=
      (hend w).1 (he.imp (hregion a hVa xa hxa _).1 (hregion b hVb xb hxb _).1)
    rw [cut_rot] at he'
    obtain ⟨-, hne', hr'⟩ :=
      (hend _).1 (he'.imp (hregion a hVa xa hxa _).1 (hregion b hVb xb hxb _).1)
    rcases w with x | p | p
    · by_cases hx : x.2.1 = 0
      · obtain ⟨d, i⟩ := x
        obtain rfl : i = 0 := Fin.ext hx
        rw [cutNext_cutFlip_seg_zero] at hr'
        exact h.rot_notMem hr hr'
      · obtain ⟨p, rfl⟩ := (eq_zero_or_exists_place x).resolve_left hx
        rw [cutFlip_seg_place, cutNext_seg_beforePlace] at hr'
        simp only [origin, fst_flipPoint] at hr hr'
        exact h.rot_flip_notMem hr hr'
    · exact hne' _ rfl
    · exact hne p rfl
  · obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
    rw [crossEnd_cutEquiv]
    exact (hregion b hVb xb hxb _).2 (hcross a b (fun e he => (hends e).2 (Or.inl he)) hA w
      ((hregion a hVa xa hxa w).1 he))
  · obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
    rw [crossEnd_cutEquiv]
    exact (hregion a hVa xa hxa _).2 (hcross b a (fun e he => (hends e).2 (Or.inr he)) hB w
      ((hregion b hVb xb hxb w).1 he))

omit hS in
/-- **A curve that misses an end makes all children prisms with a new lake as an end.** -/
theorem isBesidePrism_of_not_crosses (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
    {d : Fin C.size} {V : Finset (Fin C.size)} (hd : IsPrism d V) {q : Point P.count}
    (hq : q.1 ∈ cellDarts d)
    (hmiss : ∃ e, C.rot e ∈ V ∧ ¬ C.Crosses (P.curveDarts q) e) {v : P.CutDart}
    (hv : C.cellSetoid d (P.origin v)) : P.IsBesidePrism v := by
  obtain ⟨a, b, hac, hbc, -, -, hab, hends, hA, hB'⟩ := hd.exists_ends hC
  obtain ⟨h₁, h₂, h₃⟩ := hP.farSide_at_point hC (SameCutCell.refl (.beside q) : P.Bounds _ q)
  have hK : cellDarts (P.origin (.beside q)) = cellDarts d :=
    (cellDarts_eq_of_cellSetoid (PatternedComplex.mem_cellDarts.1 hq)).symm
  rw [hK] at h₁
  have hsub : P.farSide (.beside q) q ⊆ cellDarts d := hK ▸ Finset.filter_subset _ _
  -- a side without the tails of a given dart
  have hside : ∀ c ∈ cellDarts d, ∃ T, C.IsCurveSide (P.curveDarts q) T ∧
      T ⊆ cellDarts d ∧ T.Nonempty ∧ c ∉ T := fun c hc => by
    by_cases hcT : c ∈ P.farSide (.beside q) q
    · refine ⟨_, hP.isCurveSide_nearSide hC (.beside q) q, ?_, ⟨q.1, ?_⟩, ?_⟩
      · rw [hK]
        exact Finset.sdiff_subset
      · rw [hK]
        exact Finset.mem_sdiff.2 ⟨h₁, h₂⟩
      · exact fun hh => (Finset.mem_sdiff.1 hh).2 hcT
    · exact ⟨_, hP.isCurveSide_farSide hC _ q, hsub, ⟨_, h₃⟩, hcT⟩
  have hnone : ∀ e, C.rot e ∈ V → ¬ C.Crosses (P.curveDarts q) e := by
    have hboth : ∀ c, (C.Crosses (P.curveDarts q) c ∧ (c = a ∨ c = b)) →
        C.Crosses (P.curveDarts q) a ∧ C.Crosses (P.curveDarts q) b := by
      rintro c ⟨hc, rfl | rfl⟩
      · obtain ⟨T, hT, hTK, hne, hbT⟩ := hside b hbc
        exact ⟨hc, hd.crosses_of_crosses (hP.isNormalCrossing q) hV hT hTK hne
          (fun e => (hends e).trans Or.comm) (fun h => hab h.symm) hA hbT hc⟩
      · obtain ⟨T, hT, hTK, hne, haT⟩ := hside a hac
        exact ⟨hd.crosses_of_crosses (hP.isNormalCrossing q) hV hT hTK hne hends hab hB' haT hc, hc⟩
    intro e he hc
    obtain ⟨e₀, he₀, hn₀⟩ := hmiss
    obtain ⟨ha', hb'⟩ : C.Crosses (P.curveDarts q) a ∧ C.Crosses (P.curveDarts q) b :=
      ((hends e).1 he).elim (fun hae => hboth a ⟨hc.congr hae.symm, Or.inl rfl⟩)
        fun hbe => hboth b ⟨hc.congr hbe.symm, Or.inr rfl⟩
    exact hn₀ (((hends e₀).1 he₀).elim ha'.congr hb'.congr)
  -- the point on a side of the curve away from the child
  obtain ⟨q', hs, hsep⟩ : ∃ q', P.SameCurve q q' ∧
      P.label q' v ≠ P.label q' (.beside q') := by
    by_cases hl : P.label q v = P.label q (.beside q)
    · refine ⟨P.flipPoint q, P.sameCurve_flipPoint q, ?_⟩
      rw [hP.label_beside_self, ← (P.sameCurve_flipPoint q).curveDarts_eq, fst_flipPoint,
        (hP.isCrossingPotential hC q).2, if_pos (fst_mem_curveDarts (SameCurve.refl q)),
        ← (P.sameCurve_flipPoint q).label_eq, hl, hP.label_beside_self]
      exact fun e => one_ne_zero (add_left_cancel (e.symm.trans (add_zero _).symm))
    · exact ⟨q, SameCurve.refl q, hl⟩
  have hq' : q'.1 ∈ cellDarts d := PatternedComplex.mem_cellDarts.2
    (Setoid.trans' _ (PatternedComplex.mem_cellDarts.1 hq) hs.cellSetoid)
  have hK' : cellDarts (P.origin (.beside q')) = cellDarts d :=
    (cellDarts_eq_of_cellSetoid (PatternedComplex.mem_cellDarts.1 hq')).symm
  obtain ⟨-, h₂', h₃'⟩ :=
    hP.farSide_at_point hC (SameCutCell.refl (.beside q') : P.Bounds _ q')
  exact hP.isBesidePrism_of_prismSide hC (hC.cut P) hV hB
    (Setoid.trans' _ (Setoid.symm' _ (PatternedComplex.mem_cellDarts.1 hq')) hv)
    (SameCutCell.refl (.beside q') : P.Bounds _ q') hsep
    (hd.isPrismSide hC (hP.isCurveSide_farSide hC _ q') (hK' ▸ Finset.filter_subset _ _)
      ⟨_, h₃'⟩ (fun h => h₂' (h hq')) fun e he => hs.curveDarts_eq ▸ hnone e he)

/-- **The pieces of a prism are prisms**: cut along a normal pattern a prism gives prisms only. -/
theorem isPrismCell_cut (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
    (h : IsPrismCell (P.origin u)) : IsPrismCell (cutEquiv P u) := by
  obtain ⟨V, h⟩ := h
  by_cases hu : P.IsBesidePrism u
  · exact hu.isPrismCell
  · exact hP.isPrismCell_of_crossed_ends hC hS h fun q hq e he => by_contra fun hmiss =>
      hu (hP.isBesidePrism_of_not_crosses hC hV hB h (hP.farSide_at_point hC hq).1
        ⟨e, he, hmiss⟩ (Setoid.refl' _ _))

omit hS in
/-- **A cell of the core comes from the core.** -/
theorem isCore_origin (hV : C.IsVertexCapped) (hB : C.IsBridgeless) {v : P.CutDart}
    (hv : (C.cut P).IsCore (cutEquiv P v)) : C.IsCore (P.origin v) :=
  fun h => hv (hP.isPrismCell_cut hC (hC.cut P) hV hB h)

omit hS in
/-- **Cutting along a normal pattern is a descent.** -/
theorem isDescent_origin (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
    (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120) :
    C.IsDescent (C' := C.cut P) fun e => P.origin ((cutEquiv P).symm e) :=
  hP.isDescent_cut hC hV hB hw fun _ hv => hP.isCore_origin hC hV hB hv

end IsNormal

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
