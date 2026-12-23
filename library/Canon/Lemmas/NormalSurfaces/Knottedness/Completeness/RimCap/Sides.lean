/-
The sides and the far end of the cells over a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.LakeArcs
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Runs
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Vertices

/-!
# The sides and the far end of the cells over a band disc

Along the rim of a band disc the sheet above runs without a mark, so the far edges of the quads
lie in one face. The arcs of the disc in the lakes run on from one to the next through unmarked
points until they come to the rim, so the lake side over each is in the face of a segment rising
at an end of the chain, and the two are one face when the disc has no mark inside.

## Main results

* `IsBallRim.faceSetoid_farEdge`: the far edges lie in one face.
* `IsBallRim.exists_side_faceSetoid`, `IsBallRim.faceSetoid_sides`: the sides in lakes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- The same point, seen from the end that crosses the surface upwards. -/
private def upOf (P : C.Pattern) (s : Point P.count → Bool) (z : Point P.count) : Point P.count :=
  if s z = true then z else P.flipPoint z

/-- The end, crossed downwards, of the arc through a point. -/
private def downOf (P : C.Pattern) (s : Point P.count → Bool) (z : Point P.count) :
    Point P.count :=
  if s z = true then P.arc z else z

/-- At an inner point the corner of the disc is the whole point. -/
private theorem rimCorner_of_isInner {x y : Point P.count}
    (hi : P.IsInner A x) (hxy : circleSetoid P.flipPoint P.gluePoint x y) :
    P.rimCornerSetoid A x y := by
  let T : Point P.count → Prop := fun v =>
    circleSetoid P.flipPoint P.gluePoint x v ∧ P.rimCornerSetoid A x v
  have hf : ∀ v, T v → T (P.flipPoint v) := fun v hv =>
    ⟨Setoid.trans' _ hv.1 (circleSetoid_left _ _ v), Setoid.trans' _ hv.2 (circleSetoid_left _ _ v)⟩
  have hg : ∀ v, T v → T (P.gluePoint v) := fun v ⟨hv, hv'⟩ => by
    have hc := Setoid.trans' _ hv (circleSetoid_right P.flipPoint P.gluePoint v)
    refine ⟨hc, Setoid.trans' _ hv' ?_⟩
    have := circleSetoid_right P.flipPoint (P.pieceGlue fun q => A q ∧ A (P.gluePoint q)) v
    rwa [show P.pieceGlue (fun q => A q ∧ A (P.gluePoint q)) v = P.gluePoint v from
      if_pos ⟨hi v hv, hi _ hc⟩] at this
  have hle : circleSetoid P.flipPoint P.gluePoint ≤ Setoid.ker T :=
    circleSetoid_le (fun v => propext ⟨hf v, fun e => P.flipPoint_flipPoint v ▸ hf _ e⟩)
      fun v => propext ⟨hg v, fun e => P.gluePoint_gluePoint v ▸ hg _ e⟩
  exact (Eq.mp (hle hxy) (⟨Setoid.refl' _ x, Setoid.refl' _ x⟩ : T x)).2

namespace IsBallRim

variable (h : P.IsBallRim s A) (hG : C.IsGoodStage)
include h

/-- Seen upwards the two sides of a point agree. -/
private theorem upOf_flipPoint (z : Point P.count) : upOf P s (P.flipPoint z) = upOf P s z := by
  cases hz : s z <;> simp [upOf, hz, h.coorient.flip]

include hG

/-- Across a glued region along the rim the sheet above stays in its face. -/
private theorem faceSetoid_above_glue {z q : Point P.count} (hz : A z) (hk : C.kind z.1 = .glued)
    (hg : A (P.gluePoint z)) (hsq : s q = true)
    (hq : P.gapBefore q = z.place) :
    P.gapBefore (P.flipPoint (P.gluePoint q)) = (P.flipPoint (P.gluePoint z)).place ∧
      h.opened.faceSetoid (cutEquiv P (.beside q))
        (cutEquiv P (.beside (P.flipPoint (P.gluePoint q)))) := by
  obtain ⟨e₁, e₂⟩ := P.gapBefore_eq_iff.1 hq
  change q.1 = z.1 at e₁
  simp only [Point.place, Fin.val_succ] at e₂
  have hkq : C.kind q.1 = .glued := e₁ ▸ hk
  have hcnt : P.count q.1 = P.count z.1 := congrArg P.count e₁
  have hgap : P.gapBefore (P.flipPoint (P.gluePoint q)) =
      (P.flipPoint (P.gluePoint z)).place := by
    refine P.gapBefore_eq_iff.2 ⟨by simp [Point.place, e₁], ?_⟩
    have := z.2.2
    simp only [Point.place, Fin.val_succ, val_flipPoint, P.val_gluePoint hkq, P.val_gluePoint hk,
      fst_gluePoint, P.count_glue]
    omega
  refine ⟨hgap, ?_⟩
  have hkarc : C.kind (P.arc q).1 = .glued := (P.kind_arc q).trans hkq
  -- neither side of the sheet is in a quad or glued to one
  have hW : cutEquiv P (.along q) ∉ P.rimRegions s A := by
    intro hm
    rcases mem_rimRegions.1 hm with hm | hm
    · obtain ⟨p, hp, hd, b, -, hgb, e | e | e | e⟩ := h.exists_quad_cases hm <;> cases e
      · rw [hsq] at hd
        cases hd
      · rw [hq, upperGap_of_up (by rw [h.coorient.arc, hd]; rfl)] at hgb
        exact (h.isFrontier_arc hp).2 (place_injective hgb ▸ hg)
    · rw [cutGlue, if_pos hkq] at hm
      obtain ⟨p, hp, hd, b, -, hgb, e | e | e | e⟩ := h.exists_quad_cases hm
      · have := congrArg s (CutDart.along.inj e)
        rw [h.coorient.glue _ hkarc, h.coorient.arc, hsq, hd] at this
        cases this
      · cases e
      · obtain ⟨b', -, hb', -, -, hnext, -⟩ := h.cutNext_quad hp hd
        obtain rfl : b' = b := eq_of_gapBefore_eq (hb'.trans hgb.symm)
        obtain rfl := CutDart.along.inj e
        have hp' : p = P.gluePoint z := by
          have e' := CutDart.seg.inj hnext
          rw [P.arc_gluePoint, P.arc_arc, upperGap_of_down hd] at e'
          obtain ⟨f₁, f₂⟩ := P.gapBefore_eq_iff.1 e'.symm
          simp only [Point.place, Fin.val_succ, P.val_gluePoint hkq, fst_gluePoint] at f₁ f₂
          refine Point.ext_val (by simpa [e₁] using f₁) ?_
          have := z.2.2
          rw [P.val_gluePoint hk]
          omega
        exact hp.2 (by rwa [hp', P.gluePoint_gluePoint])
      · cases e
  have hbW : cutEquiv P (.beside q) ∉ P.rimRegions s A :=
    h.isUngluable_rimRegions.not_mem (by simp [cutKind])
  have hlake : ∀ r, h.opened.kind (cutEquiv P (.beside r)) = .lake := fun r => by
    rw [kind_unglue_of_not_mem _ (h.isUngluable_rimRegions.not_mem (by simp [cutKind])), cut_kind]
    rfl
  have hmark : h.opened.mark (cutEquiv P (.beside q)) = false := by
    rw [Bool.eq_false_iff, ne_eq, mark_unglue,
      h.isUngluable_rimRegions.isUnglueMarked_iff (hG.steady.cut P), cut_flip, cut_mark]
    rintro (e | e | e)
    · simp [cutMark, hkq] at e
    · exact hbW e.1
    · exact hW e.1
  have hcirc : circleSetoid h.opened.flip h.opened.glue (cutEquiv P (.beside q))
      (cutEquiv P (.beside (P.gluePoint (P.arc q)))) := by
    refine Setoid.trans' _ (circleSetoid_left _ _ _) (Setoid.trans' _ (circleSetoid_right _ _ _)
      (Relation.EqvGen.rel _ _ (Or.inl ?_)))
    show _ = (C.cut P).flip (((C.cut P).unglue h.isUngluable_rimRegions).glue
      ((C.cut P).flip (cutEquiv P (.beside q))))
    rw [cut_flip]
    show _ = (C.cut P).flip (((C.cut P).unglue _).glue (cutEquiv P (.along q)))
    rw [glue_unglue, if_neg hW, cut_glue, cutGlue, if_pos hkq, cut_flip]
    rfl
  have hnext : h.opened.next (cutEquiv P (.beside (P.flipPoint (P.gluePoint q)))) =
      cutEquiv P (.beside (P.gluePoint (P.arc q))) := by
    refine (cut_next P _).trans ?_
    rw [cutNext, P.flipPoint_flipPoint, P.arc_gluePoint]
  refine Setoid.trans' _ ?_ (Setoid.symm' _ (hnext ▸ faceSetoid_next (hlake _)))
  rcases eq_or_eq_boundaryMate (C := h.opened) (by rw [hlake]; decide) (by rw [hlake]; decide)
    hcirc with e | e
  · rw [e]
    exact Setoid.refl' _ _
  · rw [e]
    exact faceSetoid_boundaryMate (hlake _) (e ▸ hlake _) hmark

/-- **The far edges of the quads lie in one face.** -/
theorem faceSetoid_farEdge {u v : P.CutDart} (hu : P.IsFarEdge s A u) (hv : P.IsFarEdge s A v) :
    h.opened.faceSetoid (cutEquiv P u) (cutEquiv P v) := by
  obtain ⟨a, qa, ha, hsa, hqa, rfl⟩ := hu
  obtain ⟨c, qc, hc, hsc, hqc, rfl⟩ := hv
  let T : Point P.count → Prop := fun z => P.IsRim A z ∧ ∃ q, s q = true ∧
    P.gapBefore q = (upOf P s z).place ∧
    h.opened.faceSetoid (cutEquiv P (.beside qa)) (cutEquiv P (.beside q))
  have hflip : ∀ z, T z ↔ T (P.flipPoint z) := fun z => by
    simp only [T, h.upOf_flipPoint, isRim_congr (circleSetoid_left P.flipPoint P.gluePoint z)]
  have hlake : ∀ r, h.opened.kind (cutEquiv P (.beside r)) = .lake := fun r => by
    rw [kind_unglue_of_not_mem _ (h.isUngluable_rimRegions.not_mem (by simp [cutKind])), cut_kind]
    rfl
  -- the two ends of a frontier side
  have hside : ∀ p, P.IsFrontier A p → s p = false → (T p ↔ T (P.arc p)) := by
    intro p hp hd
    have hup : s (P.arc p) = true := by rw [h.coorient.arc, hd]; rfl
    obtain ⟨q, hsq, hq, -, -, e₃, -⟩ := h.cutNext_quad hp hd
    rw [upperGap_of_up hup] at hq
    have hq' : P.gapBefore (P.flipPoint (P.arc q)) = (P.flipPoint p).place := by
      have e := CutDart.seg.inj e₃
      rw [upperGap_of_down hd] at e
      obtain ⟨f₁, f₂⟩ := P.gapBefore_eq_iff.1 e.symm
      refine P.gapBefore_eq_iff.2 ⟨by simpa [Point.place] using congrArg C.flip f₁.symm, ?_⟩
      have hcnt : P.count (P.arc q).1 = P.count p.1 := congrArg P.count f₁.symm
      have := p.2.2
      simp only [Point.place, Fin.val_succ, val_flipPoint] at f₂ ⊢
      omega
    have hface : h.opened.faceSetoid (cutEquiv P (.beside (P.flipPoint (P.arc q))))
        (cutEquiv P (.beside q)) := by
      have e : h.opened.next (cutEquiv P (.beside (P.flipPoint (P.arc q)))) =
          cutEquiv P (.beside q) := by
        refine (cut_next P _).trans ?_
        rw [cutNext, P.flipPoint_flipPoint, P.arc_arc]
      exact e ▸ faceSetoid_next (hlake _)
    have e₁ : upOf P s p = P.flipPoint p := by simp [upOf, hd]
    have e₂ : upOf P s (P.arc p) = P.arc p := by simp [upOf, hup]
    simp only [T, e₁, e₂]
    constructor
    · rintro ⟨-, r, -, hr, hf⟩
      obtain rfl := eq_of_gapBefore_eq (hr.trans hq'.symm)
      exact ⟨(h.isFrontier_arc hp).isRim, q, hsq, hq, Setoid.trans' _ hf hface⟩
    · rintro ⟨-, r, -, hr, hf⟩
      obtain rfl := eq_of_gapBefore_eq (hr.trans hq.symm)
      refine ⟨hp.isRim, P.flipPoint (P.arc r), ?_, hq', Setoid.trans' _ hf (Setoid.symm' _ hface)⟩
      rw [h.coorient.flip, h.coorient.arc, hsq]
      rfl
  -- across a side inside the disc
  have hglue : ∀ z, A z → A (P.gluePoint z) → C.kind z.1 = .glued → T z → T (P.gluePoint z) := by
    rintro z hz hg hk ⟨hr, q, hsq, hq, hf⟩
    refine ⟨(isRim_congr (circleSetoid_right _ _ z)).1 hr, ?_⟩
    cases hs : s z
    · have e₁ : upOf P s z = P.flipPoint z := by simp [upOf, hs]
      have hs' : s (P.gluePoint z) = true := by rw [h.coorient.glue _ hk, hs]; rfl
      have e₂ : upOf P s (P.gluePoint z) = P.gluePoint z := by simp [upOf, hs']
      rw [e₁] at hq
      obtain ⟨r, hsr, hr', -⟩ := h.exists_above_up
        ((isRim_congr (circleSetoid_right _ _ z)).1 hr) hs'
      refine ⟨r, hsr, e₂.symm ▸ hr', Setoid.trans' _ hf ?_⟩
      obtain ⟨hgap, hface⟩ := h.faceSetoid_above_glue hG hg (by rw [fst_gluePoint, C.kind_glue, hk])
        (by rwa [P.gluePoint_gluePoint]) hsr hr'
      rw [P.gluePoint_gluePoint] at hgap
      exact eq_of_gapBefore_eq (hgap.trans hq.symm) ▸ Setoid.symm' _ hface
    · have e₁ : upOf P s z = z := by simp [upOf, hs]
      have hs' : s (P.gluePoint z) = false := by rw [h.coorient.glue _ hk, hs]; rfl
      have e₂ : upOf P s (P.gluePoint z) = P.flipPoint (P.gluePoint z) := by simp [upOf, hs']
      rw [e₁] at hq
      obtain ⟨hgap, hface⟩ := h.faceSetoid_above_glue hG hz hk hg hsq hq
      refine ⟨_, ?_, e₂.symm ▸ hgap, Setoid.trans' _ hf hface⟩
      rw [h.coorient.flip, h.coorient.glue _ (by rw [(P.gapBefore_eq_iff.1 hq).1]; exact hk), hsq]
      rfl
  have key : ∀ x y, Relation.EqvGen (P.IsRimStep A fun q => A q ∧ A (P.gluePoint q)) x y →
      (T x ↔ T y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨hx, -, rfl | ⟨hI, rfl⟩ | ⟨hI, hk, rfl⟩⟩ := hxy
      · exact hflip x
      · have hf : P.IsFrontier A x := ⟨hx, fun e => hI ⟨hx, e⟩⟩
        cases hs : s x
        · exact hside x hf hs
        · have := hside _ (h.isFrontier_arc hf) (by rw [h.coorient.arc, hs]; rfl)
          rw [P.arc_arc] at this
          exact this.symm
      · exact ⟨hglue x hI.1 hI.2 hk, fun e => P.gluePoint_gluePoint x ▸ hglue _ hI.2
          (by rw [P.gluePoint_gluePoint]; exact hI.1) (by rw [fst_gluePoint, C.kind_glue, hk]) e⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hupA : upOf P s a = a := by simp [upOf, hsa]
  have hupC : upOf P s c = c := by simp [upOf, hsc]
  have hsqa : s qa = true := by
    obtain ⟨r, hr, e, -⟩ := h.exists_above_up ha.isRim hsa
    exact eq_of_gapBefore_eq (hqa.trans e.symm) ▸ hr
  obtain ⟨-, q, -, hq, hf⟩ := (key a c (h.disc.isCutBandDisc.eqvGen_rimStep
    ⟨ha.1, fun e => ha.2 e.2⟩ ⟨hc.1, fun e => hc.2 e.2⟩)).1
      ⟨ha.isRim, qa, hsqa, by rw [hupA]; exact hqa, Setoid.refl' _ _⟩
  rw [hupC] at hq
  rwa [eq_of_gapBefore_eq (hqc.trans hq.symm)]

omit hG in
/-- The lake side over an arc of the disc reaches the segment rising at either end. -/
private theorem faceSetoid_along_riseDart {x : Point P.count} (hk : C.kind x.1 = .lake) :
    h.opened.faceSetoid (cutEquiv P (.along (downOf P s x))) (P.riseDart s x) := by
  have hlake : ∀ {w : P.CutDart}, P.cutKind w = .lake →
      h.opened.kind (cutEquiv P w) = .lake := fun {w} hw => by
    rw [kind_unglue_of_not_mem _ (h.isUngluable_rimRegions.not_mem (by simp [hw])), cut_kind, hw]
  cases hs : s x
  · rw [show downOf P s x = x by simp [downOf, hs]]
    refine Setoid.symm' _ ?_
    have e : h.opened.next (P.riseDart s x) = cutEquiv P (.along x) := by
      refine (cut_next P _).trans ?_
      rw [upperGap_of_down hs, P.cutNext_seg_eq_along rfl rfl]
    exact e ▸ faceSetoid_next (hlake ((kind_upperGap x).trans hk))
  · rw [show downOf P s x = P.arc x by simp [downOf, hs]]
    have e : h.opened.next (cutEquiv P (.along (P.arc x))) = P.riseDart s x := by
      refine (cut_next P _).trans ?_
      rw [riseDart, upperGap_of_up hs, cutNext, P.arc_arc]
    exact e ▸ faceSetoid_next (hlake ((P.kind_arc x).trans hk))

/-- Along a lake step the lake sides stay in their face. -/
private theorem faceSetoid_of_lakeStep {x y : Point P.count} (hxy : P.IsLakeStep A x y) :
    h.opened.faceSetoid (cutEquiv P (.along (downOf P s x)))
      (cutEquiv P (.along (downOf P s y))) := by
  obtain ⟨hx, hy, hkx, hky, rfl | ⟨hc, hr, hm⟩⟩ := hxy
  · have : downOf P s (P.arc x) = downOf P s x := by
      cases hs : s x <;> simp [downOf, hs, h.coorient.arc, P.arc_arc]
    rw [this]
    exact Setoid.refl' _ _
  · by_cases hne : y = x
    · rw [hne]
      exact Setoid.refl' _ _
    have hi := (isInner_or_isRim hx).resolve_right hr
    have hcorner := rimCorner_of_isInner hi hc
    have hex : P.IsCornerEnd A x := ⟨hx, Or.inl hkx⟩
    have hey : P.IsCornerEnd A y := ⟨hy, Or.inl hky⟩
    have hmate := h.boundaryMate_seg_upperGap hex hey hcorner hne
    have hmark : h.opened.mark (P.riseDart s x) = false := by
      rw [Bool.eq_false_iff, ne_eq]
      intro e
      rcases (h.mark_seg_upperGap hG hx).1 e with e | ⟨e, -⟩ | ⟨e, -⟩
      · simp [hm] at e
      · exact hr e.isRim
      · exact hr ((isRim_congr (circleSetoid_left _ _ x)).2 e.isRim)
    have hk' : ∀ z, C.kind z.1 = .lake → h.opened.kind (P.riseDart s z) = .lake := fun z hz => by
      rw [kind_unglue_of_not_mem _ (h.isUngluable_rimRegions.not_mem
        (by simp [riseDart, cutKind, kind_upperGap, hz])), kind_riseDart, hz]
    obtain ⟨y', -, -, -, hsy', -, huniq⟩ := h.exists_cornerMate hex
    have hsy : s y = !s x := (huniq y hey hcorner).resolve_left hne ▸ hsy'
    have hcross := faceSetoid_boundaryMate (hk' x hkx)
      (hmate.symm ▸ hk' y hky : h.opened.kind (h.opened.boundaryMate _) = .lake) hmark
    rw [show h.opened.boundaryMate (P.riseDart s x) = P.riseDart s y from hmate] at hcross
    refine Setoid.trans' _ (h.faceSetoid_along_riseDart hkx)
      (Setoid.trans' _ hcross (Setoid.symm' _ (h.faceSetoid_along_riseDart hky)))

/-- The lake sides joined by lake steps lie in one face. -/
private theorem faceSetoid_of_eqvGen {x y : Point P.count}
    (hxy : Relation.EqvGen (P.IsLakeStep A) x y) :
    h.opened.faceSetoid (cutEquiv P (.along (downOf P s x)))
      (cutEquiv P (.along (downOf P s y))) := by
  induction hxy with
  | rel x y e => exact h.faceSetoid_of_lakeStep hG e
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- **Each lake side over the disc is in the face of a side of the chain's end.** -/
theorem exists_side_faceSetoid {p : Point P.count} (hA : A p) (hk : C.kind p.1 = .lake)
    (hd : s p = false) :
    ∃ x, A x ∧ C.kind x.1 = .lake ∧ P.IsRim A x ∧
      h.opened.faceSetoid (cutEquiv P (.along p)) (P.riseDart s x) := by
  obtain ⟨x, hx, hkx, hr, e⟩ := exists_rim_of_lake h.disc.arc h.disc.flip h.disc.connected
    h.disc.exists_frontier h.disc.openEuler_eq h.disc.crossings_le hA hk
  have e' := h.faceSetoid_of_eqvGen hG e
  rw [show downOf P s p = p by simp [downOf, hd]] at e'
  exact ⟨x, hx, hkx, hr, Setoid.trans' _ e' (h.faceSetoid_along_riseDart hkx)⟩

/-- **Without marks inside the sides at the two ends are one face.** -/
theorem faceSetoid_sides (h0 : P.innerMarks A = 0) {x y : Point P.count} (hx : A x)
    (hkx : C.kind x.1 = .lake) (hxr : P.IsRim A x) (hy : A y) (hky : C.kind y.1 = .lake)
    (hyr : P.IsRim A y) :
    h.opened.faceSetoid (P.riseDart s x) (P.riseDart s y) :=
  Setoid.trans' _ (Setoid.symm' _ (h.faceSetoid_along_riseDart hkx))
    (Setoid.trans' _ (h.faceSetoid_of_eqvGen hG (eqvGen_lakeStep_of_innerMarks_eq_zero h.disc.arc
      h.disc.crossings_le h0 hx hkx hxr hy hky hyr))
      (h.faceSetoid_along_riseDart hky))

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
