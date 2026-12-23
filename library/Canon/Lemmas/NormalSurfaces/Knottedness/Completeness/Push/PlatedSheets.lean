/-
The two sheets at the ends of the product part of a plated cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.NodeHeights
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.PlateJoins
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetLabels
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetedEnds

/-!
# Sheets at the ends of the product part of a plated cut

When a cut along a cooriented surface is plated, the new lakes on one side of the surface and the
ends of plates at them make one sheet.  These are the sheets in which the verticals of the kept
product part and of the plates at it end, as soon as the kept parallel gaps are coherent and each
receiving region has an arc at an end.

## Main definitions

* `Pattern.endLabel`, `Pattern.plateLabel`: the side of the surface at the vertices of plates.
* `Pattern.InSheet`: the lakes of one sheet.

## Main results

* `Pattern.exists_along_of_side`: receiving regions with arcs, from the groups.
* `Pattern.plateLabel_iff_of_vertexSetoid`: the side belongs to the vertices of the plated cut.
* `Pattern.IsCoorientation.exists_isSheetedEnds_plated`: the sheets.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

/-- The edge of a receiving region at one end of its plate, `true` for the far one. -/
noncomputable def endEdge (f : Bool) (d : Fin (C.cut P).size) : Fin (C.cut P).size :=
  if f then (C.cut P).next ((C.cut P).next d) else d

/-- An end of a plate is at one side of the surface: so is a receiving region there. -/
def endLabel (t : Point P.count → Bool) (D : (C.cut P).PlateData) (i : Fin D.sides) (f b : Bool) :
    Prop :=
  ∃ k d, D.succ.SameCycle i k ∧ D.side k = some d ∧
    sideLabel t ((cutEquiv P).symm (endEdge f d)) = some b

/-- The side of the surface at the tail of a dart of the plated cut. -/
def plateLabel (t : Point P.count → Bool) (D : (C.cut P).PlateData) : D.PlateDart → Bool → Prop
  | .old d, b => sideLabel t ((cutEquiv P).symm d.1) = some b
  | .side (i, j), b => endLabel t D i ((![false, true, true, false] : Fin 4 → Bool) j) b
  | .cover i f, b => endLabel t D i f b

/-- The lakes of a sheet: the new lakes on one side and the ends of plates at that side. -/
def InSheet (t : Point P.count → Bool) (D : (C.cut P).PlateData) : D.PlateDart → Bool → Prop
  | .old d, b => ∃ q, cutEquiv P (.beside q) = d.1 ∧ t q = b
  | .side _, _ => False
  | .cover i f, b => endLabel t D i f b

variable {t : Point P.count → Bool} {D : (C.cut P).PlateData}

/-- A lake of a sheet starts at its side. -/
theorem plateLabel_of_inSheet {u : D.PlateDart} {b : Bool} (h : InSheet t D u b) :
    plateLabel t D u b := by
  rcases u with d | x | ⟨i, f⟩
  · obtain ⟨q, hq, rfl⟩ := h
    show sideLabel t ((cutEquiv P).symm d.1) = _
    rw [← hq, symm_apply_apply]
    rfl
  · exact h.elim
  · exact h

/-- An end of a plate has one side all round. -/
theorem endLabel_congr {i k : Fin D.sides} (h : D.succ.SameCycle i k) (f b : Bool) :
    endLabel t D i f b ↔ endLabel t D k f b :=
  ⟨fun ⟨l, d, hl, hd⟩ => ⟨l, d, h.symm.trans hl, hd⟩, fun ⟨l, d, hl, hd⟩ => ⟨l, d, h.trans hl, hd⟩⟩

variable {rs : List (C.cut P).CapRecord} (ht : P.IsCoorientation t)
  (hrs : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) rs)
  (hD : D.IsPlateOf ((C.cut P).keptDarts rs) ((C.cut P).receivedPlates rs))
  (harc : ∀ i e, D.side i = some e → ∃ q, cutEquiv P (.along q) = e ∨
    cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next e))

include ht harc in
/-- The edge of a receiving region at an end of its plate: as an even edge it has one side at both
ends, is an arc where it has a side, and is followed by no arc. -/
theorem sideLabel_endEdge {i : Fin D.sides} {d : Fin (C.cut P).size} (hd : D.side i = some d)
    (f : Bool) :
    sideLabel t ((cutEquiv P).symm ((C.cut P).next (endEdge f d))) =
        sideLabel t ((cutEquiv P).symm (endEdge f d)) ∧
      (∀ b, sideLabel t ((cutEquiv P).symm (endEdge f d)) = some b →
        ∃ r, cutEquiv P (.along r) = endEdge f d ∧ t r = b) ∧
      ∀ r, cutEquiv P (.along r) ≠ (C.cut P).next (endEdge f d) := by
  have hrim := D.rim i d hd
  obtain ⟨q, hq⟩ := harc i d hd
  cases f
  · exact sideLabel_rim ht hrim ⟨q, hq⟩
  · refine sideLabel_rim ht (c := (C.cut P).next ((C.cut P).next d)) (by rw [hrim]) ⟨q, ?_⟩
    rw [hrim]
    exact hq.symm

include ht hrs hD harc in
/-- The side of an end of a plate is that of every receiving region there. -/
theorem endLabel_iff {i : Fin D.sides} {d : Fin (C.cut P).size} (hd : D.side i = some d)
    (f b : Bool) :
    endLabel t D i f b ↔ sideLabel t ((cutEquiv P).symm (endEdge f d)) = some b := by
  refine ⟨fun ⟨k, e, hik, he, hb⟩ => ?_, fun hb => ⟨i, d, .refl _ _, hd, hb⟩⟩
  have h := hD.apply_eq_of_sameCycle
    (fun j => (D.side j).map fun x => sideLabel t ((cutEquiv P).symm (endEdge f x)))
    (fun j x y hx hy => ?_) hik hd he
  · simp only [hd, he, Option.map_some, Option.some.injEq] at h
    rw [h, hb]
  · obtain ⟨hn, hf⟩ := hD.vertexSetoid_join hrs hx hy
    simp only [hx, hy, Option.map_some, Option.some.injEq]
    cases f
    · rw [← (sideLabel_endEdge ht harc hx false).1]
      exact sideLabel_eq_of_vertexSetoid ht hn
    · rw [← (sideLabel_endEdge ht harc hy true).1]
      exact sideLabel_eq_of_vertexSetoid ht hf

include ht hrs hD harc in
/-- A dart of the plated cut starts at one side at most. -/
theorem plateLabel_unique {u : D.PlateDart} {b b' : Bool} (h : plateLabel t D u b)
    (h' : plateLabel t D u b') : b = b' := by
  have key : ∀ i f, endLabel t D i f b → endLabel t D i f b' → b = b' := by
    rintro i f ⟨k, d, hik, hd, hb⟩ hb'
    have := (endLabel_iff ht hrs hD harc hd f b').1 ((endLabel_congr hik f b').1 hb')
    exact Option.some.inj (hb.symm.trans this)
  rcases u with d | ⟨i, j⟩ | ⟨i, f⟩
  · exact Option.some.inj ((h : _ = some b).symm.trans h')
  · exact key _ _ h h'
  · exact key _ _ h h'

include ht in
/-- The side is kept round the tail of a dart of the plated cut. -/
theorem plateLabel_rot (u : D.PlateDart) (b : Bool) :
    plateLabel t D (D.plateNext (D.plateFlip u)) b ↔ plateLabel t D u b := by
  have hs : ∀ i, D.succ.SameCycle (D.succ i) i := fun i => Perm.sameCycle_apply_left.2 (.refl _ _)
  have hp : ∀ i, D.succ.SameCycle (D.succ.symm i) i := fun i =>
    Perm.sameCycle_symm_apply_left.2 (.refl _ _)
  rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, _ | _⟩
  · show sideLabel t ((cutEquiv P).symm ((C.cut P).next ((C.cut P).flip d))) = _ ↔
      sideLabel t ((cutEquiv P).symm d) = _
    rw [next_flip, sideLabel_eq_of_vertexSetoid ht (c := d) (d := (C.cut P).rot d)
      (Relation.EqvGen.rel _ _ (Or.inl rfl))]
  · fin_cases j
    · exact endLabel_congr (hs i) false b
    · exact endLabel_congr (hs i) true b
    · exact endLabel_congr (hp i) true b
    · exact endLabel_congr (hp i) false b
  · exact Iff.rfl
  · exact Iff.rfl

include ht hrs hD harc in
/-- The side is kept across a glued region of the plated cut. -/
theorem plateLabel_glue {u : D.PlateDart} (hu : D.plateKind u = .glued) (b : Bool) :
    plateLabel t D (D.plateNext (D.plateGlue u)) b ↔ plateLabel t D u b := by
  rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, f⟩
  · by_cases hx : ∃ x, D.IsCorner x d
    · obtain ⟨⟨i, j⟩, hx⟩ := hx
      rw [D.plateGlue_corner hx]
      obtain ⟨e, he, rfl⟩ := hx
      obtain ⟨h₀, -⟩ := sideLabel_endEdge ht harc he false
      obtain ⟨h₂, -⟩ := sideLabel_endEdge ht harc he true
      have hi := endLabel_iff ht hrs hD harc he
      fin_cases j
      · exact hi false b
      · exact (hi false b).trans (iff_of_eq (congrArg (fun o => o = some b) h₀.symm))
      · exact hi true b
      · exact (hi true b).trans (iff_of_eq (congrArg (fun o => o = some b) h₂.symm))
    · rw [D.plateGlue_old hd hx]
      show sideLabel t ((cutEquiv P).symm ((C.cut P).next ((C.cut P).glue d))) = _ ↔
        sideLabel t ((cutEquiv P).symm d) = _
      rw [sideLabel_eq_of_vertexSetoid ht (c := d) (d := (C.cut P).next ((C.cut P).glue d))
        (Relation.EqvGen.rel _ _ (Or.inr ⟨hu, rfl⟩))]
  · obtain ⟨e, he⟩ : ∃ e, D.side i = some e := by
      refine Option.isSome_iff_exists.1 ?_
      simp only [PlateData.plateKind] at hu
      split_ifs at hu with hs
      exact hs
    obtain ⟨h₀, -⟩ := sideLabel_endEdge ht harc he false
    obtain ⟨h₂, -⟩ := sideLabel_endEdge ht harc he true
    have hi := endLabel_iff ht hrs hD harc he
    rw [D.plateGlue_side (x := (i, j)) ⟨e, he, rfl⟩]
    fin_cases j
    · exact (iff_of_eq (congrArg (fun o => o = some b) h₀)).trans (hi false b).symm
    · exact (hi true b).symm
    · exact (iff_of_eq (congrArg (fun o => o = some b) h₂)).trans (hi true b).symm
    · refine Iff.trans ?_ (hi false b).symm
      show sideLabel t ((cutEquiv P).symm ((C.cut P).next ((C.cut P).next ((C.cut P).next
        ((C.cut P).next e))))) = _ ↔ _
      rw [D.rim i e he]
      exact Iff.rfl
  · cases hu

include ht hrs hD harc in
/-- **The side of the surface belongs to the vertices of the plated cut.** -/
theorem plateLabel_iff_of_vertexSetoid {x y : Fin ((C.cut P).plated D).size}
    (h : ((C.cut P).plated D).vertexSetoid x y) (b : Bool) :
    plateLabel t D (D.dartNumber.symm x) b ↔ plateLabel t D (D.dartNumber.symm y) b := by
  induction h with
  | rel x y h =>
    obtain ⟨u, rfl⟩ := D.dartNumber.surjective x
    rcases h with rfl | ⟨hk, rfl⟩
    · rw [PlateData.plated_rot_apply, symm_apply_apply, symm_apply_apply]
      exact (plateLabel_rot ht u b).symm
    · rw [PlateData.plated_kind_apply] at hk
      rw [PlateData.plated_glue_apply, PlateData.plated_next_apply, symm_apply_apply,
        symm_apply_apply]
      exact (plateLabel_glue ht hrs hD harc hk b).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A lake of a sheet is a lake. -/
theorem plateKind_of_inSheet {u : D.PlateDart} {b : Bool} (h : InSheet t D u b) :
    D.plateKind u = .lake := by
  rcases u with d | x | ⟨i, f⟩
  · obtain ⟨q, hq, -⟩ := h
    show (C.cut P).kind d.1 = _
    rw [← hq, cut_kind]
    rfl
  · exact h.elim
  · rfl

include ht in
/-- A sheet holds whole lakes. -/
theorem inSheet_plateNext {u : D.PlateDart} {b : Bool} (h : InSheet t D u b) :
    InSheet t D (D.plateNext u) b := by
  rcases u with d | x | ⟨i, _ | _⟩
  · obtain ⟨q, hq, rfl⟩ := h
    refine ⟨P.arc (P.flipPoint q), ?_, by rw [ht.arc, ht.flip, Bool.not_not]⟩
    show _ = (C.cut P).next d.1
    rw [← hq, cut_next]
    rfl
  · exact h.elim
  · exact (endLabel_congr (Perm.sameCycle_apply_left.2 (.refl _ _)) false b).2 h
  · exact (endLabel_congr (Perm.sameCycle_symm_apply_left.2 (.refl _ _)) true b).2 h

include ht hrs hD harc in
/-- **A sheet is bounded by marked seams.** -/
theorem exists_mate_of_inSheet {u : D.PlateDart} {b : Bool} (h : InSheet t D u b)
    (hm : D.plateMark u = false) : ∃ w, InSheet t D w b ∧ w ≠ u ∧
      circleSetoid ((C.cut P).plated D).flip ((C.cut P).plated D).glue (D.dartNumber u)
        (D.dartNumber w) := by
  have path : ∀ u v w : D.PlateDart, D.plateFlip u = v → D.plateFlip (D.plateGlue v) = w →
      circleSetoid ((C.cut P).plated D).flip ((C.cut P).plated D).glue (D.dartNumber u)
        (D.dartNumber w) := by
    rintro u _ _ rfl rfl
    rw [← PlateData.plated_flip_apply, ← PlateData.plated_glue_apply,
      ← PlateData.plated_flip_apply]
    exact Setoid.trans' _ (circleSetoid_left _ _ _)
      (Setoid.trans' _ (circleSetoid_right _ _ _) (circleSetoid_left _ _ _))
  rcases u with ⟨d, hd⟩ | x | ⟨k, f⟩
  · obtain ⟨q, hq, rfl⟩ := h
    subst hq
    have hkq : C.kind q.1 = .glued := by
      cases hk : C.kind q.1 with
      | glued => rfl
      | lake =>
        simp [PlateData.plateMark, cutMark, hk] at hm
      | cap => exact absurd q.2.2 (by simp [P.count_eq_zero_of_cap _ hk])
    have hflip : (C.cut P).flip (cutEquiv P (.beside q)) = cutEquiv P (.along q) := cut_flip P _
    have ha : cutEquiv P (.along q) ∈ D.kept := hflip ▸ D.flip_mem _ hd
    have hold : D.plateFlip (.old ⟨_, hd⟩) = .old ⟨_, ha⟩ :=
      congrArg PlateData.PlateDart.old (Subtype.ext hflip)
    by_cases hx : ∃ x, D.IsCorner x (cutEquiv P (.along q))
    · obtain ⟨⟨i, j⟩, hx⟩ := hx
      have hglue := D.plateGlue_corner hx
      obtain ⟨e, he, hec⟩ := hx
      obtain ⟨h₀, -, hn₀⟩ := sideLabel_endEdge ht harc he false
      obtain ⟨h₂, -, hn₂⟩ := sideLabel_endEdge ht harc he true
      fin_cases j
      · refine ⟨.cover i false, (endLabel_iff ht hrs hD harc he false (t q)).2 ?_, by simp,
          path _ _ _ hold (by rw [hglue]; rfl)⟩
        show sideLabel t ((cutEquiv P).symm e) = _
        rw [show e = _ from hec, symm_apply_apply]
        rfl
      · exact absurd hec.symm (hn₀ q)
      · refine ⟨.cover i true, (endLabel_iff ht hrs hD harc he true (t q)).2 ?_, by simp,
          path _ _ _ hold (by rw [hglue]; rfl)⟩
        show sideLabel t ((cutEquiv P).symm ((C.cut P).next ((C.cut P).next e))) = _
        rw [show (C.cut P).next ((C.cut P).next e) = _ from hec, symm_apply_apply]
        rfl
      · exact absurd hec.symm (hn₂ q)
    · set r := P.gluePoint (P.arc q) with hr
      have hg : (C.cut P).glue (cutEquiv P (.along q)) = cutEquiv P (.along r) := by
        rw [cut_glue, cutGlue, if_pos hkq]
      have hg' : cutEquiv P (.along r) ∈ D.kept := hg ▸ D.glue_mem _ ha fun i e j he hc =>
        hx ⟨(i, j), e, he, hc⟩
      have hw : cutEquiv P (.beside r) ∈ D.kept :=
        (show (C.cut P).flip (cutEquiv P (.along r)) = cutEquiv P (.beside r) from
          cut_flip P _) ▸ D.flip_mem _ hg'
      refine ⟨.old ⟨_, hw⟩, ⟨r, rfl, ?_⟩, fun e => ?_, path _ _ _ hold ?_⟩
      · rw [hr, ht.glue _ ((P.kind_arc q).trans hkq), ht.arc, Bool.not_not]
      · have e' : r = q := CutDart.beside.inj ((cutEquiv P).injective
          (congrArg Subtype.val (PlateData.PlateDart.old.inj e)))
        refine C.glue_not_sameCycle q.1 hkq ?_
        have hfst : (P.arc q).1 = C.glue q.1 := by
          conv_rhs => rw [← e', hr, fst_gluePoint, C.glue_glue]
        exact hfst ▸ P.sameRegion_arc q
      · rw [D.plateGlue_old ha hx]
        refine congrArg PlateData.PlateDart.old (Subtype.ext ?_)
        show (C.cut P).flip ((C.cut P).glue (cutEquiv P (.along q))) = _
        rw [hg, cut_flip]
        rfl
  · exact h.elim
  · obtain ⟨e, he⟩ : ∃ e, D.side k = some e := by
      simpa [PlateData.plateMark, Option.isSome_iff_exists] using hm
    obtain ⟨q, hq, hqb⟩ := (sideLabel_endEdge ht harc he f).2.1 b
      ((endLabel_iff ht hrs hD harc he f b).1 h)
    have hflip : (C.cut P).flip (endEdge f e) = cutEquiv P (.beside q) := by
      rw [← hq]
      exact cut_flip P _
    have finish : ∀ j : Fin 4, D.plateFlip (.cover k f) = .side (k, j) →
        D.IsCorner (k, j) (endEdge f e) → ∃ w, InSheet t D w b ∧ w ≠ .cover k f ∧
          circleSetoid ((C.cut P).plated D).flip ((C.cut P).plated D).glue
            (D.dartNumber (.cover k f)) (D.dartNumber w) := by
      intro j hj hc
      refine ⟨.old ⟨_, D.flip_mem _ hc.mem⟩, ⟨q, hflip.symm, hqb⟩, by simp, path _ _ _ hj ?_⟩
      rw [D.plateGlue_side hc]
      rfl
    cases f
    · exact finish 0 rfl ⟨e, he, rfl⟩
    · exact finish 2 rfl ⟨e, he, rfl⟩

omit t in
/-- Groups with an arc at an end of each region of their chains give such receiving regions. -/
theorem exists_along_of_side {kept : Finset (Fin (C.cut P).size)}
    (hD : D.IsPlateOf kept ((C.cut P).receivedPlates rs))
    (hout : ∀ r ∈ rs, ∀ o ∈ r.out, ∃ q, cutEquiv P (.along q) = o ∨
      cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next o))
    {i : Fin D.sides} {e : Fin (C.cut P).size} (he : D.side i = some e) :
    ∃ q, cutEquiv P (.along q) = e ∨
      cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next e) := by
  obtain ⟨p, hp, hep, -⟩ := hD.exists_of_sameCycle (.refl _ i) he he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hep
  have hk := D.side_glued _ _ he
  obtain ⟨-, hnn, -, -⟩ := glue_quad hk (D.rim _ _ he)
  rw [(C.cut P).glue_glue] at hnn
  have key : ∀ x q, cutEquiv P (.along q) = x → (C.cut P).kind x = .glued →
      ∃ r, cutEquiv P (.along r) = (C.cut P).glue x := by
    rintro x q rfl hx
    rw [cut_kind] at hx
    exact ⟨P.gluePoint (P.arc q),
      by rw [cut_glue, cutGlue, if_pos (show C.kind q.1 = .glued from hx)]⟩
  rw [(C.cut P).kind_glue] at hk
  obtain ⟨q, hq | hq⟩ := hout r hr o ho
  · obtain ⟨r', hr'⟩ := key _ q hq hk
    exact ⟨r', .inl hr'⟩
  · obtain ⟨r', hr'⟩ := key _ q hq ((by rw [next_apply, PatternedComplex.kind_next, next_apply,
      PatternedComplex.kind_next, hk]))
    refine ⟨r', .inr (hr'.trans ?_)⟩
    rw [← hnn, (C.cut P).glue_glue]

variable (hcoh : ∀ y, P.IsParallelGap y → cutEquiv P (.seg y) ∈ (C.cut P).keptDarts rs →
  ¬ P.IsInwardGap t y ∧ ¬ P.IsInwardGap (fun p => !t p) y)

include ht hrs hD harc hcoh in
/-- **The ends of a plate at the product part are on the two sides.** -/
theorem exists_endLabel_of_receiver {i k : Fin D.sides} (hik : D.succ.SameCycle i k)
    {d : Fin (C.cut P).size} (hd : D.side k = some d)
    (hm : d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    ∃ b, endLabel t D i false b ∧ endLabel t D i true (!b) := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  obtain ⟨c, hc⟩ : ∃ c, sideLabel t u = some c := by
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps, symm_apply_apply] at hm
    rcases u with x | r | r
    · obtain ⟨p, -, hp, -⟩ := IsParallelGap.exists_points (y := x) hm
      exact ⟨!t p, hp ▸ sideLabel_seg_place p⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨q, hq, -⟩ := (sideLabel_endEdge ht harc hd false).2.1 c
    (by show sideLabel t ((cutEquiv P).symm (cutEquiv P u)) = _; rw [symm_apply_apply, hc])
  obtain rfl : CutDart.along q = u := (cutEquiv P).injective hq
  have hK : (C.cut P).next (cutEquiv P (.along q)) ∈ (C.cut P).keptDarts rs :=
    hD.kept_eq ▸ (show D.IsCorner (k, 1) _ from ⟨_, hd, rfl⟩).mem
  obtain ⟨h₁, h₂⟩ := exists_sideLabel_of_productDarts ht hcoh hm hK
  exact ⟨t q, (endLabel_congr hik false _).2 ((endLabel_iff ht hrs hD harc hd false _).2 h₁),
    (endLabel_congr hik true _).2 ((endLabel_iff ht hrs hD harc hd true _).2 h₂)⟩

include ht hrs hD harc hcoh in
/-- **The product part of a plated cut ends in two sheets**: along a cooriented surface with
coherent kept parallel gaps and an arc at an end of each receiving region. -/
theorem IsCoorientation.exists_isSheetedEnds_plated :
    ∃ S, ((C.cut P).plated D).IsSheetedEnds
        ((D.verticals (P.bundleVerticals P.parallelGaps)
          ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
        S ∧
      (∀ b p (h : cutEquiv P (.beside p) ∈ D.kept),
        D.dartNumber (.old ⟨_, h⟩) ∈ S b ↔ t p = b) ∧
      ∀ b u, D.dartNumber u ∈ S b → InSheet t D u b := by
  classical
  refine ⟨fun b => (Finset.univ.filter fun u => InSheet t D u b).map D.dartNumber.toEmbedding,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun b p h => ?_, fun b u hu => ?_⟩
  rotate_right
  · simpa only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hu
  rotate_right
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    exact ⟨fun ⟨q, hq, hb⟩ => by
      obtain rfl : q = p := CutDart.beside.inj ((cutEquiv P).injective hq)
      exact hb, fun hb => ⟨p, rfl, hb⟩⟩
  all_goals simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  · intro b u hu
    rw [PlateData.plated_kind_apply]
    exact plateKind_of_inSheet hu
  · intro b u hu
    exact ⟨_, inSheet_plateNext ht hu, (PlateData.plated_next_apply u).symm⟩
  · intro b u hu hout
    rw [PlateData.plated_mark_apply]
    by_contra hm
    obtain ⟨w, hw, hne, hc⟩ := exists_mate_of_inSheet ht hrs hD harc hu (by simpa using hm)
    refine hout ⟨w, hw, (eq_or_eq_boundaryMate ?_ ?_ hc).resolve_left
      (D.dartNumber.injective.ne hne)⟩ <;>
      rw [PlateData.plated_kind_apply, plateKind_of_inSheet (by assumption)] <;> decide
  · intro b u hu w hw hv
    have h := (plateLabel_iff_of_vertexSetoid ht hrs hD harc hv b).1
      (by rw [symm_apply_apply]; exact plateLabel_of_inSheet hu)
    rw [symm_apply_apply] at h
    have := plateLabel_unique ht hrs hD harc h (plateLabel_of_inSheet hw)
    cases b <;> simp at this
  · intro v hu
    rcases v with ⟨z, hz⟩ | ⟨i, j⟩ | ⟨i, f⟩
    · simp only [PlateData.verticals, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨y, hy, rfl⟩ := mem_bundleVerticals.1 hu
      rw [mem_parallelGaps] at hy
      obtain ⟨p, q, hp, hq, hnext⟩ := hy.exists_points
      subst hp
      have ht' := eq_of_not_isInwardGap (hcoh _ hy (hD.kept_eq ▸ hz)) rfl hq
      have hflip : (C.cut P).flip (cutEquiv P (.seg p.place)) ∈ D.kept := D.flip_mem _ hz
      have h₁ : (C.cut P).flip ((C.cut P).next (cutEquiv P (.seg p.place))) =
          cutEquiv P (.beside q) := by
        rw [hnext, cut_flip]
        rfl
      have h₂ : (C.cut P).flip ((C.cut P).next ((C.cut P).flip (cutEquiv P (.seg p.place)))) =
          cutEquiv P (.beside (P.flipPoint p)) := by
        rw [cut_flip, cut_next, cutFlip, P.cutNext_seg_eq_along (q := P.flipPoint p)
          (by simp [Point.place]) (by
            have := p.2.2
            simp only [Point.place, Fin.val_succ, val_flipPoint]
            omega), cut_flip]
        rfl
      refine ⟨t q, ⟨.old ⟨_, D.flip_mem _ (D.next_mem hz)⟩, ⟨q, h₁.symm, rfl⟩, ?_⟩,
        .old ⟨_, D.flip_mem _ (D.next_mem hflip)⟩,
        ⟨P.flipPoint p, h₂.symm, by rw [ht.flip, ht']⟩, ?_⟩ <;>
      · simp only [PlateData.plated_next_apply, PlateData.plated_flip_apply]
        rfl
    · simp only [PlateData.verticals, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨hj, k, hik, d, hd, hm⟩ := hu
      obtain ⟨b, h₀, h₁⟩ := exists_endLabel_of_receiver ht hrs hD harc hcoh hik hd hm
      simp only [PlateData.plated_next_apply, PlateData.plated_flip_apply,
        EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
      rcases hj with rfl | rfl
      · exact ⟨b, h₀, (endLabel_congr (Perm.sameCycle_apply_left.2 (.refl _ _)) true _).2 h₁⟩
      · refine ⟨!b, h₁, ?_⟩
        rw [Bool.not_not]
        exact (endLabel_congr (Perm.sameCycle_symm_apply_left.2 (.refl _ _)) false _).2 h₀
    · simp [PlateData.verticals] at hu
  · intro v hu hk
    rcases v with ⟨z, hz⟩ | ⟨i, j⟩ | ⟨i, f⟩
    · simp only [PlateData.verticals, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨y, hy, rfl⟩ := mem_bundleVerticals.1 hu
      obtain ⟨p, q, -, hq, hnext⟩ := (mem_parallelGaps.1 hy).exists_points
      rw [PlateData.plated_kind_apply] at hk
      replace hk : (C.cut P).kind (cutEquiv P (.seg y)) = .glued := hk
      rw [cut_kind] at hk
      rw [PlateData.plated_next_apply, PlateData.plated_mark_apply]
      show (C.cut P).mark ((C.cut P).next (cutEquiv P (.seg y))) = false
      rw [hnext, cut_mark, cutMark, (P.gapBefore_eq_iff.1 hq).1]
      simp [show C.kind y.1 = .glued from hk]
    · simp only [PlateData.verticals, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [PlateData.plated_kind_apply] at hk
      simp only [PlateData.plateKind] at hk
      split_ifs at hk with hs
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hs
      rw [PlateData.plated_next_apply, PlateData.plated_mark_apply]
      rcases hu.1 with rfl | rfl <;> simp [PlateData.plateNext, PlateData.plateMark, he]
    · simp [PlateData.verticals] at hu

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
