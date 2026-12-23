/-
A side of the boundary carried to a truncation: its segments, its pieces and their joins.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateColour

/-!
# Sides after truncation

Under a colouring carried to a truncated stage a side keeps its gaps and gets those of the long
sides over it, and a gap on either side of each short edge at it. Along the rims the old pieces
stay, and each pair of gaps of an opened bridge bounds a piece in its new lake. So the segments
grow by the short edges at the side more than the pieces do, and the side stays connected.

## Main results

* `PatternedComplex.IsOpenedStage.sideJoined_untruncGap`: the side stays connected.
* `PatternedComplex.IsOpenedStage.segments_add_faces_untruncGap`: segments against pieces.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function

namespace PatternedComplex

open StateCircles

variable {C : PatternedComplex} {E : Fin C.size → Bool} {hE : C.IsTruncatable E}

namespace Pattern

variable {P : (C.truncateSeamed hE).Pattern}

namespace IsStraight

variable (hs : P.IsStraight hE)
include hs

/-- The old next gap, seen after truncation, comes at once or after a short edge. -/
theorem nextGap_truncPlace (z : Place hs.untruncate.count) :
    P.nextGap (P.truncPlace z) = P.truncPlace (hs.untruncate.nextGap z) ∨
      ∃ e, P.nextGap (P.truncPlace z) = P.backGap e ∧
        hs.untruncate.nextGap z = ⟨C.rot (C.rot e.1), 0⟩ := by
  by_cases hz : z.2.1 < hs.untruncate.count z.1
  · refine Or.inl ?_
    rw [nextGap, dif_pos (show (P.truncPlace z).2.1 < P.count (P.truncPlace z).1 from hz),
      show hs.untruncate.nextGap z =
        (hs.untruncate.arc ⟨z.1, ⟨z.2.1, hz⟩⟩).place from dif_pos hz,
      ← P.place_truncPoint, hs.truncPoint_arc]
    rfl
  have hn : (C.truncateSeamed hE).next (truncEquiv E (.old z.1)) =
      truncEquiv E (truncNext hE (.old z.1)) := truncate_next hE _
  rw [nextGap, dif_neg (show ¬ (P.truncPlace z).2.1 < P.count (P.truncPlace z).1 from hz),
    show hs.untruncate.nextGap z = ⟨C.next z.1, 0⟩ from dif_neg hz]
  by_cases h : E (C.rot (C.next z.1)) = true
  · refine Or.inr ⟨⟨_, h⟩, Place.ext_val ?_ rfl, Place.ext_val (C.rot_rot_rot _).symm rfl⟩
    show (C.truncateSeamed hE).next (truncEquiv E (.old z.1)) = _
    rw [hn, truncNext, dif_pos h]
    rfl
  · refine Or.inl (Place.ext_val ?_ rfl)
    show (C.truncateSeamed hE).next (truncEquiv E (.old z.1)) = _
    rw [hn, truncNext, dif_neg h]
    rfl

/-- After a short edge in an old lake the old rim goes on. -/
theorem nextGap_backGap (e : {d // E d = true}) :
    P.nextGap (P.backGap e) = P.truncPlace ⟨C.rot (C.rot e.1), 0⟩ := by
  rw [nextGap, dif_neg (show ¬ (P.backGap e).2.1 < P.count (P.backGap e).1 from
    Nat.not_lt.2 (le_of_eq_of_le (hs.count_back e) (Nat.zero_le _)))]
  exact Place.ext_val (truncate_next hE (.back e)) rfl

/-- After a short edge in a new lake comes the far long side. -/
theorem nextGap_acrossGap (e : {d // E d = true}) :
    P.nextGap (P.acrossGap e) =
      P.flipGap (P.truncPlace (hs.untruncate.flipGap ⟨e.1, 0⟩)) := by
  rw [nextGap, dif_neg (show ¬ (P.acrossGap e).2.1 < P.count (P.acrossGap e).1 from
    Nat.not_lt.2 (le_of_eq_of_le (hs.count_across e) (Nat.zero_le _)))]
  have h : E (hs.untruncate.flipGap ⟨e.1, 0⟩).1 = true := (hE.flip e.1).trans e.2
  refine Place.ext_val
    ((truncate_next hE (.across e)).trans (P.fst_flipGap_truncPlace h).symm) ?_
  show (0 : ℕ) = P.count (truncEquiv E (.old (C.flip e.1))) - (P.untruncCount e.1 - 0)
  rw [← hs.untruncCount_flip e.1, untruncCount, Nat.sub_zero, Nat.sub_self]

/-- At the end of a long side comes the short edge. -/
theorem nextGap_flipGap_of_eq_zero {z : Place hs.untruncate.count} (h : E z.1 = true)
    (h0 : z.2.1 = 0) : P.nextGap (P.flipGap (P.truncPlace z)) = P.acrossGap ⟨z.1, h⟩ := by
  have hcnt : P.count (P.flipGap (P.truncPlace z)).1 = P.untruncCount z.1 := P.count_flip _
  have hval : (P.flipGap (P.truncPlace z)).2.1 = P.untruncCount z.1 - z.2.1 := rfl
  rw [nextGap, dif_neg (by omega)]
  refine Place.ext_val ?_ rfl
  show (C.truncateSeamed hE).next (P.flipGap (P.truncPlace z)).1 = _
  rw [P.fst_flipGap_truncPlace h]
  exact truncate_next hE (.side ⟨z.1, h⟩)

/-- Along a long side comes the gap across the new lake or, at the end, the short edge. -/
theorem nextGap_flipGap {z : Place hs.untruncate.count} (h : E z.1 = true) :
    z.2.1 = 0 ∧ P.nextGap (P.flipGap (P.truncPlace z)) = P.acrossGap ⟨z.1, h⟩ ∨
      z.2.1 ≠ 0 ∧ P.nextGap (P.flipGap (P.truncPlace z)) =
        P.flipGap (P.truncPlace (hs.untruncate.flipGap z)) := by
  have hcnt : P.count (P.flipGap (P.truncPlace z)).1 = P.untruncCount z.1 := P.count_flip _
  have hval : (P.flipGap (P.truncPlace z)).2.1 = P.untruncCount z.1 - z.2.1 := rfl
  by_cases h0 : z.2.1 = 0
  · exact Or.inl ⟨h0, hs.nextGap_flipGap_of_eq_zero h h0⟩
  · refine Or.inr ⟨h0, ?_⟩
    have hlt := z.2.2
    let p : Point hs.untruncate.count := ⟨z.1, ⟨z.2.1 - 1, by omega⟩⟩
    have hp : p.place = z := Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero h0)
    have hlt' : (P.flipGap (P.truncPlace z)).2.1 < P.count (P.flipGap (P.truncPlace z)).1 := by
      change z.2.1 < P.untruncCount z.1 + 1 at hlt
      omega
    have hd : (P.flipGap (P.truncPlace z)).1 = (P.flipPoint (P.truncPoint p)).1 :=
      Eq.trans (P.fst_flipGap (P.truncPlace z)) (P.fst_flipPoint (P.truncPoint p)).symm
    rw [nextGap, dif_pos hlt',
      show (⟨(P.flipGap (P.truncPlace z)).1, ⟨_, hlt'⟩⟩ : Point P.count) =
        P.flipPoint (P.truncPoint p) from Point.ext_val hd (by
          rw [val_flipPoint]
          change (P.flipGap (P.truncPlace z)).2.1 = P.untruncCount z.1 - 1 - (z.2.1 - 1)
          change z.2.1 < P.untruncCount z.1 + 1 at hlt
          omega),
      hs.arc_flipPoint_truncPoint (p := p) h, ← P.flipGap_gapBefore]
    refine congrArg P.flipGap (congrArg P.truncPlace
      (show hs.untruncate.gapBefore (hs.untruncate.flipPoint p) = hs.untruncate.flipGap z from ?_))
    have e := hs.untruncate.flipGap_gapBefore (hs.untruncate.flipPoint p)
    rw [hs.untruncate.flipPoint_flipPoint, hp] at e
    rw [← e, hs.untruncate.flipGap_flipGap]

end IsStraight

end Pattern

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) {hE : C.IsTruncatable C.openBridge}
  (hend : ∀ d, C.openBridge (C.glue d) = true → C.kind (C.flip d) ≠ .glued →
    C.kind (C.rot (C.rot d)) ≠ .glued ∧ C.kind (C.rot (C.next d)) ≠ .glued)
  {P : (C.truncateSeamed hE).Pattern} (hs : P.IsStraight hE)
  {col : Place hs.untruncate.count → Bool} (hcol : hs.untruncate.IsColouring col)
include hC hend hcol

omit hC hend hcol in
/-- An old gap is on the side exactly when it was. -/
theorem mem_side_truncPlace (z : Place hs.untruncate.count) :
    (C.truncateSeamed hE).kind (P.truncPlace z).1 = .lake ∧
        col (P.untruncGap (P.truncPlace z)) = true ↔ C.kind z.1 = .lake ∧ col z = true := by
  rw [P.untruncGap_truncPlace, show (C.truncateSeamed hE).kind (P.truncPlace z).1 = C.kind z.1 from
    truncate_kind hE (.old z.1)]

omit hC hend hcol in
/-- A gap of a long side is on the side when the gap across it has its colour. -/
theorem mem_side_flipGap {z : Place hs.untruncate.count} (h : C.openBridge z.1 = true) :
    (C.truncateSeamed hE).kind (P.flipGap (P.truncPlace z)).1 = .lake ∧
        col (P.untruncGap (P.flipGap (P.truncPlace z))) = true ↔ col z = true := by
  rw [P.untruncGap_flipGap h, P.fst_flipGap_truncPlace h,
    show (C.truncateSeamed hE).kind (truncEquiv _ (.side ⟨z.1, h⟩)) = .lake from
      truncate_kind hE _]
  simp

omit hC hend hcol in
/-- A short edge in a new lake is on the side by the colour at the tail of its dart. -/
theorem mem_side_acrossGap (e : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).kind (P.acrossGap e).1 = .lake ∧
        col (P.untruncGap (P.acrossGap e)) = true ↔ col ⟨e.1, 0⟩ = true := by
  rw [P.untruncGap_acrossGap, show (C.truncateSeamed hE).kind (P.acrossGap e).1 = .lake from
    truncate_kind hE (.across e)]
  simp

/-- A short edge in an old lake is on the side by the colour at the tail of its dart. -/
theorem mem_side_backGap (e : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).kind (P.backGap e).1 = .lake ∧
        col (P.untruncGap (P.backGap e)) = true ↔ col ⟨e.1, 0⟩ = true := by
  rw [P.untruncGap_backGap, show (C.truncateSeamed hE).kind (P.backGap e).1 =
    C.kind (C.rot (C.rot e.1)) from truncate_kind hE (.back e), hC.kind_third e.1 e.2,
    hC.apply_bridge_tail hE hend hcol e.2]
  simp

omit hend in
/-- Every gap of an opened bridge is on the segment of a lake gap. -/
theorem exists_lake_gap {z : Place hs.untruncate.count} (h : C.openBridge z.1 = true) :
    ∃ x, hs.untruncate.gapSetoid x z ∧ C.kind x.1 = .lake ∧ col x = col z := by
  obtain ⟨r, hr⟩ := hE.exists_rank
  induction hn : r z.1 using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    have hk : C.kind z.1 = .glued := hE.kind _ h
    let z' := hs.untruncate.flipGap (hs.untruncate.glueGap z)
    have hrel : hs.untruncate.gapSetoid z' z :=
      Setoid.symm' _ (Setoid.trans' _
        (Relation.EqvGen.rel z (hs.untruncate.glueGap z) (Or.inr ⟨(C.glue_ne_iff _).2 hk, rfl⟩))
        (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    rcases hC.openBridge_glue_or hE h with hb | hb
    · obtain ⟨x, hx, hxk, hxc⟩ := ih _ (hn ▸ hr _ h hb) (z := z') ((hE.flip _).trans hb) rfl
      exact ⟨x, Setoid.trans' _ hx hrel, hxk, hxc.trans (hcol.segment _ _ hrel)⟩
    · exact ⟨z', hrel, hb, hcol.segment _ _ hrel⟩

omit hC hend in
/-- **Along the segment of a gap of the side every gap is joined to it.** -/
theorem exists_sideJoined_truncPlace (x : hs.untruncate.sideGaps col)
    {z : Place hs.untruncate.count} (hxz : hs.untruncate.gapSetoid x.1 z) :
    ∃ c : P.sideGaps fun y => col (P.untruncGap y),
      P.SideJoined (fun y => col (P.untruncGap y))
        ⟨P.truncPlace x.1, (mem_side_truncPlace hs x.1).2 x.2⟩ c ∧
      P.gapSetoid c.1 (P.truncPlace z) := by
  classical
  set colP : Place P.count → Bool := fun x => col (P.untruncGap x)
  let f : hs.untruncate.sideGaps col → P.sideGaps colP := fun x =>
    ⟨P.truncPlace x.1, (mem_side_truncPlace hs x.1).2 x.2⟩
  have step : ∀ {u v : P.sideGaps colP}, P.nextGap u.1 = v.1 → P.SideJoined colP u v :=
    fun {u v} e => Relation.EqvGen.rel _ _ (Or.inr (Relation.EqvGen.rel _ _ e.symm))
  have seg : ∀ {u v : P.sideGaps colP}, P.gapSetoid u.1 v.1 → P.SideJoined colP u v :=
    fun e => Relation.EqvGen.rel _ _ (Or.inl e)
  let K : Place hs.untruncate.count → Prop := fun z =>
    ∃ c : P.sideGaps colP, P.SideJoined colP (f x) c ∧ P.gapSetoid c.1 (P.truncPlace z)
  suffices ∀ u v, hs.untruncate.gapSetoid u v → col u = col x.1 → (K u → K v) ∧ (K v → K u) from
    (this x.1 z hxz rfl).1 ⟨f x, Relation.EqvGen.refl _, Setoid.refl' _ _⟩
  intro u v huv
  induction huv with
  | rel u v huv =>
    intro hu
    have same : P.gapSetoid (P.truncPlace u) (P.truncPlace v) → (K u → K v) ∧ (K v → K u) :=
      fun h => ⟨fun ⟨c, hc, hc'⟩ => ⟨c, hc, Setoid.trans' _ hc' h⟩,
        fun ⟨c, hc, hc'⟩ => ⟨c, hc, Setoid.trans' _ hc' (Setoid.symm' _ h)⟩⟩
    rcases huv with rfl | ⟨hg, rfl⟩
    · by_cases hb : C.openBridge u.1 = true
      · have hb' : C.openBridge (hs.untruncate.flipGap u).1 = true := (hE.flip _).trans hb
        have hv : col (hs.untruncate.flipGap u) = true := by
          exact (hcol.segment u _ (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm.trans
            (hu.trans x.2.2)
        let su : P.sideGaps colP :=
          ⟨P.flipGap (P.truncPlace u), (mem_side_flipGap hs hb).2 (hu.trans x.2.2)⟩
        let sv : P.sideGaps colP :=
          ⟨P.flipGap (P.truncPlace (hs.untruncate.flipGap u)), (mem_side_flipGap hs hb').2 hv⟩
        have across : ∀ w, P.gapSetoid (P.flipGap (P.truncPlace w)) (P.truncPlace w) := fun w =>
          Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        have hj : P.SideJoined colP su sv := by
          rcases hs.nextGap_flipGap hb with ⟨h0, e⟩ | ⟨-, e⟩
          · let ac : P.sideGaps colP := ⟨P.acrossGap ⟨u.1, hb⟩, (mem_side_acrossGap hs _).2
              (by
                rw [show (⟨u.1, 0⟩ : Place hs.untruncate.count) = u from
                  Place.ext_val rfl h0.symm]
                exact hu.trans x.2.2)⟩
            refine Relation.EqvGen.trans _ _ _ (step (u := su) (v := ac) e) (step ?_)
            rw [hs.nextGap_acrossGap]
            exact congrArg (fun w => P.flipGap (P.truncPlace (hs.untruncate.flipGap w)))
              (Place.ext_val rfl h0.symm)
          · exact step e
        refine ⟨fun ⟨c, hc, hc'⟩ => ⟨sv, ?_, across _⟩, fun ⟨c, hc, hc'⟩ => ⟨su, ?_, across _⟩⟩
        · exact Relation.EqvGen.trans _ _ _ hc (Relation.EqvGen.trans _ _ _
            (seg (v := su) (Setoid.trans' _ hc' (Setoid.symm' _ (across u)))) hj)
        · exact Relation.EqvGen.trans _ _ _ hc (Relation.EqvGen.trans _ _ _
            (seg (v := sv) (Setoid.trans' _ hc' (Setoid.symm' _ (across _))))
            (Relation.EqvGen.symm _ _ hj))
      · refine same ?_
        show P.gapSetoid _ (P.truncPlace (hs.untruncate.flipGap u))
        rw [← hs.flipGap_truncPlace hb]
        exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · refine same ?_
      show P.gapSetoid _ (P.truncPlace (hs.untruncate.glueGap u))
      rw [← hs.glueGap_truncPlace]
      refine Relation.EqvGen.rel _ _ (Or.inr ⟨fun e => hg ?_, rfl⟩)
      exact TruncDart.old.inj ((truncEquiv _).injective
        ((truncate_glue hE (.old u.1)).symm.trans e))
  | refl => exact fun _ => ⟨id, id⟩
  | symm u v h ih => exact fun hv => (ih ((hcol.segment u v h).trans hv)).symm
  | trans u w v h h' ih ih' =>
    intro hu
    have hw : col w = col x.1 := (hcol.segment u w h).symm.trans hu
    exact ⟨fun k => (ih' hw).1 ((ih hu).1 k), fun k => (ih hu).2 ((ih' hw).2 k)⟩

/-- **The side stays connected.** -/
theorem sideJoined_untruncGap (hconn : ∀ x y, hs.untruncate.SideJoined col x y) :
    ∀ a b : P.sideGaps fun x => col (P.untruncGap x),
      P.SideJoined (fun x => col (P.untruncGap x)) a b := by
  classical
  set colP : Place P.count → Bool := fun x => col (P.untruncGap x)
  have hcolP : P.IsColouring colP := hC.isColouring_untruncGap hend hs hcol
  let f : hs.untruncate.sideGaps col → P.sideGaps colP := fun x =>
    ⟨P.truncPlace x.1, (mem_side_truncPlace hs x.1).2 x.2⟩
  have step : ∀ {u v : P.sideGaps colP}, P.nextGap u.1 = v.1 → P.SideJoined colP u v :=
    fun {u v} e => Relation.EqvGen.rel _ _ (Or.inr (Relation.EqvGen.rel _ _ e.symm))
  have seg : ∀ {u v : P.sideGaps colP}, P.gapSetoid u.1 v.1 → P.SideJoined colP u v :=
    fun e => Relation.EqvGen.rel _ _ (Or.inl e)
  have walk := fun x z => exists_sideJoined_truncPlace hs hcol x (z := z)
  refine Pattern.sideJoined_of_map hcol hconn f (fun x y e => ?_) (fun x => ?_) (fun z => ?_)
  · obtain ⟨c, hc, hc'⟩ := walk x _ (hs.untruncate.gapSetoid_boundaryMate
      (by rw [x.2.1]; decide) x.1.2)
    refine Relation.EqvGen.trans _ _ _ hc (seg ?_)
    show P.gapSetoid c.1 (P.truncPlace y.1)
    rw [e]
    exact hc'
  · rcases hs.nextGap_truncPlace x.1 with e | ⟨d, e, e'⟩
    · exact step (e.trans (congrArg P.truncPlace (Pattern.val_sidePerm hcol x).symm))
    · have hd : C.kind (C.rot (C.rot d.1)) = .lake ∧
          col ⟨C.rot (C.rot d.1), 0⟩ = true := by
        rw [← hC.apply_bridge_tail hE hend hcol d.2]
        refine ⟨hC.kind_third _ d.2, ?_⟩
        rw [hC.apply_bridge_tail hE hend hcol d.2, ← e', hcol.apply_nextGap x.2.1]
        exact x.2.2
      let bg : P.sideGaps colP := ⟨P.backGap d, (mem_side_backGap hC hend hs hcol d).2
        ((hC.apply_bridge_tail hE hend hcol d.2).trans hd.2)⟩
      refine Relation.EqvGen.trans _ _ _ (step (v := bg) e) (step ?_)
      rw [hs.nextGap_backGap]
      exact congrArg P.truncPlace (e'.symm.trans (Pattern.val_sidePerm hcol x).symm)
  · have sideCase : ∀ (u : Place hs.untruncate.count) (hu : C.openBridge u.1 = true)
        (hz : z.1 = P.flipGap (P.truncPlace u)), ∃ x, P.SideJoined colP (f x) z := by
      intro u hu hz
      have huc : col u = true := (mem_side_flipGap hs hu).1 (hz ▸ z.2)
      obtain ⟨x, hxu, hxk, hxc⟩ := hC.exists_lake_gap hs hcol hu
      obtain ⟨c, hc, hc'⟩ := walk ⟨x, hxk, hxc.trans huc⟩ u hxu
      exact ⟨_, Relation.EqvGen.trans _ _ _ hc (seg (Setoid.trans' _ hc'
        (hz ▸ Relation.EqvGen.rel _ _ (Or.inl rfl))))⟩
    rcases hs.place_cases z.1 with ⟨u, hu⟩ | ⟨u, hu, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
    · refine ⟨⟨u, (mem_side_truncPlace hs u).1 (hu ▸ z.2)⟩, ?_⟩
      rw [show f ⟨u, (mem_side_truncPlace hs u).1 (hu ▸ z.2)⟩ = z from Subtype.ext hu.symm]
      exact Relation.EqvGen.refl _
    · exact sideCase u hu he
    · have hec : col ⟨e.1, 0⟩ = true := (mem_side_acrossGap hs e).1 (he ▸ z.2)
      have hb : C.openBridge (hs.untruncate.flipGap ⟨e.1, 0⟩).1 = true := (hE.flip _).trans e.2
      let w : P.sideGaps colP := ⟨P.flipGap (P.truncPlace (hs.untruncate.flipGap ⟨e.1, 0⟩)),
        (mem_side_flipGap hs hb).2 (by
          exact (hcol.segment ⟨e.1, 0⟩ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm.trans hec)⟩
      have huc : col (hs.untruncate.flipGap ⟨e.1, 0⟩) = true :=
        (mem_side_flipGap hs hb).1 w.2
      obtain ⟨x, hxu, hxk, hxc⟩ := hC.exists_lake_gap hs hcol hb
      obtain ⟨c, hc, hc'⟩ := walk ⟨x, hxk, hxc.trans huc⟩ _ hxu
      refine ⟨_, Relation.EqvGen.trans _ _ _ hc (Relation.EqvGen.trans _ _ _ (seg (v := w)
        (Setoid.trans' _ hc' (Relation.EqvGen.rel _ _ (Or.inl rfl))))
          (Relation.EqvGen.symm _ _ (step (u := z) (v := w) ?_)))⟩
      rw [he, hs.nextGap_acrossGap]
    · have hec := (mem_side_backGap hC hend hs hcol e).1 (he ▸ z.2)
      rw [hC.apply_bridge_tail hE hend hcol e.2] at hec
      refine ⟨⟨⟨C.rot (C.rot e.1), 0⟩, hC.kind_third _ e.2, hec⟩,
        Relation.EqvGen.symm _ _ (step ?_)⟩
      rw [he, hs.nextGap_backGap]

omit hC hend in
/-- The gaps of opened bridges with the colour of a side. -/
private theorem card_quadGaps :
    ∃ m : Perm {z : Place hs.untruncate.count // C.openBridge z.1 = true ∧ col z = true},
      (∀ z, (m z).1 = hs.untruncate.flipGap z.1) ∧
      2 * Nat.card (Quotient (Perm.SameCycle.setoid m)) =
        Nat.card {z : Place hs.untruncate.count // C.openBridge z.1 = true ∧ col z = true} := by
  let g : {z : Place hs.untruncate.count // C.openBridge z.1 = true ∧ col z = true} →
      {z : Place hs.untruncate.count // C.openBridge z.1 = true ∧ col z = true} := fun z =>
    ⟨hs.untruncate.flipGap z.1, (hE.flip _).trans z.2.1,
      (hcol.segment z.1 _ (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm.trans z.2.2⟩
  have hg : Involutive g := fun z => Subtype.ext (hs.untruncate.flipGap_flipGap z.1)
  exact ⟨hg.toPerm g, fun z => rfl, two_mul_card_cycles_of_involutive hg fun z e =>
    C.flip_ne z.1.1 (congrArg (fun w => w.1.1) e)⟩

end IsOpenedStage

namespace IsOpenedStage

variable {hE : C.IsTruncatable C.openBridge} {P : (C.truncateSeamed hE).Pattern}

/-- The gaps of a side after truncation in four kinds: old ones, those of long sides and the two
on each short edge. -/
private abbrev SideKinds (hs : P.IsStraight hE) (col : Place hs.untruncate.count → Bool) : Type :=
  hs.untruncate.sideGaps col ⊕
    {z : Place hs.untruncate.count // C.openBridge z.1 = true ∧ col z = true} ⊕
    {e : {d // C.openBridge d = true} // col ⟨e.1, 0⟩ = true} × Bool

variable (hC : C.IsOpenedStage)
  (hend : ∀ d, C.openBridge (C.glue d) = true → C.kind (C.flip d) ≠ .glued →
    C.kind (C.rot (C.rot d)) ≠ .glued ∧ C.kind (C.rot (C.next d)) ≠ .glued)
  (hs : P.IsStraight hE) {col : Place hs.untruncate.count → Bool}
  (hcol : hs.untruncate.IsColouring col)
include hC hend hcol

/-- The gap of each kind. -/
private noncomputable def sideMap : SideKinds hs col → P.sideGaps fun x => col (P.untruncGap x)
  | .inl x => ⟨P.truncPlace x.1, (mem_side_truncPlace hs x.1).2 x.2⟩
  | .inr (.inl z) => ⟨P.flipGap (P.truncPlace z.1), (mem_side_flipGap hs z.2.1).2 z.2.2⟩
  | .inr (.inr (e, true)) => ⟨P.acrossGap e.1, (mem_side_acrossGap hs e.1).2 e.2⟩
  | .inr (.inr (e, false)) =>
    ⟨P.backGap e.1, (mem_side_backGap hC hend hs hcol e.1).2 e.2⟩

/-- The piece of each kind of gap, before the truncation or in a new lake. -/
private noncomputable def sidePiece : SideKinds hs col → hs.untruncate.sideGaps col ⊕
    {z : Place hs.untruncate.count // C.openBridge z.1 = true ∧ col z = true}
  | .inl y => .inl y
  | .inr (.inl z) => .inr z
  | .inr (.inr (e, true)) => .inr ⟨⟨e.1.1, 0⟩, e.1.2, e.2⟩
  | .inr (.inr (e, false)) => .inl ⟨⟨C.rot (C.rot e.1.1), 0⟩, hC.kind_third _ e.1.2,
      (hC.apply_bridge_tail hE hend hcol e.1.2).symm.trans e.2⟩

/-- The kinds are all the gaps of the side, each once. -/
private theorem bijective_sideMap : Bijective (sideMap hC hend hs hcol) := by
  refine ⟨?_, fun x => ?_⟩
  · let tag : SideKinds hs col → C.TruncDart C.openBridge :=
      Sum.elim (fun x => .old x.1.1) (Sum.elim (fun z => .side ⟨z.1.1, z.2.1⟩)
        fun e => if e.2 then .across e.1.1 else .back e.1.1)
    have htag : ∀ u, (sideMap hC hend hs hcol u).1.1 = truncEquiv C.openBridge (tag u) := by
      rintro (x | z | ⟨e, _ | _⟩)
      exacts [rfl, P.fst_flipGap_truncPlace z.2.1, rfl, rfl]
    intro u v h
    have h' : tag u = tag v := (truncEquiv C.openBridge).injective
      ((htag u).symm.trans ((congrArg (fun w => w.1.1) h).trans (htag v)))
    rcases u with x | z | ⟨e, _ | _⟩ <;> rcases v with y | w | ⟨d, _ | _⟩ <;> simp [tag] at h'
    · exact congrArg Sum.inl (Subtype.ext (P.truncPlace_injective (congrArg Subtype.val h)))
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (P.truncPlace_injective
        ((Involutive.injective P.flipGap_flipGap) (congrArg Subtype.val h))))
    · obtain rfl : e = d := Subtype.ext h'
      rfl
    · obtain rfl : e = d := Subtype.ext h'
      rfl
  · rcases hs.place_cases x.1 with ⟨u, hu⟩ | ⟨u, hu, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
    · exact ⟨.inl ⟨u, (mem_side_truncPlace hs u).1 (hu ▸ x.2)⟩, Subtype.ext hu.symm⟩
    · exact ⟨.inr (.inl ⟨u, hu, (mem_side_flipGap hs hu).1 (he ▸ x.2)⟩), Subtype.ext he.symm⟩
    · exact ⟨.inr (.inr (⟨e, (mem_side_acrossGap hs e).1 (he ▸ x.2)⟩, true)),
        Subtype.ext he.symm⟩
    · exact ⟨.inr (.inr (⟨e, (mem_side_backGap hC hend hs hcol e).1 (he ▸ x.2)⟩, false)),
        Subtype.ext he.symm⟩

/-- One step along the rim of a piece between gaps given by their kinds. -/
private theorem apply_sidePerm_sideMap {u v : SideKinds hs col}
    (e : P.nextGap (sideMap hC hend hs hcol u).1 = (sideMap hC hend hs hcol v).1) :
    Pattern.sidePerm (hC.isColouring_untruncGap hend hs hcol) (sideMap hC hend hs hcol u) =
      sideMap hC hend hs hcol v :=
  Subtype.ext ((Pattern.val_sidePerm _ _).trans e)

/-- After an old gap comes one in the piece of the next. -/
private theorem exists_next_old (y : hs.untruncate.sideGaps col) :
    ∃ w, Pattern.sidePerm (hC.isColouring_untruncGap hend hs hcol)
        (sideMap hC hend hs hcol (.inl y)) = sideMap hC hend hs hcol w ∧
      sidePiece hC hend hs hcol w = .inl (Pattern.sidePerm hcol y) := by
  rcases hs.nextGap_truncPlace y.1 with e | ⟨d, e, e'⟩
  · exact ⟨.inl (Pattern.sidePerm hcol y), apply_sidePerm_sideMap hC hend hs hcol (e.trans
      (congrArg P.truncPlace (Pattern.val_sidePerm hcol y).symm)), rfl⟩
  · have hd : col ⟨d.1, 0⟩ = true := by
      rw [hC.apply_bridge_tail hE hend hcol d.2, ← e', hcol.apply_nextGap y.2.1]
      exact y.2.2
    exact ⟨.inr (.inr (⟨d, hd⟩, false)), apply_sidePerm_sideMap hC hend hs hcol e,
      congrArg Sum.inl (Subtype.ext (e'.symm.trans (Pattern.val_sidePerm hcol y).symm))⟩

variable (m : Perm {z : Place hs.untruncate.count // C.openBridge z.1 = true ∧ col z = true})
  (hm : ∀ z, (m z).1 = hs.untruncate.flipGap z.1)
include hm

/-- After a short edge in a new lake comes the gap across. -/
private theorem next_across (e : {e : {d // C.openBridge d = true} // col ⟨e.1, 0⟩ = true}) :
    Pattern.sidePerm (hC.isColouring_untruncGap hend hs hcol)
        (sideMap hC hend hs hcol (.inr (.inr (e, true)))) =
      sideMap hC hend hs hcol (.inr (.inl (m ⟨⟨e.1.1, 0⟩, e.1.2, e.2⟩))) :=
  apply_sidePerm_sideMap hC hend hs hcol ((hs.nextGap_acrossGap e.1).trans
    (congrArg (fun w => P.flipGap (P.truncPlace w)) (hm ⟨⟨e.1.1, 0⟩, e.1.2, e.2⟩)).symm)

/-- After a gap of a long side comes one in its piece, and the gap across is on its rim. -/
private theorem exists_next_quad
    (z : {z : Place hs.untruncate.count // C.openBridge z.1 = true ∧ col z = true}) :
    (Pattern.sidePerm (hC.isColouring_untruncGap hend hs hcol)).SameCycle
        (sideMap hC hend hs hcol (.inr (.inl z)))
        (sideMap hC hend hs hcol (.inr (.inl (m z)))) ∧
      ∃ w, Pattern.sidePerm (hC.isColouring_untruncGap hend hs hcol)
          (sideMap hC hend hs hcol (.inr (.inl z))) = sideMap hC hend hs hcol w ∧
        (sidePiece hC hend hs hcol w = .inr z ∨ sidePiece hC hend hs hcol w = .inr (m z)) := by
  obtain ⟨z, hz, hc⟩ := z
  rcases hs.nextGap_flipGap hz with ⟨h0, e⟩ | ⟨-, e⟩
  · obtain ⟨d, i⟩ := z
    obtain rfl : i = 0 := Fin.ext h0
    have h₁ := apply_sidePerm_sideMap hC hend hs hcol (u := .inr (.inl ⟨_, hz, hc⟩))
      (v := .inr (.inr (⟨⟨d, hz⟩, hc⟩, true))) e
    refine ⟨⟨2, ?_⟩, _, h₁, Or.inl rfl⟩
    rw [zpow_two, Perm.mul_apply, h₁, next_across hC hend hs hcol m hm]
  · have h₁ := apply_sidePerm_sideMap hC hend hs hcol (u := .inr (.inl ⟨z, hz, hc⟩))
      (v := .inr (.inl (m ⟨z, hz, hc⟩)))
      (e.trans (congrArg (fun w => P.flipGap (P.truncPlace w)) (hm ⟨z, hz, hc⟩)).symm)
    exact ⟨⟨1, by rw [zpow_one, h₁]⟩, _, h₁, Or.inr rfl⟩

/-- **The pieces**: each pair of gaps of an opened bridge bounds one in its new lake. -/
private theorem card_faces_untruncGap :
    Nat.card (Quotient (P.faceSetoid.comap (Subtype.val :
        (P.sideGaps fun x => col (P.untruncGap x)) → _))) =
      Nat.card (Quotient (hs.untruncate.faceSetoid.comap (Subtype.val :
        hs.untruncate.sideGaps col → _))) + Nat.card (Quotient (Perm.SameCycle.setoid m)) := by
  have hg := bijective_sideMap hC hend hs hcol
  have step := fun {u v} => apply_sidePerm_sideMap hC hend hs hcol (u := u) (v := v)
  have hF : ∀ y, sidePiece hC hend hs hcol
      ((Equiv.ofBijective _ hg).symm (sideMap hC hend hs hcol y)) =
        sidePiece hC hend hs hcol y := fun y =>
    congrArg (sidePiece hC hend hs hcol) (Equiv.ofBijective_symm_apply_apply _ hg y)
  have hback : ∀ e : {e : {d // C.openBridge d = true} // col ⟨e.1, 0⟩ = true},
      Pattern.sidePerm (hC.isColouring_untruncGap hend hs hcol)
          (sideMap hC hend hs hcol (.inr (.inr (e, false)))) =
        sideMap hC hend hs hcol (.inl ⟨⟨C.rot (C.rot e.1.1), 0⟩, hC.kind_third _ e.1.2,
          (hC.apply_bridge_tail hE hend hcol e.1.2).symm.trans e.2⟩) := fun e =>
    step (hs.nextGap_backGap e.1)
  rw [Pattern.card_faces_eq (hC.isColouring_untruncGap hend hs hcol),
    Pattern.card_faces_eq hcol, ← Perm.card_cycles_sumCongr]
  refine card_cycles_eq_of_map
    (fun x => sidePiece hC hend hs hcol ((Equiv.ofBijective _ hg).symm x)) ?_ ?_ ?_ ?_
  · intro y
    rcases y with y | z
    exacts [⟨_, hF (.inl y)⟩, ⟨_, hF (.inr (.inl z))⟩]
  · suffices ∀ x, (Pattern.sidePerm (hC.isColouring_untruncGap hend hs hcol)).SameCycle x
        (Sum.elim (fun y => sideMap hC hend hs hcol (.inl y))
          (fun z => sideMap hC hend hs hcol (.inr (.inl z)))
          (sidePiece hC hend hs hcol ((Equiv.ofBijective _ hg).symm x))) from
      fun x x' h => (this x).trans (by rw [h]; exact (this x').symm)
    intro x
    obtain ⟨y, rfl⟩ := hg.2 x
    rw [hF]
    rcases y with y | z | ⟨e, _ | _⟩
    · exact Perm.SameCycle.refl _ _
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, hback e⟩
    · exact Perm.SameCycle.symm ⟨1, step
        (u := .inr (.inl ⟨⟨e.1.1, 0⟩, e.1.2, e.2⟩))
        (hs.nextGap_flipGap_of_eq_zero (z := ⟨e.1.1, 0⟩) e.1.2 rfl)⟩
  · intro x
    obtain ⟨y, rfl⟩ := hg.2 x
    rcases y with y | z | ⟨e, _ | _⟩
    · obtain ⟨w, hw, hw'⟩ := exists_next_old hC hend hs hcol y
      rw [hw, hF, hF, hw']
      exact ⟨1, rfl⟩
    · obtain ⟨-, w, hw, hw' | hw'⟩ := exists_next_quad hC hend hs hcol m hm z <;>
        rw [hw, hF, hF, hw']
      · exact Perm.SameCycle.refl _ _
      · exact ⟨1, rfl⟩
    · rw [hback e, hF, hF]
      exact Perm.SameCycle.refl _ _
    · rw [next_across hC hend hs hcol m hm e, hF, hF]
      exact ⟨1, rfl⟩
  · intro y
    rcases y with y | z
    · obtain ⟨w, hw, hw'⟩ := exists_next_old hC hend hs hcol y
      exact ⟨_, _, hF (.inl y), (hF w).trans hw', ⟨1, hw⟩⟩
    · exact ⟨_, _, hF (.inr (.inl z)), hF (.inr (.inl (m z))),
        (exists_next_quad hC hend hs hcol m hm z).1⟩

omit hm in
/-- **Segments against pieces**: the segments grow by the short edges at the side more than the
pieces. -/
theorem segments_add_faces_untruncGap :
    Nat.card (Quotient (P.gapSetoid.comap (Subtype.val :
        (P.sideGaps fun x => col (P.untruncGap x)) → _))) +
      Nat.card (Quotient (hs.untruncate.faceSetoid.comap (Subtype.val :
        hs.untruncate.sideGaps col → _))) =
    Nat.card (Quotient (hs.untruncate.gapSetoid.comap (Subtype.val :
        hs.untruncate.sideGaps col → _))) +
      Nat.card (Quotient (P.faceSetoid.comap (Subtype.val :
        (P.sideGaps fun x => col (P.untruncGap x)) → _))) +
      Nat.card {e : {d // C.openBridge d = true} // col ⟨e.1, 0⟩ = true} := by
  obtain ⟨m, hm, hQ⟩ := card_quadGaps hs hcol
  have hF := card_faces_untruncGap hC hend hs hcol m hm
  have hP := Pattern.two_mul_card_segments (hC.isColouring_untruncGap hend hs hcol)
    (hC.invariants_truncateSeamed hE).2.2.2.2.1
  have hR := Pattern.two_mul_card_segments hcol (hC.hasSeparateCaps hE)
  have hg := Nat.card_eq_of_bijective _ (bijective_sideMap hC hend hs hcol)
  rw [SideKinds, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at hg
  omega

end IsOpenedStage

end PatternedComplex

end NormalSurfaces.Knottedness
