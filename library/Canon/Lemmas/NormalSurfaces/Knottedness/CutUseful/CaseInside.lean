/-
A disc in a sheet with a half of key at most minus eight has trivial boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.CompressedClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.PartKey
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SideGenus
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffCost

/-!
# A disc inside a sheet

Let all lake points of a disc be on a sheet and let a half of the compressed sheet have key at
most minus eight. The surface parallel to the half then has cost nothing and no boundary, so no
band of the half is in a lake: the coloured gaps lie on edges between the sheet and glued regions.
So the colour is an open disc without marks, a trivial side.

## Main definitions

* `PatternedComplex.Pattern.insideColour`: the colour.

## Main results

* `PatternedComplex.Pattern.IsSheetHalf.isColouring_of_forall_mem`: it is a colouring.
* `PatternedComplex.Pattern.IsSheetHalf.hasTrivialBoundary_of_forall_mem`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

variable {C : PatternedComplex} {D : C.Pattern} {S : Finset (Fin C.size)}
  {M : Finset (Fin (C.cut D).size)}

open Classical in
/-- The colour of a segment: whether one of its gaps in the boundary is coloured. -/
noncomputable def insideColour (D : C.Pattern) (M : Finset (Fin (C.cut D).size))
    (x : Place D.count) : Bool :=
  decide (∃ y, D.gapSetoid x y ∧ D.halfColour M y = true)

namespace IsSheetHalf

/-- **No band of a half of least key is in a lake**: every coloured gap faces a glued region. -/
theorem kind_flip_of_halfColour (h : D.IsSheetHalf S M) (hS : C.IsLakeSheet S)
    (hkey : pushoffKey (h.pushable hS.pushable) ≤ -8) {x : Place D.count}
    (hx : D.halfColour M x = true) : C.kind (C.flip x.1) = .glued := by
  classical
  have hxS := h.mem_of_halfColour hx
  have hcap : C.kind (C.flip x.1) ≠ .cap := fun e =>
    hS.pushable.flip_notMem_of_cap _ e (by rwa [C.flip_flip])
  by_contra hk
  have hM : (C.cut D).IsPushable M := h.pushable hS.pushable
  let v := (C.cut D).flip (cutEquiv D (.seg x))
  have hkv : (C.cut D).kind v = C.kind (C.flip x.1) := by
    simp only [v, cut_flip, cut_kind, cutFlip, cutKind]
  have hfv : (C.cut D).flip v ∈ M := by
    rw [(C.cut D).flip_flip]
    exact of_decide_eq_true hx
  have hv : v ∉ M := fun e => by
    have hc := h.part.subset e
    simp only [v, cut_flip, mem_compressedRegions] at hc
    exact hS.apart _ hxS hc
  have hcost := hM.cost_pushoff_add_le
    (h.part.free fun d => free_compressedRegions hS.pushable hS.apart d) h.connected
  have hnn := (pushoff hM).cost_nonneg
  rcases hM.isBandRegion_or_exists_point hv hfv with hb | ⟨p, hp⟩
  · have : 0 < Nat.card {q : Quotient (bandPairSetoid M) //
        ∃ n, ⟦n⟧ = q ∧ (C.cut D).kind n.1 ≠ .glued} :=
      Nat.card_pos_iff.2 ⟨⟨⟨⟦⟨v, hb⟩⟧, ⟨v, hb⟩, rfl, by rw [hkv]; exact hk⟩⟩, inferInstance⟩
    omega
  · have : 0 < Nat.card {q : Quotient (FlagSurface.flagSetoid (pushoff hM).arc
        (pushoff hM).flipPoint (pushoff hM).gluePoint) //
          ∃ p, ⟦p⟧ = q ∧ (pushoff hM).gluePoint p = p} :=
      Nat.card_pos_iff.2 ⟨⟨⟨⟦p⟧, p, rfl,
        (pushoff hM).gluePoint_eq_self (by rw [hp, hkv]; exact hk)⟩⟩, inferInstance⟩
    omega

/-- The coloured gaps pair with their mates. -/
theorem halfColour_mateGap_eq (h : D.IsSheetHalf S M) (hS : C.IsLakeSheet S)
    (hb : C.HasSteadyBridges) (hkey : pushoffKey (h.pushable hS.pushable) ≤ -8)
    (x : Place D.count) : D.halfColour M (D.mateGap x) = D.halfColour M x := by
  have hfwd : ∀ y : Place D.count, D.halfColour M y = true →
      D.halfColour M (D.mateGap y) = true := fun y hy => by
    have hyS := h.mem_of_halfColour hy
    rw [h.halfColour_mateGap hb (hS.pushable.not_glued _ hyS)
      (h.kind_flip_of_halfColour hS hkey hy)]
    exact hy
  rw [Bool.eq_iff_iff]
  exact ⟨fun e => by simpa [D.mateGap_mateGap] using hfwd _ e, hfwd x⟩

/-- In a lake the colour of a segment is that of the gap. -/
theorem insideColour_eq (h : D.IsSheetHalf S M) (hS : C.IsLakeSheet S)
    (hb : C.HasSteadyBridges) (hkey : pushoffKey (h.pushable hS.pushable) ≤ -8)
    {x : Place D.count} (hx : C.kind x.1 = .lake) :
    insideColour D M x = D.halfColour M x := by
  classical
  rw [Bool.eq_iff_iff, insideColour, decide_eq_true_iff]
  refine ⟨fun ⟨y, hxy, hy⟩ => ?_, fun e => ⟨x, Setoid.refl' _ _, e⟩⟩
  have hyk : C.kind y.1 ≠ .glued := hS.pushable.not_glued _ (h.mem_of_halfColour hy)
  rcases (D.gapSetoid_iff_mateGap (by rw [hx]; decide) hyk).1 hxy with rfl | rfl
  · exact hy
  · rwa [h.halfColour_mateGap_eq hS hb hkey] at hy

/-- **The colour of a half around a disc in the sheet.** -/
theorem isColouring_of_forall_mem (h : D.IsSheetHalf S M) (hS : C.IsLakeSheet S)
    (hb : C.HasSteadyBridges) (hin : ∀ q : Point D.count, C.kind q.1 = .lake → q.1 ∈ S)
    (hkey : pushoffKey (h.pushable hS.pushable) ≤ -8) :
    D.IsColouring (insideColour D M) where
  segment x y hxy := decide_eq_decide.2
    ⟨fun ⟨z, hz, e⟩ => ⟨z, Setoid.trans' _ (Setoid.symm' _ hxy) hz, e⟩,
      fun ⟨z, hz, e⟩ => ⟨z, Setoid.trans' _ hxy hz, e⟩⟩
  corner d hd := by
    rw [h.insideColour_eq hS hb hkey (x := ⟨C.next d, 0⟩)
      (show C.kind (C.next d) = .lake by rw [next_apply, C.kind_next]; exact hd),
      h.insideColour_eq hS hb hkey (x := ⟨d, Fin.last _⟩) hd, h.halfColour_corner]
  point p hp := by
    rw [h.insideColour_eq hS hb hkey (x := p.place) hp,
      h.insideColour_eq hS hb hkey (x := D.gapBefore p) hp,
      h.halfColour_place hS.pushable (hin p hp), h.halfColour_gapBefore (hin p hp)]
  arc p hp := by
    have hp' : C.kind (D.arc p).1 = .lake := (D.kind_arc p).trans hp
    rw [h.insideColour_eq hS hb hkey (x := (D.arc p).place) hp',
      h.insideColour_eq hS hb hkey (x := D.gapBefore p) hp,
      h.halfColour_place hS.pushable (hin _ hp'), h.halfColour_gapBefore (hin p hp),
      h.halfSide_arc, Bool.not_not]

/-- A dart of a half leads by the coloured gaps to a given one. -/
private def IsReached (D : C.Pattern) (col : Place D.count → Bool) (x₀ : D.sideGaps col) :
    D.CutDart → Prop
  | .seg x => ∃ y : D.sideGaps col, y.1 = x ∧ Relation.EqvGen
      (fun a b : D.sideGaps col => D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1) x₀ y
  | .along q => ∃ y : D.sideGaps col, y.1 = D.gapBefore q ∧ Relation.EqvGen
      (fun a b : D.sideGaps col => D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1) x₀ y
  | .beside _ => True

/-- A gap of the half is one of the colour. -/
private theorem insideColour_of_halfColour (h : D.IsSheetHalf S M) (hS : C.IsLakeSheet S)
    (hb : C.HasSteadyBridges) (hkey : pushoffKey (h.pushable hS.pushable) ≤ -8) {x : Place D.count}
    (hx : D.halfColour M x = true) : C.kind x.1 = .lake ∧ insideColour D M x = true :=
  ⟨hS.kind_eq _ (h.mem_of_halfColour hx),
    (h.insideColour_eq hS hb hkey (hS.kind_eq _ (h.mem_of_halfColour hx))).trans hx⟩

/-- One step round the half keeps what leads to a given gap. -/
private theorem isReached_step (h : D.IsSheetHalf S M) (hS : C.IsLakeSheet S)
    (hb : C.HasSteadyBridges) (hkey : pushoffKey (h.pushable hS.pushable) ≤ -8)
    {x₀ : D.sideGaps (insideColour D M)}
    (hpoint : ∀ q : Point D.count, C.kind q.1 = .lake → D.halfSide M q = true →
      IsReached D (insideColour D M) x₀ (.along q))
    {u w : D.CutDart} (hu : cutEquiv D u ∈ M) (hw : cutEquiv D w ∈ M)
    (e : w = D.cutNext u ∨ w = D.cutFlip u ∨ w = D.cutFlip (D.cutGlue (D.cutFlip u))) :
    IsReached D (insideColour D M) x₀ u ↔ IsReached D (insideColour D M) x₀ w := by
  have move : ∀ {x y : Place D.count}, D.halfColour M y = true →
      (D.gapSetoid x y ∨ D.faceSetoid x y) →
      IsReached D (insideColour D M) x₀ (.seg x) → IsReached D (insideColour D M) x₀ (.seg y) :=
    fun hy e ⟨a, ha, hJ⟩ => ⟨⟨_, h.insideColour_of_halfColour hS hb hkey hy⟩, rfl,
      .trans _ _ _ hJ (.rel _ _ (by subst ha; exact e))⟩
  rcases e with rfl | rfl | rfl
  · rcases u with x | q | q
    · by_cases hx : x.2.1 < D.count x.1
      · rw [D.cutNext_seg_eq_along (q := ⟨x.1, ⟨x.2.1, hx⟩⟩) rfl rfl]
        exact Iff.rfl
      · rw [D.cutNext_seg_eq_seg (y := ⟨C.next x.1, 0⟩) (by omega) rfl rfl] at hw ⊢
        have e : D.faceSetoid x ⟨C.next x.1, 0⟩ :=
          Relation.EqvGen.rel _ _ (by rw [nextGap, dif_neg hx])
        exact ⟨move (decide_eq_true hw) (.inr e),
          move (decide_eq_true hu) (.inr (Setoid.symm' _ e))⟩
    · have hq : q.1 ∈ S :=
        (mem_compressedRegions.1 (h.part.subset hu) : D.IsCompressedDart S (.along q))
      have e : D.faceSetoid (D.gapBefore q) (D.arc q).place :=
        Relation.EqvGen.rel _ _
          (by rw [nextGap,
                dif_pos (show (D.gapBefore q).2.1 < D.count (D.gapBefore q).1 from q.2.2)]
              rfl)
      have hx : D.halfColour M (D.gapBefore q) = true := by
        rw [h.halfColour_gapBefore hq]
        have := h.part.flip_mem _ hu (by rw [cut_flip]; exact mem_compressedRegions.2 trivial)
        rw [cut_flip] at this
        exact decide_eq_true this
      exact ⟨move (decide_eq_true hw) (.inr e), move hx (.inr (Setoid.symm' _ e))⟩
    · exact Iff.rfl
  · rcases u with x | q | q
    · exact absurd (mem_compressedRegions.1 (h.part.subset hw))
        (hS.apart x.1
          (mem_compressedRegions.1 (h.part.subset hu) : D.IsCompressedDart S (.seg x)))
    · have hq : q.1 ∈ S :=
        (mem_compressedRegions.1 (h.part.subset hu) : D.IsCompressedDart S (.along q))
      have ht : D.halfSide M q = true := decide_eq_true hw
      exact iff_of_true (hpoint q (hS.kind_eq _ hq) ht) trivial
    · have hq : q.1 ∈ S :=
        (mem_compressedRegions.1 (h.part.subset hw) : D.IsCompressedDart S (.along q))
      have ht : D.halfSide M q = true := decide_eq_true hu
      exact iff_of_true trivial (hpoint q (hS.kind_eq _ hq) ht)
  · rcases u with x | q | q
    · have hxS : x.1 ∈ S :=
        (mem_compressedRegions.1 (h.part.subset hu) : D.IsCompressedDart S (.seg x))
      have hk := h.kind_flip_of_halfColour hS hkey (decide_eq_true hu)
      have he : D.cutFlip (D.cutGlue (D.cutFlip (.seg x))) = .seg (D.mateGap x) := by
        simp only [cutFlip, cutGlue, hk, if_true]
        refine congrArg CutDart.seg (Place.ext_val ?_ ?_)
        · rw [fst_mateGap, hb.boundaryMate_eq_flip_glue_flip (hS.pushable.not_glued _ hxS) hk]
        · have := x.2.2
          simp only [val_mateGap, D.count_glue, D.count_flip]
          omega
      rw [he] at hw ⊢
      have e := D.gapSetoid_boundaryMate (hS.pushable.not_glued _ hxS) x.2
      exact ⟨move (decide_eq_true hw) (.inl e),
        move (decide_eq_true hu) (.inl (Setoid.symm' _ e))⟩
    · simp [cutFlip, cutGlue]
    · by_cases hk : C.kind q.1 = .glued
      · simp only [cutFlip, cutGlue, if_pos hk]
        exact Iff.rfl
      · simp only [cutFlip, cutGlue, if_neg hk]

/-- **The coloured gaps are connected.** -/
theorem connected_sideGaps_insideColour (h : D.IsSheetHalf S M) (hS : C.IsLakeSheet S)
    (hb : C.HasSteadyBridges) (hsep : C.HasSeparateCaps) (hD : D.IsDisc)
    (hin : ∀ q : Point D.count, C.kind q.1 = .lake → q.1 ∈ S)
    (hkey : pushoffKey (h.pushable hS.pushable) ≤ -8) :
    ∀ x y : D.sideGaps (insideColour D M), Relation.EqvGen
      (fun a b : D.sideGaps (insideColour D M) =>
        D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1) x y := by
  classical
  set col := insideColour D M
  let J := fun a b : D.sideGaps col => Relation.EqvGen
    (fun a b : D.sideGaps col => D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1) a b
  have hcol := h.isColouring_of_forall_mem hS hb hin hkey
  -- the gaps before the lake points of the true side are joined
  let g : ∀ q : Point D.count, C.kind q.1 = .lake → D.halfSide M q = true → D.sideGaps col :=
    fun q hq ht => ⟨D.gapBefore q, h.insideColour_of_halfColour hS hb hkey
      ((h.halfColour_gapBefore (hin q hq)).trans ht)⟩
  obtain ⟨q₀, hq₀, ht₀⟩ : ∃ q : Point D.count, C.kind q.1 = .lake ∧ D.halfSide M q = true := by
    obtain ⟨q, hq⟩ := hD.2.2
    cases ht : D.halfSide M q
    · exact ⟨D.arc q, (D.kind_arc q).trans hq, by rw [h.halfSide_arc, ht]; rfl⟩
    · exact ⟨q, hq, ht⟩
  have hnext : ∀ (q : Point D.count) (hq : C.kind q.1 = .lake) (ht : D.halfSide M q = true),
      ∃ hy : C.kind (D.arc q).place.1 = .lake ∧ col (D.arc q).place = true,
        J (g q hq ht) ⟨_, hy⟩ := fun q hq ht => by
    have e : D.nextGap (D.gapBefore q) = (D.arc q).place := by
      rw [nextGap, dif_pos (show (D.gapBefore q).2.1 < D.count (D.gapBefore q).1 from q.2.2)]
      rfl
    refine ⟨⟨(D.kind_arc q).trans hq, ?_⟩, .rel _ _ (.inr (Relation.EqvGen.rel _ _ e.symm))⟩
    rw [← e]
    exact (hcol.apply_nextGap (x := D.gapBefore q) hq).trans (g q hq ht).2.2
  have hpoint : ∀ q : Point D.count, C.kind q.1 = .lake → D.halfSide M q = true →
      IsReached D col (g q₀ hq₀ ht₀) (.along q) := fun q hq ht =>
    have ⟨hy₀, e₀⟩ := hnext q₀ hq₀ ht₀
    have ⟨hy, e⟩ := hnext q hq ht
    ⟨g q hq ht, rfl, .trans _ _ _ e₀ (.trans _ _ _
      (hcol.eqvGen_place hsep hD hy₀.1 hy.1 hy₀.2 hy.2) (.symm _ _ e))⟩
  let Good : D.CutDart → Prop := IsReached D col (g q₀ hq₀ ht₀)
  have hgood : ∀ a : {d // d ∈ M}, Good ((cutEquiv D).symm a.1) := fun a => by
    have hb₀ : cutEquiv D (.beside q₀) ∈ M := of_decide_eq_true ht₀
    have key : ∀ a b : {d // d ∈ M}, Relation.EqvGen (fun a b : {d // d ∈ M} =>
        b.1 = (C.cut D).next a.1 ∨ b.1 = (C.cut D).flip a.1 ∨
          b.1 = (C.cut D).flip ((C.cut D).glue ((C.cut D).flip a.1))) a b →
        (Good ((cutEquiv D).symm a.1) ↔ Good ((cutEquiv D).symm b.1)) := fun a b e => by
      induction e with
      | rel a b e =>
        obtain ⟨a, ha⟩ := a
        obtain ⟨b, hbm⟩ := b
        obtain ⟨u, rfl⟩ := (cutEquiv D).surjective a
        obtain ⟨w, rfl⟩ := (cutEquiv D).surjective b
        simp only [cut_next, cut_flip, cut_glue, EmbeddingLike.apply_eq_iff_eq] at e
        simp only [Equiv.symm_apply_apply]
        exact h.isReached_step hS hb hkey hpoint ha hbm e
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    have := (key ⟨_, hb₀⟩ a (h.connected _ _)).1 (by
      simp only [Equiv.symm_apply_apply]
      trivial)
    exact this
  have hall : ∀ z : D.sideGaps col, J (g q₀ hq₀ ht₀) z := fun z => by
    obtain ⟨x, hxk, hxc⟩ := z
    have hx : D.halfColour M x = true := (h.insideColour_eq hS hb hkey hxk).symm.trans hxc
    have := hgood ⟨cutEquiv D (.seg x), of_decide_eq_true hx⟩
    rw [Equiv.symm_apply_apply] at this
    obtain ⟨y, rfl, hJ⟩ := this
    exact hJ
  exact fun x y => .trans _ _ _ (.symm _ _ (hall x)) (hall y)

open Classical in
/-- **A disc inside a sheet with a half of key at most minus eight has trivial boundary**. -/
theorem hasTrivialBoundary_of_forall_mem (h : D.IsSheetHalf S M) (hS : C.IsLakeSheet S)
    (hb : C.HasSteadyBridges) (hsep : C.HasSeparateCaps) (hD : D.IsDisc)
    (hin : ∀ q : Point D.count, C.kind q.1 = .lake → q.1 ∈ S)
    (hv : C.HasSheetVertices S) (hkey : pushoffKey (h.pushable hS.pushable) ≤ -8) :
    D.HasTrivialBoundary := by
  have hK := h.pushoffKey_add_eq hS hv
  have hcol := h.isColouring_of_forall_mem hS hb hin hkey
  have hconn := h.connected_sideGaps_insideColour hS hb hsep hD hin hkey
  obtain ⟨q, hq⟩ := hD.2.2
  have hgenus := hcol.innerVertices_add_faces_le hsep hq hconn
  set col := insideColour D M with hcdef
  have hiff : ∀ x : Place D.count, (C.kind x.1 = .lake ∧ col x = true) ↔
      D.halfColour M x = true := fun x =>
    ⟨fun e => (h.insideColour_eq hS hb hkey e.1).symm.trans e.2, fun e =>
      have hk := hS.kind_eq _ (h.mem_of_halfColour e)
      ⟨hk, (h.insideColour_eq hS hb hkey hk).trans e⟩⟩
  have hV : D.innerVertices col = D.halfVertices M :=
    Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun d => hiff ⟨d, 0⟩)
      fun _ _ => Iff.rfl)
  have hF : Nat.card (Quotient (D.faceSetoid.comap (Subtype.val : D.sideGaps col → _))) =
      D.halfFaces M :=
    Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight hiff) fun _ _ => Iff.rfl)
  have hN : D.halfEdgeEnds M = Nat.card {x // D.halfColour M x = true} := by
    have : IsEmpty {x // D.halfColour M x = true ∧ C.kind (C.flip x.1) ≠ .glued} :=
      ⟨fun x => x.2.2 (h.kind_flip_of_halfColour hS hkey x.2.1)⟩
    rw [halfEdgeEnds, Nat.card_of_isEmpty (α := {x // D.halfColour M x = true ∧
      C.kind (C.flip x.1) ≠ .glued}), Nat.add_zero]
  let p : Place D.count → Prop := fun x => C.kind x.1 = .lake ∧ col x = true
  have hm : ∀ x, p (D.mateGap x) ↔ p x := fun x => by
    have hfwd : ∀ x, p x → p (D.mateGap x) := fun x hx =>
      ⟨hsep _ hx.1, (hcol.apply_mateGap hx.1).trans hx.2⟩
    exact ⟨fun e => by simpa [D.mateGap_mateGap] using hfwd _ e, hfwd x⟩
  have hseg : 2 * Nat.card (Quotient (D.gapSetoid.comap (Subtype.val : D.sideGaps col → _))) =
      Nat.card {x // D.halfColour M x = true} := by
    rw [← Nat.card_congr (Equiv.subtypeEquivRight hiff)]
    refine Eq.trans (congrArg (2 * ·) ?_) (two_mul_card_cycles_of_involutive
      (f := D.mateGap.subtypePerm hm) (fun z => Subtype.ext (D.mateGap_mateGap _))
      fun z e => boundaryMate_ne (by rw [z.2.1]; decide) (congrArg (fun u => u.1.1) e))
    refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => ?_)
    show D.gapSetoid x.1 y.1 ↔ (D.mateGap.subtypePerm hm).SameCycle x y
    rw [D.gapSetoid_iff_mateGap (by rw [x.2.1]; decide) (by rw [y.2.1]; decide),
      sameCycle_iff_of_involutive fun z => Subtype.ext (D.mateGap_mateGap _), Subtype.ext_iff,
      Subtype.ext_iff]
    rfl
  have hzero : (pushoff (h.pushable hS.pushable)).crossings = 0 := by
    have hcost := (h.pushable hS.pushable).cost_pushoff_add_le
      (h.part.free fun d => free_compressedRegions hS.pushable hS.apart d) h.connected
    have hd := (pushoff (h.pushable hS.pushable)).doubleDefect_nonneg
    rw [cost] at hcost
    omega
  have hχ : D.eulerChar = 1 := hD.2.1
  rw [hV, hF] at hgenus
  rw [hzero, hχ, hN, ← hseg] at hK
  have hnone : ∀ d, ¬ D.IsMarkedTail col d := fun d ⟨hm, hk, hc⟩ => by
    have hx := (hiff ⟨d, 0⟩).1 ⟨hk, hc⟩
    have hg := h.kind_flip_of_halfColour hS hkey hx
    have := (hS.mark_iff d (h.mem_of_halfColour hx) (by rw [hg]; decide)).1 hm
    rw [hg] at this
    cases this
  refine ⟨col, hcol, ⟨hconn, ?_⟩, fun d e hd => absurd hd.1 (hnone d), fun A hA _ =>
    Set.eq_empty_iff_forall_notMem.2 fun d hd => hnone d (hA d hd).1⟩
  rw [show Nat.card (Quotient (C.vertexSetoid.comap
      (Subtype.val : {d // C.kind d = .lake ∧ col ⟨d, 0⟩ = true} → Fin C.size))) =
    D.halfVertices M from hV, hF]
  omega

end IsSheetHalf

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
