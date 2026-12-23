/-
The coloured gaps of a half of a sheet.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.PartKey

/-!
# The gaps of a half

The coloured gaps of a half form the part of the sheet on one side of a disc: each of them is
joined, round faces and across glued regions, to one beside a point of the disc, and when the key
of the half is at most minus two their segments are no more than their vertices and faces.

## Main results

* `PatternedComplex.Pattern.IsSheetHalf.exists_joined_place`: each gap reaches the disc.
* `PatternedComplex.Pattern.IsSheetHalf.two_mul_card_halfSegments`: the segments.
* `PatternedComplex.Pattern.IsSheetHalf.card_halfSegments_le`: their bound.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

variable {C : PatternedComplex} {D : C.Pattern} {S : Finset (Fin C.size)}
  {M : Finset (Fin (C.cut D).size)}

/-- Across a glued region the segment at a gap goes to the segment at its mate. -/
private theorem cutFlip_cutGlue_seg_of_glued (hb : C.HasSteadyBridges) {y : Place D.count}
    (hy : C.kind y.1 ≠ .glued) (hk : C.kind (C.flip y.1) = .glued) :
    D.cutFlip (D.cutGlue (D.cutFlip (.seg y))) = .seg (D.mateGap y) := by
  simp only [cutFlip, cutGlue, hk, if_true]
  refine congrArg CutDart.seg (Place.ext_val ?_ ?_)
  · rw [fst_mateGap, hb.boundaryMate_eq_flip_glue_flip hy hk]
  · have := y.2.2
    simp only [val_mateGap, D.count_glue, D.count_flip]
    omega

/-- Beside a lake the segment at a gap comes back to itself. -/
private theorem cutFlip_cutGlue_seg_of_not_glued {y : Place D.count}
    (hk : ¬ C.kind (C.flip y.1) = .glued) :
    D.cutFlip (D.cutGlue (D.cutFlip (.seg y))) = .seg y := by
  simp only [cutFlip, cutGlue, hk, if_false]
  refine congrArg CutDart.seg (Place.ext_val (C.flip_flip _) ?_)
  have := y.2.2
  simp only [D.count_flip]
  omega

namespace IsSheetHalf

/-- A coloured gap below a point of the disc is on the face of one beside the disc. -/
private theorem exists_joined_of_lt (h : D.IsSheetHalf S M) (hS : C.IsPushable S)
    (a : {x // D.halfColour M x = true}) (hlt : a.1.2.1 < D.count a.1.1) :
    ∃ y : {y // D.halfColour M y = true}, y.1.2.1 ≠ 0 ∧
      Relation.EqvGen (fun a b : {x // D.halfColour M x = true} =>
        D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1) a y := by
  obtain ⟨x, hx⟩ := a
  let q : Point D.count := ⟨x.1, ⟨x.2.1, hlt⟩⟩
  have hq : q.1 ∈ S := h.mem_of_halfColour hx
  have hn : D.nextGap x = (D.arc q).place := dif_pos hlt
  have hc : D.halfColour M (D.arc q).place = true := by
    rw [h.halfColour_place hS ((hS.mem_iff_of_sameRegion (D.sameRegion_arc q)).2 hq),
      h.halfSide_arc, Bool.not_not, ← h.halfColour_gapBefore hq]
    exact hx
  exact ⟨⟨_, hc⟩, Nat.succ_ne_zero _, .rel _ _ (.inr (Relation.EqvGen.rel _ _ hn.symm))⟩

/-- **Each coloured gap reaches the disc** inside the colour. -/
theorem exists_joined_place (h : D.IsSheetHalf S M) (hS : C.IsPushable S)
    (hb : C.HasSteadyBridges) (hne : Nonempty (Point D.count))
    (x : {x // D.halfColour M x = true}) :
    ∃ y : {y // D.halfColour M y = true}, y.1.2.1 ≠ 0 ∧
      Relation.EqvGen (fun a b : {x // D.halfColour M x = true} =>
        D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1) x y := by
  classical
  let Good : {x // D.halfColour M x = true} → Prop := fun x => ∃ y, y.1.2.1 ≠ 0 ∧
    Relation.EqvGen (fun a b : {x // D.halfColour M x = true} =>
      D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1) x y
  have good_iff : ∀ a b : {x // D.halfColour M x = true},
      (D.gapSetoid a.1 b.1 ∨ D.faceSetoid a.1 b.1) → (Good a ↔ Good b) := fun a b e =>
    ⟨fun ⟨y, hy, hJ⟩ => ⟨y, hy, .trans _ _ _ (.symm _ _ (.rel _ _ e)) hJ⟩,
      fun ⟨y, hy, hJ⟩ => ⟨y, hy, .trans _ _ _ (.rel _ _ e) hJ⟩⟩
  have good_of_lt : ∀ a : {x // D.halfColour M x = true}, a.1.2.1 < D.count a.1.1 → Good a :=
    h.exists_joined_of_lt hS
  let P : D.CutDart → Prop
    | .seg y => ∀ hy : D.halfColour M y = true, Good ⟨y, hy⟩
    | .along _ => True
    | .beside _ => True
  have hstep : ∀ u w : D.CutDart, cutEquiv D u ∈ M → cutEquiv D w ∈ M →
      (w = D.cutNext u ∨ w = D.cutFlip u ∨ w = D.cutFlip (D.cutGlue (D.cutFlip u))) →
      (P u ↔ P w) := by
    intro u w hu hw e
    rcases e with rfl | rfl | rfl
    · rcases u with y | q | q
      · by_cases hy : y.2.1 < D.count y.1
        · rw [D.cutNext_seg_eq_along (q := ⟨y.1, ⟨y.2.1, hy⟩⟩) rfl rfl]
          exact iff_of_true (fun hc => good_of_lt ⟨y, hc⟩ hy) trivial
        · rw [D.cutNext_seg_eq_seg (y := ⟨C.next y.1, 0⟩) (by omega) rfl rfl] at hw ⊢
          have e : D.faceSetoid y ⟨C.next y.1, 0⟩ :=
            Relation.EqvGen.rel _ _ (by rw [nextGap, dif_neg hy])
          exact ⟨fun hP hc => (good_iff ⟨y, decide_eq_true hu⟩ ⟨_, hc⟩ (.inr e)).1 (hP _),
            fun hP hc => (good_iff ⟨y, hc⟩ ⟨_, decide_eq_true hw⟩ (.inr e)).2 (hP _)⟩
      · refine iff_of_true trivial fun hc => ⟨⟨_, hc⟩, ?_, .refl _⟩
        exact Nat.succ_ne_zero _
      · exact Iff.rfl
    · rcases u with y | q | q
      · have hyS : y.1 ∈ S :=
          (mem_compressedRegions.1 (h.part.subset hu) : D.IsCompressedDart S (.seg y))
        have hwS : C.flip y.1 ∈ S := mem_compressedRegions.1 (h.part.subset hw)
        by_cases hlt : y.2.1 < D.count y.1
        · refine iff_of_true (fun hc => good_of_lt ⟨y, hc⟩ hlt) fun hc => ?_
          refine (good_iff ⟨y, decide_eq_true hu⟩ ⟨_, hc⟩ (.inl ?_)).1
            (good_of_lt ⟨y, decide_eq_true hu⟩ hlt)
          exact Relation.EqvGen.rel _ _ (.inl rfl)
        · have e : D.gapSetoid y (D.reverseGap C.flip D.count_flip y) :=
            Relation.EqvGen.rel _ _ (.inl rfl)
          exact ⟨fun hP hc => (good_iff ⟨y, decide_eq_true hu⟩ ⟨_, hc⟩ (.inl e)).1 (hP _),
            fun hP hc => (good_iff ⟨y, hc⟩ ⟨_, decide_eq_true hw⟩ (.inl e)).2 (hP _)⟩
      · exact Iff.rfl
      · exact Iff.rfl
    · rcases u with y | q | q
      · have hyS : y.1 ∈ S :=
          (mem_compressedRegions.1 (h.part.subset hu) : D.IsCompressedDart S (.seg y))
        by_cases hk : C.kind (C.flip y.1) = .glued
        · have he := cutFlip_cutGlue_seg_of_glued hb (hS.not_glued _ hyS) hk
          rw [he] at hw ⊢
          have e := D.gapSetoid_boundaryMate (hS.not_glued _ hyS) y.2
          exact ⟨fun hP hc => (good_iff ⟨y, decide_eq_true hu⟩ ⟨_, hc⟩ (.inl e)).1 (hP _),
            fun hP hc => (good_iff ⟨y, hc⟩ ⟨_, decide_eq_true hw⟩ (.inl e)).2 (hP _)⟩
        · have he := cutFlip_cutGlue_seg_of_not_glued (D := D) (y := y) hk
          rw [he]
      · simp [cutFlip, cutGlue]
      · by_cases hk : C.kind q.1 = .glued
        · simp only [cutFlip, cutGlue, if_pos hk]
          exact Iff.rfl
        · simp only [cutFlip, cutGlue, if_neg hk]
  obtain ⟨x, hx⟩ := x
  obtain ⟨q⟩ := hne
  obtain ⟨r, hr⟩ : ∃ r : Point D.count, cutEquiv D (.beside r) ∈ M := by
    by_cases hq : cutEquiv D (.beside q) ∈ M
    · exact ⟨q, hq⟩
    · exact ⟨_, (h.beside_flip q).2 hq⟩
  have key : ∀ a b : {d // d ∈ M}, Relation.EqvGen (fun a b : {d // d ∈ M} =>
      b.1 = (C.cut D).next a.1 ∨ b.1 = (C.cut D).flip a.1 ∨
        b.1 = (C.cut D).flip ((C.cut D).glue ((C.cut D).flip a.1))) a b →
      (P ((cutEquiv D).symm a.1) ↔ P ((cutEquiv D).symm b.1)) := fun a b e => by
    induction e with
    | rel a b e =>
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      obtain ⟨u, rfl⟩ := (cutEquiv D).surjective a
      obtain ⟨w, rfl⟩ := (cutEquiv D).surjective b
      simp only [cut_next, cut_flip, cut_glue, EmbeddingLike.apply_eq_iff_eq] at e
      simp only [Equiv.symm_apply_apply]
      exact hstep u w ha hb e
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  have := (key ⟨_, hr⟩ ⟨cutEquiv D (.seg x), of_decide_eq_true hx⟩ (h.connected _ _)).1 (by
    simp only [Equiv.symm_apply_apply]
    trivial)
  rw [Equiv.symm_apply_apply] at this
  exact this hx

/-- **The segments of a half**: two for each edge make up its gaps and those beside lakes. -/
theorem two_mul_card_halfSegments (h : D.IsSheetHalf S M) (hS : C.IsLakeSheet S)
    (hb : C.HasSteadyBridges) :
    2 * Nat.card (Quotient (D.gapSetoid.comap
        (Subtype.val : {x // D.halfColour M x = true} → Place D.count))) = D.halfEdgeEnds M := by
  classical
  let q : Place D.count → Prop := fun x => C.kind (C.flip x.1) = .glued
  let A : Place D.count → Prop := fun x => D.halfColour M x = true
  have hgl : ∀ {x}, A x → C.kind x.1 ≠ .glued := fun hx =>
    hS.pushable.not_glued _ (h.mem_of_halfColour hx)
  have hmate : ∀ {x}, A x → ¬ q x → ¬ A (D.mateGap x) := fun {x} hx hk hm => by
    have hkk : C.kind (C.flip x.1) ≠ .glued := hk
    have e : C.boundaryMate x.1 = C.flip x.1 :=
      ((eq_or_eq_boundaryMate (hgl hx) hkk (circleSetoid_left _ _ _)).resolve_left
        (C.flip_ne x.1)).symm
    have := h.mem_of_halfColour hm
    rw [fst_mateGap, e] at this
    exact hS.apart _ (h.mem_of_halfColour hx) this
  have hrel : ∀ x y, A x → A y → (D.gapSetoid x y ↔ y = x ∨ y = D.mateGap x) := fun x y hx hy =>
    D.gapSetoid_iff_mateGap (hgl hx) (hgl hy)
  have hqm : ∀ {x}, A x → q x → A (D.mateGap x) ∧ q (D.mateGap x) := fun {x} hx hk => by
    refine ⟨(h.halfColour_mateGap hb (hgl hx) hk).trans hx, ?_⟩
    show C.kind (C.flip (D.mateGap x).1) = .glued
    rw [fst_mateGap, hb.boundaryMate_eq_flip_glue_flip (hgl hx) hk, C.flip_flip, C.kind_glue]
    exact hk
  rw [card_quotient_comap_split D.gapSetoid A q (fun x => ¬ q x) (fun _ _ => Iff.rfl)
    fun x y hx hy e hk => by
      rcases (hrel x y hx hy).1 e with rfl | rfl
      exacts [hk, (hqm hx hk).2], Nat.mul_add]
  let p : Place D.count → Prop := fun x => A x ∧ q x
  have hp : ∀ x, p (D.mateGap x) ↔ p x := fun x =>
    ⟨fun e => by simpa [D.mateGap_mateGap] using hqm e.1 e.2, fun e => hqm e.1 e.2⟩
  have h₁ : 2 * Nat.card (Quotient (D.gapSetoid.comap
      (Subtype.val : {x // A x ∧ q x} → Place D.count))) = Nat.card {x // A x ∧ q x} := by
    refine Eq.trans (congrArg (2 * ·) ?_) (two_mul_card_cycles_of_involutive
      (f := D.mateGap.subtypePerm hp) (fun z => Subtype.ext (D.mateGap_mateGap _))
      fun z e => boundaryMate_ne (hgl z.2.1) (congrArg (fun u => u.1.1) e))
    refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => ?_)
    show D.gapSetoid x.1 y.1 ↔ (D.mateGap.subtypePerm hp).SameCycle x y
    rw [hrel _ _ x.2.1 y.2.1,
      sameCycle_iff_of_involutive fun z => Subtype.ext (D.mateGap_mateGap _), Subtype.ext_iff,
      Subtype.ext_iff]
    rfl
  have h₂ : Nat.card (Quotient (D.gapSetoid.comap
      (Subtype.val : {x // A x ∧ ¬ q x} → Place D.count))) = Nat.card {x // A x ∧ ¬ q x} := by
    refine (Nat.card_eq_of_bijective (fun x => (⟦x⟧ : Quotient (D.gapSetoid.comap
      (Subtype.val : {x // A x ∧ ¬ q x} → Place D.count)))) ⟨fun x y e => ?_, fun c => ?_⟩).symm
    · rcases (hrel _ _ x.2.1 y.2.1).1 (Quotient.exact e :) with e | e
      · exact Subtype.ext e.symm
      · exact absurd (e ▸ y.2.1) (hmate x.2.1 x.2.2)
    · induction c using Quotient.inductionOn with | _ x => exact ⟨x, rfl⟩
  rw [h₁, h₂, halfEdgeEnds, two_mul, ← Nat.add_assoc]
  refine congrArg (· + _) ?_
  rw [← Nat.card_sum]
  exact Nat.card_congr ((Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter A q).symm
    (Equiv.subtypeSubtypeEquivSubtypeInter A fun x => ¬ q x).symm).trans
      (Equiv.sumCompl fun x : {x // A x} => q x.1))

/-- **The segments are no more than the vertices and faces**, when the key is at most minus
two. -/
theorem card_halfSegments_le (h : D.IsSheetHalf S M) (hS : C.IsLakeSheet S)
    (hb : C.HasSteadyBridges) (hv : C.HasSheetVertices S) (hχ : D.eulerChar = 1)
    (hkey : pushoffKey (h.pushable hS.pushable) ≤ -2) :
    Nat.card (Quotient (D.gapSetoid.comap
        (Subtype.val : {x // D.halfColour M x = true} → Place D.count))) ≤
      D.halfVertices M + D.halfFaces M := by
  have h₁ := h.two_mul_card_halfSegments hS hb
  have h₂ := h.pushoffKey_add_eq hS hv
  rw [hχ, ← h₁] at h₂
  omega

end IsSheetHalf

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
