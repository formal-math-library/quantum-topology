/-
The side of a disc made up of pieces and the side of a surface parallel to them.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.UnionColour

/-!
# Pieces and a side as one side

The vertices and faces of the colour made of pieces and a side of a surface parallel to them are
at least those of the pieces and the side, and its segments at most; so when the pieces have no
more segments than vertices and faces, the colour is an open disc, trivial if no marked circle
meets the pieces.

## Main results

* `PatternedComplex.Pattern.IsAbsorbed.exists_isTrivialSide_of_lift`: the union with a trivial
  side of the lifted surface.
* `PatternedComplex.Pattern.IsAbsorbed.exists_isTrivialSide_of_no_point`: the pieces alone, when
  the surface has no boundary.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

namespace Pattern

variable {D : C.Pattern} {M : Finset (Fin (C.cut D).size)} {T : (C.cut D).Pattern}
  {colR : Place T.count → Bool}

namespace IsAbsorbed

variable (hA : IsAbsorbed D M) (hB : IsBesideColour D M T colR) (hsep : C.HasSeparateCaps)
  (hs : C.HasSteadyBridges)
include hA hB hs hsep

/-- The segments of the union are at most those of the pieces and the side. -/
theorem card_gaps_le :
    Nat.card (Quotient (D.gapSetoid.comap
        (Subtype.val : D.sideGaps (unionColour M colR) → _))) ≤
      Nat.card (Quotient (D.gapSetoid.comap
        (Subtype.val : {x // D.halfColour M x = true} → Place D.count))) +
      Nat.card (Quotient (T.gapSetoid.comap (Subtype.val : T.sideGaps colR → _))) := by
  classical
  have : Finite (T.sideGaps colR) := Subtype.finite
  rw [← Nat.card_sum]
  let f : D.sideGaps (unionColour M colR) →
      Quotient (D.gapSetoid.comap (Subtype.val : {x // D.halfColour M x = true} → Place D.count)) ⊕
      Quotient (T.gapSetoid.comap (Subtype.val : T.sideGaps colR → _)) := fun x =>
    if h₁ : D.halfColour M x.1 = true then .inl ⟦⟨x.1, h₁⟩⟧
    else if h₂ : D.halfColour M (D.mateGap x.1) = true then .inl ⟦⟨_, h₂⟩⟧
    else .inr ⟦⟨middleGap M T (cutEquiv D (.seg x.1)), (cut_kind D _).trans x.2.1,
      (hA.middleGap_of_unionColour hB hsep hs x.2.1 x.2.2 (Bool.eq_false_iff.2 h₁)
        (Bool.eq_false_iff.2 h₂)).2.2⟩⟧
  have hg : ∀ {d}, C.kind d = .lake → C.kind d ≠ .glued := fun h => by rw [h]; decide
  have hgK : ∀ {u}, (C.cut D).kind u = .lake → (C.cut D).kind u ≠ .glued :=
    fun h => by rw [h]; decide
  have hkey : ∀ x y, f x = f y → D.gapSetoid x.1 y.1 := by
    intro x y e
    have hmate : ∀ z : D.sideGaps (unionColour M colR), D.gapSetoid z.1 (D.mateGap z.1) :=
      fun z => (D.gapSetoid_iff_mateGap (hg z.2.1) (kind_boundaryMate_ne (hg z.2.1))).2 (Or.inr rfl)
    simp only [f] at e
    split_ifs at e with a b c d
    · exact (Quotient.exact (Sum.inl.inj e) :)
    · exact Setoid.trans' _ (Quotient.exact (Sum.inl.inj e) :) (Setoid.symm' _ (hmate y))
    · exact Setoid.trans' _ (hmate x) (Quotient.exact (Sum.inl.inj e) :)
    · exact Setoid.trans' _ (hmate x)
        (Setoid.trans' _ (Quotient.exact (Sum.inl.inj e) :) (Setoid.symm' _ (hmate y)))
    · have e : T.gapSetoid (middleGap M T (cutEquiv D (.seg x.1)))
          (middleGap M T (cutEquiv D (.seg y.1))) := (Quotient.exact (Sum.inr.inj e) :)
      rw [T.gapSetoid_iff_mateGap (hgK (show (C.cut D).kind (cutEquiv D (.seg x.1)) = .lake from
          (cut_kind D _).trans x.2.1))
        (hgK (show (C.cut D).kind (cutEquiv D (.seg y.1)) = .lake from
          (cut_kind D _).trans y.2.1))] at e
      refine (D.gapSetoid_iff_mateGap (hg x.2.1) (hg y.2.1)).2 (e.imp (fun e => ?_) fun e => ?_)
      · exact CutDart.seg.inj ((cutEquiv D).injective (congrArg Sigma.fst e :))
      · refine CutDart.seg.inj ((cutEquiv D).injective ((congrArg Sigma.fst e :).trans ?_))
        exact D.boundaryMate_seg hs (x := x.1) (y := D.mateGap x.1) (hg x.2.1) rfl rfl
  refine Nat.card_le_card_of_injective (fun q => f q.out) fun q r e => ?_
  rw [← q.out_eq, ← r.out_eq]
  exact Quotient.sound (hkey _ _ e)

/-- The inner vertices of the pieces and the side are inner vertices of the union. -/
theorem add_innerVertices_le :
    D.halfVertices M + T.innerVertices colR ≤ D.innerVertices (unionColour M colR) := by
  classical
  have hsepK := hsep.cut hs D
  have hR : ∀ {u}, (C.cut D).kind u = .lake → colR ⟨u, 0⟩ = true →
      ∃ d, C.kind d = .lake ∧ u = cutEquiv D (.seg ⟨d, 0⟩) ∧
        unionColour M colR ⟨d, 0⟩ = true := by
    intro u hk hc
    obtain ⟨x, hxk, hxe, -, -, -, hU⟩ := hA.exists_seg_of_colR hB hs (g := ⟨u, 0⟩) hk hc
    obtain rfl : u = cutEquiv D (.seg x) := hxe
    by_cases hi : x.2.1 = 0
    · obtain ⟨d, i⟩ := x
      obtain rfl : i = 0 := Fin.ext hi
      exact ⟨d, hxk, rfl, (hA.unionColour_iff hB hsep hs (x := ⟨d, 0⟩) hxk).2 hU⟩
    · exfalso
      let p : Point D.count := ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩
      have hp : p.place = x := Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hi)
      have hn : (C.cut D).next (cutEquiv D (.along (D.arc p))) = cutEquiv D (.seg x) := by
        rw [cut_next]
        show cutEquiv D (.seg (D.arc (D.arc p)).place) = _
        rw [D.arc_arc, hp]
      have := hB.colouring.corner (cutEquiv D (.along (D.arc p)))
        ((cut_kind D _).trans ((D.kind_arc p).trans hxk))
      rw [hB.cut] at this
      rw [hn, hc] at this
      cases this
  choose vd hvk hve hvc using @hR
  -- a vertex of a piece is not inside the side
  have hdisj : ∀ {d e}, C.kind d = .lake → D.halfColour M ⟨e, 0⟩ = true → C.vertexSetoid d e →
      colR ⟨cutEquiv D (.seg ⟨d, 0⟩), 0⟩ = true → False := by
    intro d e hd he hde hc
    have hek := hA.kind_eq _ he
    have hcyc : (C.cut D).turn.SameCycle (cutEquiv D (.seg ⟨d, 0⟩)) (cutEquiv D (.seg ⟨e, 0⟩)) := by
      obtain ⟨n, rfl⟩ := (hA.turn d e hd hek hde he).exists_nat_pow_eq
      clear he hde hc hek
      suffices C.kind ((C.turn ^ n) d) = .lake ∧
          (C.cut D).turn.SameCycle (cutEquiv D (.seg ⟨d, 0⟩))
            (cutEquiv D (.seg ⟨(C.turn ^ n) d, 0⟩)) from this.2
      induction n with
      | zero => exact ⟨hd, Perm.SameCycle.refl _ _⟩
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        refine ⟨?_, ?_⟩
        · rw [turn_apply]
          exact (C.kind_next _).trans (hsep _ ih.1)
        · rw [← D.turn_seg_zero hs (by rw [ih.1]; decide)]
          exact Perm.sameCycle_apply_right.2 ih.2
    have := (hB.colouring.colour_eq_of_sameCycle hsepK
      ((cut_kind D (.seg ⟨d, 0⟩)).trans hd) hcyc).2.1
    rw [hB.near _ (of_decide_eq_true he), hc] at this
    cases this
  have : Finite {d : Fin C.size // D.halfColour M ⟨d, 0⟩ = true} := Subtype.finite
  rw [halfVertices, innerVertices, innerVertices, ← Nat.card_sum]
  let T₁ := {d : Fin C.size // C.kind d = .lake ∧ unionColour M colR ⟨d, 0⟩ = true}
  let f : {d : Fin C.size // D.halfColour M ⟨d, 0⟩ = true} ⊕
      {u : Fin (C.cut D).size // (C.cut D).kind u = .lake ∧ colR ⟨u, 0⟩ = true} → T₁ :=
    Sum.elim (fun d => ⟨d.1, hA.kind_eq _ d.2, hA.unionColour_of_halfColour hB hsep hs d.2⟩)
      fun u => ⟨vd u.2.1 u.2.2, hvk u.2.1 u.2.2, hvc u.2.1 u.2.2⟩
  refine Nat.card_le_card_of_injective
    (Sum.elim (fun q => ⟦f (.inl q.out)⟧) (fun q => ⟦f (.inr q.out)⟧)) ?_
  rintro (q | q) (r | r) e <;> have e := Quotient.exact e <;>
    simp only [f, Sum.elim_inl, Sum.elim_inr, Setoid.comap_rel] at e
  · rw [← q.out_eq, ← r.out_eq]
    exact congrArg Sum.inl (Quotient.sound e)
  · exact (hdisj (hvk r.out.2.1 r.out.2.2) q.out.2 (Setoid.symm' _ e)
      (hve r.out.2.1 r.out.2.2 ▸ r.out.2.2)).elim
  · exact (hdisj (hvk q.out.2.1 q.out.2.2) r.out.2 e
      (hve q.out.2.1 q.out.2.2 ▸ q.out.2.2)).elim
  · rw [← q.out_eq, ← r.out_eq]
    refine congrArg Sum.inr (Quotient.sound ?_)
    show (C.cut D).vertexSetoid q.out.1 r.out.1
    rw [hve q.out.2.1 q.out.2.2, hve r.out.2.1 r.out.2.2]
    exact vertexSetoid_seg_zero_iff.2 e

/-- The faces of the pieces and the side give faces of the union. -/
theorem add_faces_le :
    D.halfFaces M + Nat.card (Quotient (T.faceSetoid.comap
        (Subtype.val : T.sideGaps colR → _))) ≤
      Nat.card (Quotient (D.faceSetoid.comap
        (Subtype.val : D.sideGaps (unionColour M colR) → _))) := by
  classical
  have : Finite (T.sideGaps colR) := Subtype.finite
  have : Finite (D.sideGaps (unionColour M colR)) := Subtype.finite
  have hlift : ∀ g : T.sideGaps colR, ∃ x : D.sideGaps (unionColour M colR),
      g.1.1 = cutEquiv D (.seg x.1) ∧ g.1 = middleGap M T g.1.1 ∧ g.1.1 ∉ M ∧
        (C.cut D).flip g.1.1 ∉ M := fun g => by
    obtain ⟨x, hxk, hxe, he, hM, hf, hU⟩ := hA.exists_seg_of_colR hB hs g.2.1 g.2.2
    exact ⟨⟨x, hxk, (hA.unionColour_iff hB hsep hs hxk).2 (hxe ▸ hU)⟩, hxe, he, hM, hf⟩
  choose φ hφ hmid hnM hnf using hlift
  have hne : ∀ (x : {x // D.halfColour M x = true}) (g : T.sideGaps colR),
      ¬ D.faceSetoid x.1 (φ g).1 := fun x g hxg => hnM g (by
    rw [hφ g]
    exact (hA.pushable.mem_iff_of_sameRegion (sameRegion_seg_of_faceSetoid hxg)).2
      (of_decide_eq_true x.2))
  rw [halfFaces, ← Nat.card_sum]
  refine Nat.card_le_card_of_injective (Sum.elim
    (fun q => ⟦⟨q.out.1, hA.kind_eq _ q.out.2,
      hA.unionColour_of_halfColour hB hsep hs q.out.2⟩⟧)
    fun q => ⟦φ q.out⟧) ?_
  rintro (q | q) (r | r) e <;> have e := Quotient.exact e
  · rw [← q.out_eq, ← r.out_eq]
    exact congrArg Sum.inl (Quotient.sound e)
  · exact (hne q.out r.out e).elim
  · exact (hne r.out q.out (Setoid.symm' _ e)).elim
  · rw [← q.out_eq, ← r.out_eq]
    refine congrArg Sum.inr (Quotient.sound ?_)
    show T.faceSetoid q.out.1 r.out.1
    have hr : (C.cut D).SameRegion q.out.1.1 r.out.1.1 := by
      rw [hφ q.out, hφ r.out]
      exact sameRegion_seg_of_faceSetoid e
    rw [hmid q.out, hmid r.out]
    exact hB.faceSetoid_middleGap q.out.2.1 hA.pushable (hnM _) (hnf _) (hnf _) hr

/-- A region all of whose edges lie beside the pieces is a face more. -/
theorem add_one_faces_le {p : Point D.count} (hp : C.kind p.1 = .lake)
    (ha : cutEquiv D (.along p) ∉ M) (hb : cutEquiv D (.beside p) ∈ M) :
    D.halfFaces M + 1 ≤ Nat.card (Quotient (D.faceSetoid.comap
      (Subtype.val : D.sideGaps (unionColour M colR) → _))) := by
  classical
  have : Finite (D.sideGaps (unionColour M colR)) := Subtype.finite
  rw [halfFaces, ← Finite.card_option]
  let x : D.sideGaps (unionColour M colR) := ⟨(D.arc p).place, (D.kind_arc p).trans hp,
    (hA.unionColour_iff hB hsep hs ((D.kind_arc p).trans hp)).2
      ((hA.isUnionDart_congr (sameRegion_along_place p)).1
        ((hA.isUnionDart_along hB hs hp).2 hb))⟩
  have hne : ∀ z : {x // D.halfColour M x = true}, ¬ D.faceSetoid z.1 x.1 := fun z hz => ha
    ((hA.pushable.mem_iff_of_sameRegion ((sameRegion_seg_of_faceSetoid hz).trans
      (sameRegion_along_place p).symm)).2 (of_decide_eq_true z.2))
  refine Nat.card_le_card_of_injective (fun o => o.elim ⟦x⟧ fun q =>
    ⟦⟨q.out.1, hA.kind_eq _ q.out.2, hA.unionColour_of_halfColour hB hsep hs q.out.2⟩⟧) ?_
  rintro (_ | q) (_ | r) e
  · rfl
  · exact (hne r.out (Setoid.symm' _ (Quotient.exact e :))).elim
  · exact (hne q.out (Quotient.exact e :)).elim
  · rw [← q.out_eq, ← r.out_eq]
    exact congrArg some (Quotient.sound (Quotient.exact e :))

/-- **No marked circle is in the union** when none is in the side. -/
theorem no_circle_unionColour
    (hno : ∀ A : Set (Fin (C.cut D).size),
      (∀ d ∈ A, T.IsMarkedTail colR d ∧ T.count d = 0 ∧
        ∃ e ∈ A, e ≠ d ∧ T.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩) →
      (∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ (C.cut D).vertexSetoid d e})) → A = ∅)
    (A : Set (Fin C.size))
    (hmem : ∀ d ∈ A, D.IsMarkedTail (unionColour M colR) d ∧ D.count d = 0 ∧
      ∃ e ∈ A, e ≠ d ∧ D.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩)
    (heven : ∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ C.vertexSetoid d e})) : A = ∅ := by
  classical
  have htouch : ∀ d ∈ A, ∀ e, C.kind e = .lake → C.vertexSetoid d e →
      cutEquiv D (.seg ⟨e, 0⟩) ∉ M := fun d hd e he hde => of_decide_eq_false
    (hA.no_circle A (fun d hd => ⟨⟨(hmem d hd).1.1, (hmem d hd).1.2.1⟩, (hmem d hd).2⟩)
      heven d hd e he hde)
  let z : Fin C.size → Fin (C.cut D).size := fun d => cutEquiv D (.seg ⟨d, 0⟩)
  have hz : Injective z := fun d d' h =>
    congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv D).injective h))
  have hkind : ∀ {y}, cutEquiv D (.seg y) ∈ M → C.kind y.1 = .lake := fun {y} h =>
    hA.kind_eq y (decide_eq_true h)
  have hpartner : ∀ d ∈ A, C.boundaryMate d ∈ A := fun d hd => by
    obtain ⟨⟨-, hdk, -⟩, h0, e, he, hne, hgap⟩ := hmem d hd
    rcases (D.gapSetoid_iff_mateGap (x := ⟨d, 0⟩) (y := ⟨e, 0⟩) (by rw [hdk]; decide)
      (by rw [(hmem e he).1.2.1]; decide)).1 hgap with h | h
    · exact absurd (congrArg Sigma.fst h) hne
    · exact (show e = C.boundaryMate d from congrArg Sigma.fst h) ▸ he
  have hsegmate : ∀ d ∈ A, (C.cut D).boundaryMate (z d) = z (C.boundaryMate d) := fun d hd =>
    D.boundaryMate_seg hs (by rw [(hmem d hd).1.2.1]; decide) rfl (by simp [(hmem d hd).2.1])
  have hfree : ∀ d ∈ A, z d ∉ M ∧ (C.cut D).flip (z d) ∉ M ∧
      ¬ IsTailMark M (z d) ∧ ¬ IsHeadMark M (z d) := by
    intro d hd
    obtain ⟨⟨-, hdk, -⟩, h0, -⟩ := hmem d hd
    have hzk : (C.cut D).kind (z d) = .lake := (cut_kind D _).trans hdk
    have hm := hpartner d hd
    have hM : z d ∉ M := htouch d hd d hdk (Setoid.refl' _ _)
    refine ⟨hM, fun e => htouch _ hm _ (hmem _ hm).1.2.1 (Setoid.refl' _ _) ?_, fun e => ?_,
      fun e => ?_⟩
    · show z (C.boundaryMate d) ∈ M
      rw [← hsegmate d hd]
      exact (hA.pushable.flip_mem_iff_boundaryMate_mem (hs.cut D) (by rw [hzk]; decide) hM).1 e
    · have h := e.2.2
      have hp : C.next (C.next.symm d) = d := C.next.apply_symm_apply d
      have hprev : (C.cut D).next⁻¹ (z d) =
          cutEquiv D (.seg ⟨C.next.symm d, Fin.last _⟩) := by
        rw [Perm.inv_eq_iff_eq, cut_next,
          D.cutNext_seg_eq_seg (y := ⟨d, 0⟩) rfl hp.symm rfl]
      rw [hprev, cut_flip] at h
      have e0 : D.cutFlip (.seg ⟨C.next.symm d, Fin.last _⟩) =
          .seg ⟨C.flip (C.next.symm d), 0⟩ :=
        congrArg CutDart.seg (Place.ext_val rfl (by simp))
      rw [e0] at h
      refine htouch d hd _ (hkind h) (Setoid.symm' _ ?_) h
      refine Relation.EqvGen.rel _ _ (Or.inl ?_)
      rw [← C.next_apply]
      exact hp.symm
    · have h := (hA.pushable.next_mem _).2 e.2.2
      have hnext : (C.cut D).next (z d) = cutEquiv D (.seg ⟨C.next d, 0⟩) := by
        rw [cut_next, D.cutNext_seg_eq_seg (y := ⟨C.next d, 0⟩) h0.symm rfl rfl]
      rw [hnext, cut_flip, show D.cutFlip (.seg ⟨C.next d, 0⟩) =
          .seg ⟨C.flip (C.next d), Fin.last _⟩ from
        congrArg CutDart.seg (Place.ext_val rfl (by simp [D.count_flip])), cut_next,
        D.cutNext_seg_eq_seg (y := ⟨C.next (C.flip (C.next d)), 0⟩) rfl rfl rfl] at h
      have hv : C.vertexSetoid (C.boundaryMate d) (C.next d) := by
        have := vertexSetoid_next_boundaryMate (d := C.boundaryMate d)
          (kind_boundaryMate_ne (by rw [hdk]; decide))
        rwa [boundaryMate_boundaryMate] at this
      refine htouch _ hm _ (hkind h) (Setoid.trans' _ hv ?_) h
      refine Relation.EqvGen.rel _ _ (Or.inl ?_)
      rw [C.next_apply (C.flip (C.next d)), C.flip_flip]
  have hT : ∀ d ∈ A, T.IsMarkedTail colR (z d) ∧ T.count (z d) = 0 := by
    intro d hd
    obtain ⟨hM, hf, ht, hh⟩ := hfree d hd
    obtain ⟨⟨hdm, hdk, hdc⟩, -, -⟩ := hmem d hd
    have hzk : (C.cut D).kind (z d) = .lake := (cut_kind D _).trans hdk
    have hc := (hB.isUnionDart_iff hzk hA.pushable hs hM hf).1
      ((hA.unionColour_iff hB hsep hs (x := ⟨d, 0⟩) hdk).1 hdc)
    have he : middleGap M T (z d) = ⟨z d, 0⟩ :=
      Place.ext_val rfl (by rw [hB.val_middleGap hzk, if_neg ht]; rfl)
    exact ⟨⟨(cut_mark D _).trans hdm, hzk, he ▸ hc⟩,
      (hB.count _ hzk).trans (markCount_eq_zero ht hh)⟩
  have h := hno (z '' A) ?_ ?_
  · exact Set.image_eq_empty.1 h
  · rintro _ ⟨d, hd, rfl⟩
    refine ⟨(hT d hd).1, (hT d hd).2, _, ⟨_, hpartner d hd, rfl⟩, fun e => ?_, ?_⟩
    · exact boundaryMate_ne (by rw [(hmem d hd).1.2.1]; decide) (hz e)
    · rw [← hsegmate d hd]
      exact (T.gapSetoid_iff_mateGap (by rw [(hT d hd).1.2.1]; decide)
        (kind_boundaryMate_ne (by rw [(hT d hd).1.2.1]; decide))).2
        (Or.inr (Place.ext_val rfl (by simp [val_mateGap, (hT d hd).2])))
  · rintro _ ⟨d, hd, rfl⟩
    convert heven d hd using 1
    refine (Nat.card_congr (Equiv.ofBijective
      (fun x : {e // e ∈ A ∧ C.vertexSetoid d e} =>
        (⟨z x.1, ⟨x.1, x.2.1, rfl⟩, vertexSetoid_seg_zero_iff.2 x.2.2⟩ :
          {e // e ∈ z '' A ∧ (C.cut D).vertexSetoid (z d) e}))
      ⟨fun x y e => Subtype.ext (hz (congrArg Subtype.val e)), fun x => ?_⟩)).symm
    obtain ⟨e, he, hee⟩ := x.2.1
    exact ⟨⟨e, he, vertexSetoid_seg_zero_iff.1 (hee ▸ x.2.2)⟩, Subtype.ext hee⟩

end IsAbsorbed

namespace IsAbsorbed

variable (hA : IsAbsorbed D M) (hD : D.IsDisc) (hsep : C.HasSeparateCaps)
  (hs : C.HasSteadyBridges) (hclosed : C.HasClosedMarks) (hcr : D.crossings ≤ 3)
include hA hD hsep hs hclosed hcr

/-- **The union with a trivial side of the parallel surface is a trivial side.** -/
theorem exists_isTrivialSide_of_trivial (hB : IsBesideColour D M T colR)
    (hR : T.IsTrivialSide colR) {q : Point T.count} (hq : (C.cut D).kind q.1 = .lake) :
    ∃ col, D.IsTrivialSide col ∧ ∀ x, D.halfColour M x = true → col x = true := by
  have hcol := hA.isColouring_unionColour hB hsep hs
  have hj := hA.joined_unionColour hB hsep hs hD hR.isDiscSide.1 fun _ => ⟨q, hq⟩
  refine ⟨_, hcol.isTrivialSide_of_no_circle hsep hclosed hcr ⟨hj, ?_⟩
    (hA.no_circle_unionColour hB hsep hs hR.no_circle),
    fun x hx => hA.unionColour_of_halfColour hB hsep hs hx⟩
  obtain ⟨-, -, p, hp⟩ := id hD
  have h₁ := hcol.innerVertices_add_faces_le hsep hp hj
  have h₂ := hA.card_gaps_le hB hsep hs
  have h₃ := hA.add_innerVertices_le hB hsep hs
  have h₄ := hA.add_faces_le hB hsep hs
  have h₅ := hA.euler
  have h₆ := hR.isDiscSide.2
  simp only [innerVertices] at h₁ h₃
  omega

/-- **The union with a trivial side of the lifted surface is a trivial side.** The side is away
from the points of the disc and from the pieces. -/
theorem exists_isTrivialSide_of_lift (hT : IsOnSegments T) {col₀ : Place (lift hT).count → Bool}
    (hcount : ∀ u, (C.cut D).kind u = .lake →
      T.count u = markCount (IsTailMark M) (IsHeadMark M) u)
    (harc : ∀ (h : (C.cut D).IsPushable M) (q : Point T.count), (C.cut D).kind q.1 = .lake →
      ∀ hq : q.2.1 < (pushoff h).count q.1,
        (T.arc q).1 = ((pushoff h).arc ⟨q.1, ⟨q.2.1, hq⟩⟩).1 ∧
        (T.arc q).2.1 = ((pushoff h).arc ⟨q.1, ⟨q.2.1, hq⟩⟩).2.1)
    (hR : (lift hT).IsTrivialSide col₀) {q : Point T.count} (hq : (C.cut D).kind q.1 = .lake)
    (hpoints : ∀ r : Point D.count, C.kind r.1 = .lake → col₀ (pointGap hT r) = false)
    (hpieces : ∀ s : SegGap T, D.halfColour M s.1 = true → col₀ (liftGap hT s) = false) :
    ∃ col, D.IsTrivialSide col ∧ ∀ x, D.halfColour M x = true → col x = true := by
  refine hA.exists_isTrivialSide_of_trivial hD hsep hs hclosed hcr
    ⟨hcount, harc, (isTrivialSide_cutColour hs hR hpoints).isColouring, fun u hu i => ?_,
      fun p i => cutColour_eq_false hT (u := .along p) rfl (by simp),
      fun p i => cutColour_eq_false hT (u := .beside p) rfl (by simp)⟩
    (isTrivialSide_cutColour hs hR hpoints) hq
  obtain ⟨v, rfl⟩ := (cutEquiv D).surjective u
  rcases v with x | p | p
  · exact (cutColour_cutGap hT ⟨x, i⟩).trans (hpieces ⟨x, i⟩ (decide_eq_true hu))
  · exact cutColour_eq_false hT (u := .along p) rfl (by simp)
  · exact cutColour_eq_false hT (u := .beside p) rfl (by simp)

/-- **The pieces with the regions beside them are a trivial side** when the parallel surface has
no point on a lake and the disc has an arc outside the pieces next to its copy. -/
theorem exists_isTrivialSide_of_no_point
    (hcount : ∀ u, (C.cut D).kind u = .lake →
      T.count u = markCount (IsTailMark M) (IsHeadMark M) u)
    (hnone : ∀ u, (C.cut D).kind u = .lake → T.count u = 0) {p : Point D.count}
    (hp : C.kind p.1 = .lake) (ha : cutEquiv D (.along p) ∉ M)
    (hb : cutEquiv D (.beside p) ∈ M) :
    ∃ col, D.IsTrivialSide col ∧ ∀ x, D.halfColour M x = true → col x = true := by
  have hempty : ∀ q : Point T.count, (C.cut D).kind q.1 ≠ .lake := fun q hq => by
    have := q.2.2
    have := hnone q.1 hq
    omega
  have hB : IsBesideColour D M T fun _ => false :=
    ⟨hcount, fun _ q hq => absurd hq (hempty q),
      ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun q hq => absurd hq (hempty q),
        fun q hq => absurd hq (hempty q)⟩,
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have he : IsEmpty (T.sideGaps fun _ => false) := ⟨fun g => Bool.false_ne_true g.2.2⟩
  have hcol := hA.isColouring_unionColour hB hsep hs
  have hj := hA.joined_unionColour hB hsep hs hD (fun g => isEmptyElim g) fun g => isEmptyElim g
  refine ⟨_, hcol.isTrivialSide_of_no_circle hsep hclosed hcr ⟨hj, ?_⟩
    (hA.no_circle_unionColour hB hsep hs fun A hA' _ =>
      Set.eq_empty_iff_forall_notMem.2 fun d hd => Bool.false_ne_true (hA' d hd).1.2.2),
    fun x hx => hA.unionColour_of_halfColour hB hsep hs hx⟩
  obtain ⟨-, -, q, hq⟩ := id hD
  have h₁ := hcol.innerVertices_add_faces_le hsep hq hj
  have h₂ := hA.card_gaps_le hB hsep hs
  have h₃ := hA.add_innerVertices_le hB hsep hs
  have h₄ := hA.add_one_faces_le hB hsep hs hp ha hb
  have h₅ := hA.euler
  have : IsEmpty (Quotient (T.gapSetoid.comap
      (Subtype.val : T.sideGaps (fun _ => false) → _))) := ⟨fun c => he.false c.out⟩
  have h₆ : Nat.card (Quotient (T.gapSetoid.comap
      (Subtype.val : T.sideGaps (fun _ => false) → _))) = 0 := Nat.card_of_isEmpty
  simp only [innerVertices] at h₁ h₃
  omega

end IsAbsorbed

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
