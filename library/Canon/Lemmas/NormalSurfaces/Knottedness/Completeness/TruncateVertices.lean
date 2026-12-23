/-
The vertices inside a side of the boundary and a truncation.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateColour
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeNull

/-!
# Vertices after truncation

The tail of each opened bridge is cut apart by the truncation: the vertices of the stage are those
of the truncated one, joined by a link for each bridge. These links run along paths, by the rank
of the chains of bridges. So inside a side the vertices grow by the short edges at it.

## Main definitions

* `PatternedComplex.truncTail`: an old dart at the tail of a dart after truncation, before it.

## Main results

* `PatternedComplex.IsOpenedStage.innerVertices_untruncGap`: the vertices inside a side.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {E : Fin C.size → Bool}

/-- An old dart whose tail is, before the truncation, that of a dart after it. -/
def truncTail : C.TruncDart E → Fin C.size
  | .old d => d
  | .side e => C.flip e.1
  | .across e => e.1
  | .back e => e.1

namespace IsTruncatable

variable (hE : C.IsTruncatable E)
include hE

/-- The vertices after truncation lie in those before it. -/
theorem vertexSetoid_truncTail {u v : C.TruncDart E}
    (h : (C.truncateSeamed hE).vertexSetoid (truncEquiv E u) (truncEquiv E v)) :
    C.vertexSetoid (truncTail u) (truncTail v) := by
  let π : Fin (C.truncateSeamed hE).size → Fin C.size := fun x =>
    truncTail ((truncEquiv E).symm x)
  suffices key : (C.truncateSeamed hE).vertexSetoid ≤ C.vertexSetoid.comap π by
    have h' : C.vertexSetoid (π (truncEquiv E u)) (π (truncEquiv E v)) := key h
    simpa [π] using h'
  have hrot : ∀ d, C.vertexSetoid d (C.rot d) := fun d => Relation.EqvGen.rel _ _ (Or.inl rfl)
  refine Setoid.eqvGen_le fun x y hxy => ?_
  obtain ⟨w, rfl⟩ := (truncEquiv E).surjective x
  rcases hxy with rfl | ⟨hk, rfl⟩
  · show C.vertexSetoid (π (truncEquiv E w)) (π _)
    rw [truncateSeamed_rot]
    simp only [π, symm_apply_apply]
    rcases w with d | e | e | e
    · by_cases hd : E d = true
      · simp only [truncFlip, dif_pos hd, truncNext, truncTail]
        exact Setoid.refl' _ _
      · rw [truncNext_truncFlip_old hE hd]
        split
        · exact Setoid.trans' _ (hrot d) (hrot _)
        · exact hrot d
    · by_cases hd : E (C.rot (C.next e.1)) = true
      · simp only [truncFlip, truncNext, dif_pos hd, truncTail]
        exact Setoid.trans' _ (hrot (C.flip e.1)) (hrot _)
      · simp only [truncFlip, truncNext, dif_neg hd, truncTail]
        exact hrot _
    · exact Setoid.trans' _ (hrot e.1) (hrot _)
    · simp only [truncFlip, truncNext, truncTail, C.flip_flip]
      exact Setoid.refl' _ _
  · show C.vertexSetoid (π (truncEquiv E w)) (π _)
    rw [truncateSeamed_kind] at hk
    rcases w with d | e | e | e
    · rw [hE.next_glue_old hk]
      simp only [π, symm_apply_apply, truncTail]
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩)
    · simp [truncKind] at hk
    · simp [truncKind] at hk
    · exact absurd hk (hE.third e.1 e.2)

/-- Every dart has an old dart at its tail. -/
theorem exists_old_vertexSetoid (v : Fin (C.truncateSeamed hE).size) :
    ∃ d, (C.truncateSeamed hE).vertexSetoid (truncEquiv E (.old d)) v := by
  obtain ⟨u, rfl⟩ := (truncEquiv E).surjective v
  have hrot : ∀ x, (C.truncateSeamed hE).vertexSetoid x ((C.truncateSeamed hE).rot x) := fun x =>
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hback : ∀ e : {d // E d = true}, (C.truncateSeamed hE).vertexSetoid
      (truncEquiv E (.old (C.rot e.1))) (truncEquiv E (.back e)) := fun e => by
    rw [← hE.rot_old_rot e.2]
    exact hrot _
  rcases u with d | e | e | e
  · exact ⟨d, Setoid.refl' _ _⟩
  · let f : {d // E d = true} := ⟨C.flip e.1, (hE.flip _).trans e.2⟩
    refine ⟨C.rot f.1, Setoid.trans' _ (hback f) ?_⟩
    have : (C.truncateSeamed hE).rot (truncEquiv E (.back f)) = truncEquiv E (.side e) := by
      rw [truncateSeamed_rot]
      simp [truncFlip, truncNext, f, C.flip_flip]
      rfl
    exact this ▸ hrot _
  · refine ⟨e.1, ?_⟩
    have : (C.truncateSeamed hE).rot (truncEquiv E (.old e.1)) = truncEquiv E (.across e) := by
      rw [truncateSeamed_rot]
      simp [truncFlip, truncNext, e.2]
      rfl
    exact this ▸ hrot _
  · exact ⟨_, hback e⟩

/-- The vertices before truncation are those after it, linked at the truncated tails. -/
theorem vertexSetoid_le_of_links {t : Setoid (Fin C.size)}
    (hs : (C.truncateSeamed hE).vertexSetoid.comap (fun d => truncEquiv E (.old d)) ≤ t)
    (hlink : ∀ e : {d // E d = true}, t (C.rot e.1) e.1) : C.vertexSetoid ≤ t := by
  have hrot : ∀ x, (C.truncateSeamed hE).vertexSetoid x ((C.truncateSeamed hE).rot x) := fun x =>
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  refine Setoid.eqvGen_le fun d y hdy => ?_
  rcases hdy with rfl | ⟨hk, rfl⟩
  · by_cases hd : E d = true
    · exact t.symm' (hlink ⟨d, hd⟩)
    by_cases h₂ : E (C.rot (C.rot d)) = true
    · refine t.trans' ?_ (hs (x := C.rot (C.rot d)) (y := C.rot d) ?_)
      · have := hlink ⟨_, h₂⟩
        simpa only [C.rot_rot_rot] using this
      · show (C.truncateSeamed hE).vertexSetoid _ _
        refine Setoid.trans' _ (hrot _) ?_
        rw [truncateSeamed_rot,
          show truncNext hE (truncFlip (.old (C.rot (C.rot d)))) = .across ⟨_, h₂⟩ by
            simp [truncFlip, h₂, truncNext]]
        refine Setoid.trans' _ (hrot _) ?_
        rw [truncateSeamed_rot]
        simp only [truncFlip, truncNext, C.rot_rot_rot]
        exact Setoid.refl' _ _
    · refine hs (x := d) (y := C.rot d) ?_
      show (C.truncateSeamed hE).vertexSetoid _ _
      have := hrot (truncEquiv E (.old d))
      rwa [truncateSeamed_rot, truncNext_truncFlip_old hE hd, dif_neg h₂] at this
  · refine hs (x := d) (y := C.next (C.glue d)) ?_
    show (C.truncateSeamed hE).vertexSetoid _ _
    refine Relation.EqvGen.rel _ _ (Or.inr ⟨?_, (hE.next_glue_old hk).symm⟩)
    rw [truncateSeamed_kind]
    exact hk

end IsTruncatable

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) {hE : C.IsTruncatable C.openBridge}
  (hend : ∀ d, C.openBridge (C.glue d) = true → C.kind (C.flip d) ≠ .glued →
    C.kind (C.rot (C.rot d)) ≠ .glued ∧ C.kind (C.rot (C.next d)) ≠ .glued)
  {P : (C.truncateSeamed hE).Pattern} (hs : P.IsStraight hE)
  {col : Place hs.untruncate.count → Bool} (hcol : hs.untruncate.IsColouring col)
include hC hend hcol

/-- A vertex of the boundary after truncation has one colour. -/
theorem apply_untruncGap_eq_of_vertexSetoid {v w : Fin (C.truncateSeamed hE).size}
    (hv : (C.truncateSeamed hE).kind v = .lake) (hw : (C.truncateSeamed hE).kind w = .lake)
    (h : (C.truncateSeamed hE).vertexSetoid v w) :
    col (P.untruncGap ⟨v, 0⟩) = col (P.untruncGap ⟨w, 0⟩) := by
  have hP := hC.isColouring_untruncGap hend hs hcol
  obtain ⟨-, -, -, -, hsep, hreg, -⟩ := hC.invariants_truncateSeamed hE
  refine eq_of_vertexSetoid_of_turn (f := fun d => col (P.untruncGap ⟨d, 0⟩)) hreg hsep
    (fun d hd => ?_) hv hw h
  rw [← hP.apply_mateGap (x := ⟨d, 0⟩) hd]
  refine ((congrArg (fun x => col (P.untruncGap x)) (Place.ext_val rfl rfl)).trans
    (hP.corner _ (hsep d hd))).trans ?_
  refine congrArg (fun x => col (P.untruncGap x)) (Place.ext_val rfl ?_)
  simp [Pattern.val_mateGap, P.count_boundaryMate]

/-- A vertex at a truncated tail is inside a side by the colour at the tail. -/
theorem exists_side_vertex_iff {e : Fin C.size} (he : C.openBridge e = true) {y : Fin C.size}
    (hy : y = e ∨ y = C.rot e) :
    (∃ v, (C.truncateSeamed hE).kind v = .lake ∧ col (P.untruncGap ⟨v, 0⟩) = true ∧
      (C.truncateSeamed hE).vertexSetoid (truncEquiv _ (.old y)) v) ↔ col ⟨e, 0⟩ = true := by
  obtain ⟨v₀, hk₀, hc₀, h₀⟩ : ∃ v₀, (C.truncateSeamed hE).kind v₀ = .lake ∧
      col (P.untruncGap ⟨v₀, 0⟩) = col ⟨e, 0⟩ ∧
      (C.truncateSeamed hE).vertexSetoid (truncEquiv _ (.old y)) v₀ := by
    have hrot : ∀ x, (C.truncateSeamed hE).vertexSetoid x ((C.truncateSeamed hE).rot x) :=
      fun x => Relation.EqvGen.rel _ _ (Or.inl rfl)
    rcases hy with rfl | rfl
    · refine ⟨truncEquiv _ (.across ⟨_, he⟩), truncate_kind hE (.across ⟨_, he⟩),
        congrArg col (P.untruncGap_acrossGap ⟨_, he⟩), ?_⟩
      have := hrot (truncEquiv C.openBridge (.old y))
      rwa [truncateSeamed_rot, show truncNext hE (truncFlip (.old y)) = .across ⟨y, he⟩ by
        simp [truncFlip, he, truncNext]] at this
    · refine ⟨truncEquiv _ (.back ⟨_, he⟩),
        (truncate_kind hE (.back ⟨_, he⟩)).trans (hC.kind_third _ he), ?_, ?_⟩
      · exact (congrArg col (P.untruncGap_backGap ⟨_, he⟩)).trans
          (hC.apply_bridge_tail hE hend hcol he).symm
      · rw [← hE.rot_old_rot he]
        exact hrot _
  refine ⟨fun ⟨v, hk, hc, h⟩ => ?_, fun h => ⟨v₀, hk₀, hc₀.trans h, h₀⟩⟩
  rw [← hc₀, ← hc]
  exact hC.apply_untruncGap_eq_of_vertexSetoid hend hs hcol hk₀ hk
    (Setoid.trans' _ (Setoid.symm' _ h₀) h)

/-- **Inside a side the vertices grow by the short edges at it.** -/
theorem innerVertices_untruncGap :
    P.innerVertices (fun x => col (P.untruncGap x)) = hs.untruncate.innerVertices col +
      Nat.card {e : {d // C.openBridge d = true} // col ⟨e.1, 0⟩ = true} := by
  classical
  set colP : Place P.count → Bool := fun x => col (P.untruncGap x)
  let W : Fin C.size → Prop := fun d => ∃ v, (C.truncateSeamed hE).kind v = .lake ∧
    colP ⟨v, 0⟩ = true ∧ (C.truncateSeamed hE).vertexSetoid (truncEquiv _ (.old d)) v
  let old : Fin C.size → Fin (C.truncateSeamed hE).size := fun d => truncEquiv C.openBridge (.old d)
  have hsr : (C.truncateSeamed hE).vertexSetoid.comap old ≤ C.vertexSetoid := fun {x y} h =>
    hE.vertexSetoid_truncTail (u := .old x) (v := .old y) h
  have hlink : ∀ e : {d // C.openBridge d = true}, C.vertexSetoid (C.rot e.1) e.1 := fun e =>
    Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
  have hW' : C.vertexSetoid ≤ Setoid.ker W := by
    refine hE.vertexSetoid_le_of_links (fun {x y} h => ?_) fun e => ?_
    · exact propext ⟨fun ⟨v, hk, hc, hv⟩ => ⟨v, hk, hc, Setoid.trans' _ (Setoid.symm' _ h) hv⟩,
        fun ⟨v, hk, hc, hv⟩ => ⟨v, hk, hc, Setoid.trans' _ h hv⟩⟩
    · exact propext ((hC.exists_side_vertex_iff hend hs hcol e.2 (Or.inr rfl)).trans
        (hC.exists_side_vertex_iff hend hs hcol e.2 (Or.inl rfl)).symm)
  obtain ⟨r, hr⟩ := hE.exists_rank
  have glued : ∀ {e : Fin C.size}, C.openBridge e = true → C.kind (C.rot e) = .glued :=
    fun he => hE.kind_rot_of_mem he
  have partner : ∀ {e : Fin C.size}, C.openBridge e = true →
      C.next (C.glue (C.rot e)) = C.glue (C.flip e) := fun {e} he => by
    have := C.next_glue_next (C.flip e) (hE.kind _ ((hE.flip e).trans he))
    rwa [C.flip_flip] at this
  have key := card_quotient_of_links C.vertexSetoid ((C.truncateSeamed hE).vertexSetoid.comap old)
    (fun e : {d // C.openBridge d = true} => C.rot e.1) (fun e => e.1) (fun e => r e.1) hsr hlink
    (fun t => hE.vertexSetoid_le_of_links)
    (fun i j h => by
      rcases hC.eq_or_eq_of_vertexSetoid_old hE (glued i.2) (hE.isSingle_old_rot i.2)
        (glued j.2) h with e | e
      · exact Subtype.ext (C.rot.injective e.symm)
      · rw [partner i.2] at e
        by_cases hb : C.openBridge (C.glue (C.flip i.1)) = true
        · exact absurd (e ▸ hb) (hE.rot_false j.2)
        · obtain ⟨h₁, -⟩ := hend (C.glue (C.flip i.1))
            (by rw [C.glue_glue]; exact (hE.flip _).trans i.2)
            (fun hg => by
              rcases hC.openBridge_glue_or hE ((hE.flip i.1).trans i.2) with h' | h'
              · exact hb h'
              · rw [h'] at hg; exact RegionKind.noConfusion hg)
          rw [← e, C.rot_rot_rot] at h₁
          exact absurd (hE.kind _ j.2) h₁)
    (fun i j h => by
      rcases hC.eq_or_eq_of_vertexSetoid_old hE (glued j.2) (hE.isSingle_old_rot j.2)
        (hE.kind _ i.2) (Setoid.symm' _ h) with e | e
      · exact absurd (e ▸ i.2) (hE.rot_false j.2)
      · rw [partner j.2] at e
        have hj : C.flip (C.glue i.1) = j.1 := by rw [e, C.glue_glue, C.flip_flip]
        have hb : C.openBridge (C.glue i.1) = true := by
          rw [← hE.flip, hj]; exact j.2
        exact hj ▸ hr i.1 i.2 hb)
    W (fun x y h hx => (show W x = W y from hW' h).mp hx)
  have hR : hs.untruncate.innerVertices col =
      Nat.card (Quotient (C.vertexSetoid.comap (Subtype.val : {d // W d} → Fin C.size))) := by
    rw [Pattern.innerVertices, Nat.card_congr (Setoid.comapQuotientEquiv _ C.vertexSetoid),
      Nat.card_congr (Setoid.comapQuotientEquiv _ C.vertexSetoid)]
    refine Nat.card_congr (Equiv.setCongr (Set.ext fun q => ⟨?_, ?_⟩))
    · rintro ⟨⟨d, hd, hc⟩, rfl⟩
      exact ⟨⟨d, truncEquiv _ (.old d), (truncate_kind hE (.old d)).trans hd,
        (congrArg col (P.untruncGap_truncPlace ⟨d, 0⟩)).trans hc, Setoid.refl' _ _⟩, rfl⟩
    · rintro ⟨⟨d, v, hk, hc, hv⟩, rfl⟩
      obtain ⟨u, rfl⟩ := (truncEquiv C.openBridge).surjective v
      have hk' : truncKind u = .lake := (truncate_kind hE u).symm.trans hk
      have hrel := hE.vertexSetoid_truncTail hv
      -- the lake dart at the tail of an opened bridge
      have third : ∀ e : Fin C.size, C.openBridge e = true → col ⟨e, 0⟩ = true →
          C.vertexSetoid d e → ∃ x : {x // C.kind x = .lake ∧ col ⟨x, 0⟩ = true},
            (⟦x.1⟧ : Quotient C.vertexSetoid) = ⟦d⟧ := fun e he hce hde =>
        ⟨⟨C.rot (C.rot e), hC.kind_third e he,
          (hC.apply_bridge_tail hE hend hcol he).symm.trans hce⟩,
          Quotient.sound (Setoid.symm' _ (Setoid.trans' _ hde (Setoid.trans' _
            (Relation.EqvGen.rel _ _ (Or.inl rfl)) (Relation.EqvGen.rel _ _ (Or.inl rfl)))))⟩
      rcases u with x | e | e | e
      · exact ⟨⟨x, hk', (congrArg col (P.untruncGap_truncPlace ⟨x, 0⟩)).symm.trans hc⟩,
          Quotient.sound (Setoid.symm' _ hrel)⟩
      · have hf : C.openBridge (C.flip e.1) = true := (hE.flip _).trans e.2
        refine third (C.flip e.1) hf ?_ hrel
        have hcs : hs.untruncate.gapSetoid ⟨e.1, Fin.last _⟩
            (hs.untruncate.flipGap ⟨e.1, Fin.last _⟩) := Relation.EqvGen.rel _ _ (Or.inl rfl)
        rw [show (⟨C.flip e.1, 0⟩ : Place hs.untruncate.count) =
          hs.untruncate.flipGap ⟨e.1, Fin.last _⟩ from Place.ext_val rfl (Nat.sub_self _).symm,
          ← hcol.segment _ _ hcs, ← P.untruncGap_flipGap (z := ⟨e.1, Fin.last _⟩) e.2]
        refine Eq.trans ?_ hc
        refine congrArg colP (Place.ext_val (P.fst_flipGap_truncPlace (z := ⟨e.1, _⟩) e.2) ?_)
        exact Nat.sub_self _
      · exact third e.1 e.2 ((congrArg col (P.untruncGap_acrossGap e)).symm.trans hc) hrel
      · exact third e.1 e.2 ((hC.apply_bridge_tail hE hend hcol e.2).trans
          ((congrArg col (P.untruncGap_backGap e)).symm.trans hc)) hrel
  have hP : P.innerVertices colP = Nat.card (Quotient
      (((C.truncateSeamed hE).vertexSetoid.comap old).comap
        (Subtype.val : {d // W d} → Fin C.size))) := by
    rw [Pattern.innerVertices,
      Nat.card_congr (Setoid.comapQuotientEquiv _ (C.truncateSeamed hE).vertexSetoid)]
    refine (Nat.card_congr (Equiv.setCongr (Set.ext fun q => ⟨?_, ?_⟩))).trans
      (Nat.card_congr (Setoid.comapQuotientEquiv (old ∘ Subtype.val)
        (C.truncateSeamed hE).vertexSetoid)).symm
    · rintro ⟨⟨v, hk, hc⟩, rfl⟩
      obtain ⟨d, hd⟩ := hE.exists_old_vertexSetoid v
      exact ⟨⟨d, v, hk, hc, hd⟩, Quotient.sound hd⟩
    · rintro ⟨⟨d, v, hk, hc, hd⟩, rfl⟩
      exact ⟨⟨v, hk, hc⟩, Quotient.sound (Setoid.symm' _ hd)⟩
  rw [hP, hR, ← key]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun e =>
    hC.exists_side_vertex_iff hend hs hcol e.2 (Or.inr rfl)))

end IsOpenedStage

end NormalSurfaces.Knottedness.PatternedComplex
