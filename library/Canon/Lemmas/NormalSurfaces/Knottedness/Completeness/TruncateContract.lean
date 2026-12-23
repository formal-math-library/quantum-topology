/-
Straight discs in truncated stages have trivial boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateSide
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SideBranch

/-!
# Contracting the truncated bridges

A straight disc of a truncated stage is a disc of the stage with as many crossings, so one side of
its boundary is trivial when the stage is useful. Carried to the truncated stage this side is
still a disc, and it holds no marked circle: the short edges alone make none, as they run along
paths, and a circle gives one of the stage by leaving them out.

## Main results

* `PatternedComplex.IsOpenedStage.hasTrivialBoundary_of_isStraight`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) {hE : C.IsTruncatable C.openBridge}
  (hend : ∀ d, C.openBridge (C.glue d) = true → C.kind (C.flip d) ≠ .glued →
    C.kind (C.rot (C.rot d)) ≠ .glued ∧ C.kind (C.rot (C.next d)) ≠ .glued)
  {P : (C.truncateSeamed hE).Pattern} (hs : P.IsStraight hE)
  {col : Place hs.untruncate.count → Bool}
include hC hend

omit hend in
/-- The partner of a dart of a marked circle after truncation is the flipped one. -/
theorem flip_mem_of_circle {A : Set (Fin (C.truncateSeamed hE).size)}
    {colP : Place P.count → Bool}
    (hA : ∀ d ∈ A, P.IsMarkedTail colP d ∧ P.count d = 0 ∧
      ∃ e ∈ A, e ≠ d ∧ P.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩)
    {d : Fin (C.truncateSeamed hE).size} (hd : d ∈ A) : (C.truncateSeamed hE).flip d ∈ A := by
  obtain ⟨⟨hm, hk, -⟩, -, e, he, hne, hrel⟩ := hA d hd
  have hf := (hC.marksOnSeams_truncateSeamed hE hm).2
  have hd' : (C.truncateSeamed hE).kind d ≠ .glued := by rw [hk]; decide
  rcases (P.gapSetoid_iff_mateGap (x := ⟨d, 0⟩) (y := ⟨e, 0⟩) hd'
    (by rw [(hA e he).1.2.1]; decide)).1 hrel with h | h
  · exact absurd (congrArg Sigma.fst h) hne
  · rw [← boundaryMate_eq_flip hd' (by rw [hf]; decide)]
    have h' : e = (C.truncateSeamed hE).boundaryMate d := congrArg Sigma.fst h
    exact h' ▸ he

/-- A circle of marks after truncation has an old dart. -/
theorem exists_old_mem_of_circle {A : Set (Fin (C.truncateSeamed hE).size)}
    {colP : Place P.count → Bool}
    (hA : ∀ d ∈ A, P.IsMarkedTail colP d ∧ P.count d = 0 ∧
      ∃ e ∈ A, e ≠ d ∧ P.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩)
    (heven : ∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ (C.truncateSeamed hE).vertexSetoid d e}))
    (hne : A.Nonempty) : ∃ d, truncEquiv C.openBridge (.old d) ∈ A := by
  classical
  by_contra hold
  simp only [not_exists] at hold
  obtain ⟨r, hr⟩ := hE.exists_rank
  have hflip : ∀ u, truncEquiv C.openBridge u ∈ A →
      truncEquiv C.openBridge (truncFlip u) ∈ A := fun u hu => by
    have := hC.flip_mem_of_circle hA hu
    rwa [truncateSeamed_flip] at this
  have hacross : ∀ e : {d // C.openBridge d = true},
      truncEquiv C.openBridge (.across e) ∉ A := by
    suffices ∀ n, ∀ e : {d // C.openBridge d = true}, r e.1 = n →
        truncEquiv C.openBridge (.across e) ∉ A from fun e => this _ e rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e hn hmem
      have hk := hE.kind e.1 e.2
      have hrot : (C.truncateSeamed hE).rot (truncEquiv C.openBridge (.old e.1)) =
          truncEquiv C.openBridge (.across e) := by
        rw [truncateSeamed_rot]
        simp [truncFlip, truncNext, e.2]
        rfl
      set v := truncEquiv C.openBridge (.across e)
      have hve : (C.truncateSeamed hE).vertexSetoid (truncEquiv C.openBridge (.old e.1)) v :=
        Relation.EqvGen.rel _ _ (Or.inl hrot.symm)
      -- an even number of darts: another one at the vertex
      obtain ⟨x, hx, hxv, hxne⟩ : ∃ x, x ∈ A ∧ (C.truncateSeamed hE).vertexSetoid v x ∧ x ≠ v := by
        by_contra hall
        simp only [not_exists, not_and, not_not] at hall
        have h1 : Nat.card {x // x ∈ A ∧ (C.truncateSeamed hE).vertexSetoid v x} = 1 :=
          Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext
            ((hall a.1 a.2.1 a.2.2).trans (hall b.1 b.2.1 b.2.2).symm)⟩,
            ⟨⟨v, hmem, Setoid.refl' _ _⟩⟩⟩
        exact Nat.not_even_one (h1 ▸ heven v hmem)
      rcases hC.eq_or_eq_of_mark_old hE hk (hE.isSingle_old e.2) (hA x hx).1.1
        (Setoid.trans' _ hve hxv) with h | h
      · exact hxne (h.trans hrot)
      · have hy : C.next (C.glue e.1) = C.rot (C.flip (C.glue e.1)) := rfl
        rw [hy] at h
        by_cases hb : C.openBridge (C.glue e.1) = true
        · have hσ : C.openBridge (C.flip (C.glue e.1)) = true := (hE.flip _).trans hb
          rw [hE.rot_old_rot hσ] at h
          exact ih _ (hn ▸ hr e.1 e.2 hb) ⟨_, hσ⟩ rfl (hflip (.back ⟨_, hσ⟩) (h ▸ hx))
        · have hl := (hC.openBridge_glue_or hE e.2).resolve_left hb
          obtain ⟨-, h₂⟩ := hend (C.glue e.1) (by rw [C.glue_glue]; exact e.2)
            (by rw [hl]; decide)
          rw [hy] at h₂
          have h₁ : ¬ C.openBridge (C.rot (C.flip (C.glue e.1))) = true := fun h₁ => by
            have := hE.kind _ ((hE.flip _).trans h₁)
            rw [← kind_rot] at this
            exact h₂ this
          have h₃ : ¬ C.openBridge (C.rot (C.rot (C.rot (C.flip (C.glue e.1))))) = true :=
            fun h₃ => by
              rw [C.rot_rot_rot] at h₃
              rw [hE.kind _ h₃] at hl
              exact RegionKind.noConfusion hl
          rw [truncateSeamed_rot, truncNext_truncFlip_old hE h₁, dif_neg h₃] at h
          exact hold _ (h ▸ hx)
  obtain ⟨v, hv⟩ := hne
  obtain ⟨u, rfl⟩ := (truncEquiv C.openBridge).surjective v
  obtain ⟨⟨hm, -⟩, -⟩ := hA _ hv
  rw [truncateSeamed_mark] at hm
  rcases u with d | e | e | e
  · exact hold d hv
  · simp [truncSeamMark] at hm
  · exact hacross e hv
  · exact hacross e (hflip _ hv)

variable (hcol : hs.untruncate.IsColouring col)
include hcol

omit hC hend hcol in
/-- An old dart is a marked tail on the side exactly when it was. -/
theorem isMarkedTail_truncTail {d : Fin C.size} :
    P.IsMarkedTail (fun x => col (P.untruncGap x)) (truncEquiv C.openBridge (.old d)) ↔
      hs.untruncate.IsMarkedTail col d := by
  refine and_congr (Iff.of_eq (congrArg (· = true) (truncateSeamed_mark hE (.old d))))
    (and_congr (Iff.of_eq (congrArg (· = RegionKind.lake) (truncate_kind hE (.old d)))) ?_)
  exact Iff.of_eq (congrArg (· = true) (congrArg col (P.untruncGap_truncPlace ⟨d, 0⟩)))

omit hcol in
/-- **No marked circle lies in the side after truncation.** -/
theorem no_circle_untruncGap (ht : hs.untruncate.IsTrivialSide col)
    (A : Set (Fin (C.truncateSeamed hE).size))
    (hA : ∀ d ∈ A, P.IsMarkedTail (fun x => col (P.untruncGap x)) d ∧ P.count d = 0 ∧
      ∃ e ∈ A, e ≠ d ∧ P.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩)
    (heven : ∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ (C.truncateSeamed hE).vertexSetoid d e})) :
    A = ∅ := by
  classical
  let A' : Set (Fin C.size) := {d | truncEquiv C.openBridge (.old d) ∈ A}
  suffices A' = ∅ by
    by_contra hne
    obtain ⟨d, hd⟩ :=
      hC.exists_old_mem_of_circle hend hA heven (Set.nonempty_iff_ne_empty.2 hne)
    exact (Set.eq_empty_iff_forall_notMem.1 this d) hd
  refine ht.no_circle A' (fun d hd => ?_) fun d hd => ?_
  · obtain ⟨hm, hc, -⟩ := hA _ hd
    have hm' := (isMarkedTail_truncTail hs).1 hm
    have hlake := hC.marksOnSeams d hm'.1
    have hnE : ¬ C.openBridge d = true := fun h => by
      rw [hE.kind d h] at hlake
      exact RegionKind.noConfusion hlake.1
    have hc' : hs.untruncate.count d = 0 := hc
    refine ⟨hm', hc', C.flip d, ?_, C.flip_ne d, Relation.EqvGen.rel _ _ (Or.inl ?_)⟩
    · have := hC.flip_mem_of_circle hA hd
      rw [truncateSeamed_flip, truncFlip, dif_neg hnE] at this
      exact this
    · refine Place.ext_val rfl ?_
      show 0 = hs.untruncate.count d - 0
      rw [hc']
  · let π : Fin (C.truncateSeamed hE).size → Fin C.size := fun v =>
      truncTail ((truncEquiv C.openBridge).symm v)
    have hπ : ∀ u, π (truncEquiv C.openBridge u) = truncTail u := fun u =>
      congrArg truncTail ((truncEquiv C.openBridge).symm_apply_apply u)
    let S := Finset.univ.filter fun v => v ∈ A ∧ C.vertexSetoid d (π v)
    have hmem : ∀ v, v ∈ S ↔ v ∈ A ∧ C.vertexSetoid d (π v) := fun v =>
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))
    have hS : ∀ u, truncEquiv C.openBridge u ∈ S ↔
        truncEquiv C.openBridge u ∈ A ∧ C.vertexSetoid d (truncTail u) := fun u => by
      rw [← hπ u]
      exact hmem _
    have hSeven : Even S.card := by
      rw [Finset.card_eq_sum_card_image
        (fun v => (⟦v⟧ : Quotient (C.truncateSeamed hE).vertexSetoid)) S]
      refine Finset.even_sum _ fun q hq => ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have h := heven v hv.1
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      refine (congrArg Even (congrArg Finset.card (Finset.ext fun w => ?_))).mpr h
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
      refine ⟨fun ⟨⟨hw, _⟩, hwv⟩ => ⟨hw, Setoid.symm' _ hwv⟩, fun ⟨hw, hvw⟩ =>
        ⟨⟨hw, Setoid.trans' _ hv.2 ?_⟩, Setoid.symm' _ hvw⟩⟩
      obtain ⟨a, rfl⟩ := (truncEquiv C.openBridge).surjective v
      obtain ⟨b, rfl⟩ := (truncEquiv C.openBridge).surjective w
      rw [hπ, hπ]
      exact hE.vertexSetoid_truncTail hvw
    let Old := {x // x ∈ A' ∧ C.vertexSetoid d x}
    let Seam := {e : {x // C.openBridge x = true} //
      truncEquiv C.openBridge (.across e) ∈ A ∧ C.vertexSetoid d e.1}
    have hflip : ∀ u, truncEquiv C.openBridge u ∈ A →
        truncEquiv C.openBridge (truncFlip u) ∈ A := fun u hu => by
      have := hC.flip_mem_of_circle hA hu
      rwa [truncateSeamed_flip] at this
    let g : Old ⊕ Seam × Bool → {v // v ∈ S} := fun x => match x with
      | .inl x => ⟨truncEquiv C.openBridge (.old x.1), (hS _).2 x.2⟩
      | .inr (e, true) => ⟨truncEquiv C.openBridge (.across e.1), (hS _).2 e.2⟩
      | .inr (e, false) =>
        ⟨truncEquiv C.openBridge (.back e.1), (hS _).2 ⟨hflip _ e.2.1, e.2.2⟩⟩
    have hg : Bijective g := by
      refine ⟨?_, fun v => ?_⟩
      · rintro (x | ⟨e, _ | _⟩) (y | ⟨f, _ | _⟩) h <;>
          have h' := (truncEquiv C.openBridge).injective (congrArg Subtype.val h) <;>
          simp only [reduceCtorEq, TruncDart.old.injEq, TruncDart.back.injEq,
            TruncDart.across.injEq] at h'
        · exact congrArg Sum.inl (Subtype.ext h')
        · rw [Subtype.ext h']
        · rw [Subtype.ext h']
      · obtain ⟨v, hv⟩ := v
        obtain ⟨u, rfl⟩ := (truncEquiv C.openBridge).surjective v
        replace hv := (hS u).1 hv
        rcases u with x | e | e | e
        · exact ⟨.inl ⟨x, hv⟩, rfl⟩
        · obtain ⟨⟨hm, -⟩, -⟩ := hA _ hv.1
          rw [truncateSeamed_mark] at hm
          simp [truncSeamMark] at hm
        · exact ⟨.inr (⟨e, hv⟩, true), rfl⟩
        · exact ⟨.inr (⟨e, hflip _ hv.1, hv.2⟩, false), rfl⟩
    have hcard := Nat.card_eq_of_bijective g hg
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_eq_fintype_card (α := {v // v ∈ S}), Fintype.card_coe] at hcard
    rw [← hcard, Nat.even_add] at hSeven
    exact hSeven.2 ⟨Nat.card Seam, by omega⟩

end IsOpenedStage

/-- **A straight disc of a truncated useful stage has trivial boundary.** -/
theorem IsOpenedStage.hasTrivialBoundary_of_isStraight (hC : C.IsOpenedStage)
    (hE : C.IsTruncatable C.openBridge)
    (hend : ∀ d, C.openBridge (C.glue d) = true → C.kind (C.flip d) ≠ .glued →
      C.kind (C.rot (C.rot d)) ≠ .glued ∧ C.kind (C.rot (C.next d)) ≠ .glued)
    (hu : C.IsUseful) {P : (C.truncateSeamed hE).Pattern} (hs : P.IsStraight hE) (hP : P.IsDisc)
    (hcr : P.crossings ≤ 3) : P.HasTrivialBoundary := by
  obtain ⟨col, ht⟩ := hu hs.untruncate (hC.isDisc_untruncate hs hP)
    (hs.crossings_untruncate.trans_le hcr)
  have hcol := ht.isColouring
  obtain ⟨-, -, -, -, hsep, -, -, -, hM⟩ := hC.invariants_truncateSeamed hE
  obtain ⟨hconn, hχ⟩ := Pattern.isDiscSide_iff.1 ht.isDiscSide
  refine ⟨_, (hC.isColouring_untruncGap hend hs hcol).isTrivialSide_of_no_circle hsep hM hcr
    (Pattern.isDiscSide_iff.2 ⟨hC.sideJoined_untruncGap hend hs hcol hconn, ?_⟩)
    (hC.no_circle_untruncGap hend hs ht)⟩
  have h₁ := hC.segments_add_faces_untruncGap hend hs hcol
  have h₂ := hC.innerVertices_untruncGap hend hs hcol
  unfold Pattern.sideEuler at hχ ⊢
  omega

end NormalSurfaces.Knottedness.PatternedComplex
