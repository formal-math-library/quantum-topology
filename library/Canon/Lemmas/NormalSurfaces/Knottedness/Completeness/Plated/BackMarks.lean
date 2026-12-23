/-
The marked edges of a colouring brought down to the complex with plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.BackFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.BackVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.PatternGraph

/-!
# The marks of a colouring below

A marked edge of the complex with plates lifts to the darts of its path, all marked and, at their
tails, of the colour of the edge, and an edge without points to edges without points. So a vertex
that branches below branches at its heads, and a circle below lifts to one. A side with at most one
branching vertex and without marked circles therefore comes down to such a side.

## Main results

* `PatternedComplex.CollapseSetting.Refinements.IsLift.branch_unique_downColour`,
  `PatternedComplex.CollapseSetting.Refinements.IsLift.no_circle_downColour`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements

open Equiv PlateData

variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D} {R : S.Refinements}
  {P : (C.plated D).Pattern} {hP g : Place P.count → ℤ} {Q : ∀ k, (S.part k).Pattern}
  {H G : ∀ k, Place (Q k).count → ℤ} {T : C.Pattern} {col : Place T.count → Bool}

/-- A lake that is not hidden is marked as the dart below it. -/
theorem mark_below {d : Fin C.size} (hd : C.kind d = .lake) (hh : ¬ R.IsHidden d) :
    (C.plated D).mark (R.below d) = C.mark d := by
  rcases R.not_isHidden_cases hd hh with ⟨hv, e⟩ | ⟨k, a, ha, x, hxa, hx, hxm, rfl⟩
  · rw [e, S.mark_outside hv]
  · rw [R.below_emb ha hxa, R.mark_path k a ha x hxa hx hxm]

namespace IsLift

variable (hT : R.IsLift P hP g Q H G T)
include hT

/-- Over a dart without points the darts that are not hidden have none. -/
theorem count_eq_zero {d : Fin C.size} (hd : C.kind d = .lake) (hh : ¬ R.IsHidden d)
    (h0 : P.count (R.below d) = 0) : T.count d = 0 := by
  rcases R.not_isHidden_cases hd hh with ⟨hv, -⟩ | ⟨k, a, ha, x, hxa, hx, -, rfl⟩
  · rw [← (hT.val_projGap (x := (⟨d, 0⟩ : Place T.count)) hv).2,
      hT.fst_projGap (x := (⟨d, 0⟩ : Place T.count)) hd hh, h0]
  · rw [R.below_emb ha hxa] at h0
    rw [hT.glued.count_emb, (hT.pushed k).count_lake _ hx.1,
      (R.isRefinement k).refCount_rim ha hxa, h0, ite_self]

/-- Below the gap at the tail of a head lies that of its dart. -/
theorem projGap_of_isHead {d : Fin C.size} (hd : R.IsHead d) :
    R.projGap P hP d 0 = ⟨R.below d, 0⟩ := by
  obtain ⟨-, hk | ⟨k, a, ha, x, hx, rfl⟩⟩ := hd
  · obtain ⟨h₁, h₂⟩ :=
      projGap_of_mem (R := R) (hP := hP) (x := (⟨d, 0⟩ : Place T.count)) hT.glued.count_old hk
    exact Place.ext_val (h₁.trans (R.below_of_mem hk).symm) h₂
  · have hmem := List.mem_of_mem_head? hx
    have h : R.projGap P hP (S.emb k x) 0 = (⟨a, 0⟩ : Place P.count) := by
      rw [projGap, S.byPart_emb, (R.isRefinement k).refGap_rim ha hmem,
        (R.isRefinement k).startGap_eq ha hmem, if_pos (Or.inl hx)]
      split_ifs
      · exact Place.ext_val rfl (Nat.zero_min _)
      · rfl
    rw [h]
    exact Place.ext_val (R.below_emb ha hmem).symm rfl

variable (hsep : C.HasSeparateCaps) (hc : T.IsColouring col)
include hsep hc

/-- A head is marked at its tail as the dart below it. -/
theorem isMarkedTail_below_iff {d : Fin C.size} (hd : R.IsHead d) :
    P.IsMarkedTail (R.downColour P hP col) (R.below d) ↔ T.IsMarkedTail col d := by
  have h := hT.downColour_projGap hsep hc (x := (⟨d, 0⟩ : Place T.count)) hd.1
  rw [show R.projGap P hP d (0 : Fin (T.count d + 1)).1 = (⟨R.below d, 0⟩ : Place P.count) from
    hT.projGap_of_isHead hd] at h
  rw [Pattern.IsMarkedTail, Pattern.IsMarkedTail, R.kind_below hd.1 (hd.not_isHidden R),
    mark_below hd.1 (hd.not_isHidden R), h, hd.1]

/-- **The lift of a marked dart without points**: it is marked at its tail. -/
theorem isMarkedTail_of_count {d : Fin C.size} (hd : C.kind d = .lake) (hh : ¬ R.IsHidden d)
    (h : P.IsMarkedTail (R.downColour P hP col) (R.below d)) (h0 : P.count (R.below d) = 0) :
    T.IsMarkedTail col d := by
  obtain ⟨hm, -, hcol⟩ := h
  refine ⟨(mark_below hd hh).symm.trans hm, hd, ?_⟩
  rw [← hT.downColour_projGap hsep hc (x := (⟨d, 0⟩ : Place T.count)) hd, ← hcol]
  refine congrArg _ (Place.ext_val (hT.fst_projGap (x := (⟨d, 0⟩ : Place T.count)) hd hh) ?_)
  have := (R.projGap P hP d 0).2.2
  have hf : P.count (R.projGap P hP d 0).1 = 0 := by
    rw [show (R.projGap P hP d 0).1 = R.below d from
      hT.fst_projGap (x := (⟨d, 0⟩ : Place T.count)) hd hh, h0]
  simp only [Fin.val_zero]
  omega

variable (hreg : C.HasRegularVertices) (hregD : (C.plated D).HasRegularVertices)
include hreg hregD

omit hT hc in
/-- Heads are at one vertex exactly when the darts below are. -/
theorem vertexSetoid_below_iff {d e : Fin C.size} (hd : R.IsHead d) (he : R.IsHead e) :
    C.vertexSetoid d e ↔ (C.plated D).vertexSetoid (R.below d) (R.below e) := by
  rw [← sameCycle_turn_iff_vertexSetoid hreg (by rw [hd.1]; decide) (by rw [he.1]; decide),
    R.sameCycle_below_iff hsep hd he,
    sameCycle_turn_iff_vertexSetoid hregD
      (by rw [R.kind_below hd.1 (hd.not_isHidden R)]; decide)
      (by rw [R.kind_below he.1 (he.not_isHidden R)]; decide)]

/-- A vertex that branches below branches at its heads. -/
theorem isBranch_of_below {d : Fin C.size} (hd : R.IsHead d)
    (h : P.IsBranch (R.downColour P hP col) (R.below d)) : T.IsBranch col d := by
  classical
  refine ⟨(hT.isMarkedTail_below_iff hsep hc hd).1 h.1, h.2.trans ?_⟩
  refine Nat.card_le_card_of_injective (fun b => ⟨(R.exists_isHead b.2.1.2.1).choose, ?_, ?_⟩) ?_
  · obtain ⟨hf, hb⟩ := (R.exists_isHead b.2.1.2.1).choose_spec
    exact (hT.isMarkedTail_below_iff hsep hc hf).1 (hb.symm ▸ b.2.1)
  · obtain ⟨hf, hb⟩ := (R.exists_isHead b.2.1.2.1).choose_spec
    exact (vertexSetoid_below_iff hsep hreg hregD hd hf).2 (hb.symm ▸ b.2.2)
  · intro b b' e
    refine Subtype.ext ?_
    rw [← (R.exists_isHead b.2.1.2.1).choose_spec.2, ← (R.exists_isHead b'.2.1.2.1).choose_spec.2]
    exact congrArg R.below (congrArg Subtype.val e)

/-- **At most one vertex branches below.** -/
theorem branch_unique_downColour
    (hu : ∀ d e, T.IsBranch col d → T.IsBranch col e → C.vertexSetoid d e)
    {a b : Fin (C.plated D).size} (ha : P.IsBranch (R.downColour P hP col) a)
    (hb : P.IsBranch (R.downColour P hP col) b) : (C.plated D).vertexSetoid a b := by
  obtain ⟨d, hd, rfl⟩ := R.exists_isHead ha.1.2.1
  obtain ⟨e, he, rfl⟩ := R.exists_isHead hb.1.2.1
  exact (vertexSetoid_below_iff hsep hreg hregD hd he).1 (hu d e
    (hT.isBranch_of_below hsep hc hreg hregD hd ha)
    (hT.isBranch_of_below hsep hc hreg hregD he hb))

/-- **No marked circle lies below.** -/
theorem no_circle_downColour
    (hno : ∀ A : Set (Fin C.size), (∀ d ∈ A, T.IsMarkedTail col d ∧ T.count d = 0 ∧
        ∃ e ∈ A, e ≠ d ∧ T.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩) →
      (∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ C.vertexSetoid d e})) → A = ∅)
    (A : Set (Fin (C.plated D).size))
    (hA : ∀ a ∈ A, P.IsMarkedTail (R.downColour P hP col) a ∧ P.count a = 0 ∧
      ∃ b ∈ A, b ≠ a ∧ P.gapSetoid ⟨a, 0⟩ ⟨b, 0⟩)
    (heven : ∀ a ∈ A, Even (Nat.card {b // b ∈ A ∧ (C.plated D).vertexSetoid a b})) :
    A = ∅ := by
  classical
  -- with a dart the circle has its mate
  have hmate : ∀ a ∈ A, (C.plated D).boundaryMate a ∈ A := fun a ha => by
    obtain ⟨⟨-, hk, -⟩, -, b, hb, hne, hg⟩ := hA a ha
    obtain ⟨⟨-, hkb, -⟩, -, -⟩ := hA b hb
    rcases (P.gapSetoid_iff_mateGap (by rw [hk]; decide) (by rw [hkb]; decide)).1 hg with e | e
    · exact absurd (congrArg Sigma.fst e) hne
    · have e' : b = (C.plated D).boundaryMate a :=
        (congrArg Sigma.fst e).trans (P.fst_mateGap _)
      exact e' ▸ hb
  let A' : Set (Fin C.size) := {d | C.kind d = .lake ∧ ¬ R.IsHidden d ∧ R.below d ∈ A}
  suffices hempty : A' = ∅ by
    refine Set.eq_empty_iff_forall_notMem.2 fun a ha => ?_
    obtain ⟨d, hd, rfl⟩ := R.exists_isHead (hA a ha).1.2.1
    exact Set.eq_empty_iff_forall_notMem.1 hempty d ⟨hd.1, hd.not_isHidden R, ha⟩
  refine hno A' (fun d ⟨hd, hh, hda⟩ => ?_) fun d ⟨hd, hh, hda⟩ => ?_
  · obtain ⟨hm, h0, -⟩ := hA _ hda
    obtain ⟨hh', hb⟩ := R.below_boundaryMate hd hh
    have h0' := hT.count_eq_zero hd hh h0
    refine ⟨hT.isMarkedTail_of_count hsep hc hd hh hm h0, h0', C.boundaryMate d,
      ⟨hsep d hd, hh', hb ▸ hmate _ hda⟩, boundaryMate_ne (by rw [hd]; decide), ?_⟩
    refine (T.gapSetoid_iff_mateGap (by rw [hd]; decide)
      (kind_boundaryMate_ne (by rw [hd]; decide))).2 (Or.inr ?_)
    exact Place.ext_val rfl (by simp [Pattern.val_mateGap, h0'])
  · by_cases hhead : R.IsHead d
    · -- at a head the numbers are those below
      have hheads : ∀ {e}, e ∈ A' → C.vertexSetoid d e → R.IsHead e := fun {e} he hde =>
        hhead.of_sameCycle R hsep ((sameCycle_turn_iff_vertexSetoid hreg
          (by rw [hd]; decide) (by rw [he.1]; decide)).2 hde) he.2.1
      convert heven _ hda using 1
      refine Nat.card_congr (Equiv.ofBijective
        (fun e => (⟨R.below e.1, e.2.1.2.2,
          (vertexSetoid_below_iff hsep hreg hregD hhead (hheads e.2.1 e.2.2)).1 e.2.2⟩ :
            {b // b ∈ A ∧ (C.plated D).vertexSetoid (R.below d) b})) ⟨fun e e' h => ?_,
          fun b => ?_⟩)
      · exact Subtype.ext ((hheads e.2.1 e.2.2).eq_of_below R (hheads e'.2.1 e'.2.2)
          (congrArg Subtype.val h))
      · obtain ⟨f, hf, hfb⟩ := R.exists_isHead (hA b.1 b.2.1).1.2.1
        exact ⟨⟨f, ⟨hf.1, hf.not_isHidden R, hfb ▸ b.2.1⟩,
          (vertexSetoid_below_iff hsep hreg hregD hhead hf).2 (hfb ▸ b.2.2)⟩, Subtype.ext hfb⟩
    · -- inside a path two darts meet
      obtain ⟨f, hne, hfl, hfh, -, hin, hcy, hall⟩ := R.exists_pair_of_not_isHead hsep hd hh hhead
      have hfA : f ∈ A' := by
        refine ⟨hfl, hfh, ?_⟩
        obtain ⟨k, a, ha, l₁, l₂, y, y', hp, rfl, rfl⟩ := hin
        have hflip : (S.part k).boundaryMate y ∈ R.path k ((C.plated D).flip a) := by
          rw [(R.isRefinement k).path_flip a ha, List.mem_map]
          exact ⟨y, by simp [hp], rfl⟩
        have hy' : y' ∈ R.path k a := by simp [hp]
        have hbd := R.below_emb (((R.isRefinement k).cell_flip a).2 ha) hflip
        have hbf := R.below_emb ha hy'
        rw [hbd] at hda
        rw [hbf]
        have hka : (C.plated D).kind a = .lake := hbf ▸ R.kind_below hfl hfh
        have hkf : (C.plated D).kind ((C.plated D).flip a) = .lake := hbd ▸ R.kind_below hd hh
        have e := hmate _ hda
        rwa [boundaryMate_eq_flip (by rw [hkf]; decide)
          (by rw [(C.plated D).flip_flip, hka]; decide), (C.plated D).flip_flip] at e
      rw [show Nat.card {e // e ∈ A' ∧ C.vertexSetoid d e} = 2 from ?_]
      · exact even_two
      have hset : {e // e ∈ A' ∧ C.vertexSetoid d e} ≃ ({d, f} : Finset (Fin C.size)) :=
        Equiv.subtypeEquivRight fun e => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun he => hall e ((sameCycle_turn_iff_vertexSetoid hreg (by rw [hd]; decide)
            (by rw [he.1.1]; decide)).2 he.2) he.1.2.1, ?_⟩
          rintro (rfl | rfl)
          · exact ⟨⟨hd, hh, hda⟩, Setoid.refl' _ _⟩
          · exact ⟨hfA, (vertexSetoid_of_sameCycle_turn (by rw [hd]; decide) hcy).1⟩
      rw [Nat.card_congr hset, Nat.card_eq_finsetCard, Finset.card_pair hne.symm]

end IsLift

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements
