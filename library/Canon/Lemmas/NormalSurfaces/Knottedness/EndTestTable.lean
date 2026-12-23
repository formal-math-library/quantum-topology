/-
The final test on tables.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EndTableBoundary

/-!
# The final test on tables

The parts of the pattern off a list of edges are found on a table by labelling orbits, so the
final test is a function of the table.

## Main definitions

* `PatternedComplex.cutMate`: going along a marked edge that is not cut.

## Main results

* `PatternedComplex.endTest_table`: the test holds exactly when the complex passes the final test.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles Complexity FlagSurface

namespace PatternedComplex

variable (C : PatternedComplex)

open Classical in
/-- Going along a marked edge that is not cut, as a permutation. -/
noncomputable def cutMate (X : List (Fin C.size)) : Perm (Fin C.size) :=
  let g : Fin C.size → Fin C.size := fun d =>
    if C.IsLineDart d ∧ ¬ C.IsCutDart X d then C.boundaryMate d else d
  have hg : Function.Involutive g := fun d => by
    by_cases h : C.IsLineDart d ∧ ¬ C.IsCutDart X d
    · simp only [g, if_pos h, if_pos (And.intro h.1.boundaryMate
        ((isCutDart_boundaryMate_iff (X := X) d).not.2 h.2)), boundaryMate_boundaryMate]
    · simp only [g, if_neg h]
  hg.toPerm g

variable {C}

open Classical in
/-- What the permutation does. -/
theorem cutMate_apply (X : List (Fin C.size)) (d : Fin C.size) :
    C.cutMate X d = if C.IsLineDart d ∧ ¬ C.IsCutDart X d then C.boundaryMate d else d :=
  rfl

/-- On marked darts the parts are the classes of the turn and of going along edges not cut. -/
theorem lineSetoid_iff {X : List (Fin C.size)} {d e : Fin C.size} (hd : C.IsLineDart d)
    (he : C.IsLineDart e) :
    C.lineSetoid X d e ↔ circleSetoid C.turn (C.cutMate X) d e := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases h.2.2 with hc | ⟨hcut, rfl⟩
      · exact (eq_of_sameCycle (g := Quotient.mk (circleSetoid C.turn (C.cutMate X)))
          (fun x => Quotient.sound (Setoid.symm' _ (circleSetoid_left _ _ x))) hc
            |> fun e => Quotient.exact e.symm)
      · have := circleSetoid_right C.turn (C.cutMate X) a
        rwa [cutMate_apply, if_pos ⟨h.1, hcut⟩] at this
    | refl => exact Setoid.refl' _ _
    | symm a b hab ih =>
      exact Setoid.symm' _ (ih he ((C.lineSetoid X).symm' hab |> fun h => hd))
    | trans a b c hab _ ih ih' =>
      exact Setoid.trans' _ (ih hd (isLineDart_of_lineSetoid hd hab))
        (ih' (isLineDart_of_lineSetoid hd hab) he)
  · intro h
    let g : Fin C.size → Set (Fin C.size) := fun u =>
      {v | ∃ x, C.IsLineDart x ∧ C.turn.SameCycle u x ∧ C.lineSetoid X x v}
    have hg : circleSetoid C.turn (C.cutMate X) ≤ Setoid.ker g := by
      refine circleSetoid_le (fun u => ?_) fun u => ?_
      · ext v
        simp only [g, Set.mem_ofPred_eq, Perm.sameCycle_apply_left]
      · change g u = g (C.cutMate X u)
        rw [cutMate_apply]
        split_ifs with hu
        · have hum : C.lineSetoid X u (C.boundaryMate u) :=
            Relation.EqvGen.rel _ _ ⟨hu.1, hu.1.boundaryMate, Or.inr ⟨hu.2, rfl⟩⟩
          have hcls : ∀ {a x : Fin C.size}, C.IsLineDart a → C.IsLineDart x →
              C.turn.SameCycle a x → C.lineSetoid X a x := fun ha hx hc =>
            Relation.EqvGen.rel _ _ ⟨ha, hx, Or.inl hc⟩
          ext v
          constructor
          · rintro ⟨x, hx, hc, hv⟩
            exact ⟨C.boundaryMate u, hu.1.boundaryMate, Perm.SameCycle.refl _ _,
              Setoid.trans' _ (Setoid.symm' _ hum) (Setoid.trans' _ (hcls hu.1 hx hc) hv)⟩
          · rintro ⟨x, hx, hc, hv⟩
            exact ⟨u, hu.1, Perm.SameCycle.refl _ _,
              Setoid.trans' _ hum (Setoid.trans' _ (hcls hu.1.boundaryMate hx hc) hv)⟩
        · rfl
    have hmem : e ∈ g d :=
      (hg h).symm ▸ (⟨e, he, Perm.SameCycle.refl _ _, Setoid.refl' _ _⟩ : e ∈ g e)
    obtain ⟨x, hx, hc, hv⟩ := hmem
    exact Setoid.trans' _ (Relation.EqvGen.rel _ _ ⟨hd, hx, Or.inl hc⟩) hv

variable (C)

/-- The cut edges, read off the table. -/
theorem isCutAt_table (X : List (Fin C.size)) (d : Fin C.size) :
    C.table.isCutAt (X.map Fin.val) d = true ↔ C.IsCutDart X d := by
  simp [DartTable.isCutAt, IsCutDart, Fin.ext_iff, List.all_eq_false, or_iff_not_imp_left]

/-- The labels of parts tell them apart on marked darts. -/
theorem lineLabels_table_eq_iff {X : List (Fin C.size)} {d e : Fin C.size} (hd : C.IsLineDart d)
    (he : C.IsLineDart e) :
    (C.table.lineLabels (X.map Fin.val)).getD d 0 = (C.table.lineLabels (X.map Fin.val)).getD e 0 ↔
      C.lineSetoid X d e := by
  rw [DartTable.lineLabels, valueList_table C DartTable.turnAt C.turn (by simp),
    valueList_table C (fun t d => t.cutMateAt (X.map Fin.val) d) (C.cutMate X) ?_, length_table,
    getD_orbitLabels_pair_iff, lineSetoid_iff hd he]
  intro u
  rw [DartTable.cutMateAt, cutMate_apply, mateAt_table]
  by_cases h : C.IsLineDart u ∧ ¬ C.IsCutDart X u
  · rw [if_pos h, (isLineAt_table C u).2 h.1,
      Bool.eq_false_iff.2 fun e => h.2 ((isCutAt_table C X u).1 e)]
    rfl
  · rw [if_neg h]
    cases hl : C.table.isLineAt u <;> cases hc : C.table.isCutAt (X.map Fin.val) u <;>
      simp only [Bool.and_false, Bool.not_true, Bool.not_false, Bool.and_true, cond_false]
    exact absurd ⟨(isLineAt_table C u).1 hl,
      fun e => by simp [(isCutAt_table C X u).2 e] at hc⟩ h

/-- The branching darts, read off the table. -/
theorem isBranchAt_table (d : Fin C.size) :
    C.table.isBranchAt d = true ↔ C.IsBranchDart d := by
  rw [DartTable.isBranchAt, decide_eq_true_eq, IsBranchDart,
    card_eq_length_of_injective (g := fun e : {e // C.IsLineDart e ∧ C.turn.SameCycle d e} =>
      (e.1 : ℕ)) (fun x y e => Subtype.ext (Fin.ext e)) (List.nodup_range.filter _) fun v => ?_]
  simp only [List.mem_filter, List.mem_range, length_table, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hl, ht⟩
    lift v to Fin C.size using hv
    exact ⟨⟨v, (isLineAt_table C v).1 hl, ((turnLabels_table_eq_iff C v d).1 ht).symm⟩, rfl⟩
  · rintro ⟨⟨e, hl, ht⟩, rfl⟩
    exact ⟨e.isLt, (isLineAt_table C e).2 hl, (turnLabels_table_eq_iff C e d).2 ht.symm⟩

/-- The list of the darts of a part, read off the table. -/
theorem mem_partList_table {X : List (Fin C.size)} {d : Fin C.size} (hd : C.IsLineDart d)
    {v : ℕ} : v ∈ C.table.partList (X.map Fin.val) d ↔
      ∃ e : Fin C.size, C.lineSetoid X d e ∧ (e : ℕ) = v := by
  simp only [DartTable.partList, List.mem_filter, List.mem_range, length_table, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hl, ht⟩
    lift v to Fin C.size using hv
    exact ⟨v, (lineLabels_table_eq_iff C hd ((isLineAt_table C v).1 hl)).1 ht.symm, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e.isLt, (isLineAt_table C e).2 (isLineDart_of_lineSetoid hd he),
      ((lineLabels_table_eq_iff C hd (isLineDart_of_lineSetoid hd he)).2 he).symm⟩

/-- Small parts, read off the table. -/
theorem isSmallAt_table {X : List (Fin C.size)} {d : Fin C.size} (hd : C.IsLineDart d) :
    C.table.isSmallAt (X.map Fin.val) d = true ↔ C.IsSmallPart X d := by
  have h₁ : Nat.card {e // C.lineSetoid X d e ∧ ¬ C.IsCutDart X e} =
      ((C.table.partList (X.map Fin.val) d).filter
        fun e => !C.table.isCutAt (X.map Fin.val) e).length := by
    refine card_eq_length_of_injective (g := fun e => (e.1 : ℕ))
      (fun x y e => Subtype.ext (Fin.ext e)) ((List.nodup_range.filter _).filter _) fun v => ?_
    simp only [List.mem_filter, mem_partList_table C hd, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hc⟩
      exact ⟨⟨e, he, fun h => by simp [(isCutAt_table C X e).2 h] at hc⟩, rfl⟩
    · rintro ⟨⟨e, he, hn⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, Bool.eq_false_iff.2 fun h => hn ((isCutAt_table C X e).1 h)⟩
  have h₂ : Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap
      (Subtype.val : {e // C.lineSetoid X d e} → Fin C.size))) =
      ((C.table.partList (X.map Fin.val) d).map
        fun e => C.table.turnLabels.getD e 0).dedup.length := by
    refine card_quotient_eq_length_dedup (g := fun e => C.table.turnLabels.getD e.1 0)
      (fun x y => (turnLabels_table_eq_iff C _ _).symm) fun v => ?_
    simp only [List.mem_map, mem_partList_table C hd]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨⟨e, he⟩, rfl⟩
    · rintro ⟨⟨e, he⟩, rfl⟩
      exact ⟨e, ⟨e, he, rfl⟩, rfl⟩
  rw [DartTable.isSmallAt, IsSmallPart, h₁, h₂, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  simp only [List.all_eq_true, mem_partList_table C hd, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · intro h e f he hf hbe hbf
    rcases h e ⟨e, he, rfl⟩ f ⟨f, hf, rfl⟩ with (hb | hb) | ht
    · simp [(isBranchAt_table C e).2 hbe] at hb
    · simp [(isBranchAt_table C f).2 hbf] at hb
    · exact (turnLabels_table_eq_iff C e f).1 ht
  · rintro h _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩
    cases hbe : C.table.isBranchAt e
    · exact Or.inl (Or.inl rfl)
    cases hbf : C.table.isBranchAt f
    · exact Or.inl (Or.inr rfl)
    exact Or.inr ((turnLabels_table_eq_iff C e f).2
      (h e f he hf ((isBranchAt_table C e).1 hbe) ((isBranchAt_table C f).1 hbf)))

/-- A dart that is no line dart, read off the table. -/
theorem isLineAt_table_eq_false (d : Fin C.size) :
    C.table.isLineAt d = false ↔ ¬ C.IsLineDart d := by
  rw [← isLineAt_table, Bool.not_eq_true]

/-- Closed marks, read off the table. -/
theorem hasClosedMarks_table : C.table.hasClosedMarks = true ↔ C.HasClosedMarks := by
  rw [DartTable.hasClosedMarks, all_range_table]
  refine forall_congr' fun d => ?_
  simp only [Bool.or_eq_true, Bool.not_eq_true', isLineAt_table_eq_false, ← imp_iff_not_or]
  refine imp_congr_right fun _ => ?_
  rw [← Bool.not_eq_true, all_range_table, not_forall]
  refine exists_congr fun e => ?_
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    isLineAt_table_eq_false, turnLabels_table_eq_iff, Fin.val_inj, not_or, not_not, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h.symm, fun h => h.symm⟩

/-- Darts running between the parts at the ends of another, read off the table. -/
theorem isParallelAt_table {X : List (Fin C.size)} {a x : Fin C.size} (ha : C.IsLineDart a)
    (hx : C.IsLineDart x) : C.table.isParallelAt (X.map Fin.val) a x = true ↔
      (C.lineSetoid X x a ∧ C.lineSetoid X (C.boundaryMate x) (C.boundaryMate a)) ∨
      (C.lineSetoid X x (C.boundaryMate a) ∧ C.lineSetoid X (C.boundaryMate x) a) := by
  simp only [DartTable.isParallelAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    mateAt_table]
  rw [lineLabels_table_eq_iff C hx ha,
    lineLabels_table_eq_iff C hx.boundaryMate ha.boundaryMate,
    lineLabels_table_eq_iff C hx ha.boundaryMate, lineLabels_table_eq_iff C hx.boundaryMate ha]

/-- A connected pattern, read off the table. -/
theorem isJoinedAt_table (d e : Fin C.size) :
    C.table.isJoinedAt d e = true ↔ (C.IsLineDart d → C.IsLineDart e →
      circleSetoid C.next C.boundaryMate d e → C.lineSetoid [] d e) := by
  by_cases hd : C.IsLineDart d
  swap; · exact iff_of_true (by simp [DartTable.isJoinedAt, (isLineAt_table_eq_false C d).2 hd])
            fun h => absurd h hd
  by_cases he : C.IsLineDart e
  swap; · exact iff_of_true (by simp [DartTable.isJoinedAt, (isLineAt_table_eq_false C e).2 he])
            fun _ h => absurd h he
  simp only [DartTable.isJoinedAt, (isLineAt_table C d).2 hd, (isLineAt_table C e).2 he,
    Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, boundaryLabels_table_eq_iff, hd, he, true_implies, ← imp_iff_not_or]
  exact imp_congr_right fun _ => lineLabels_table_eq_iff C (X := []) hd he

/-- Good cuts, read off the table. -/
theorem isGoodCut_table (a b c : Fin C.size) :
    C.table.isGoodCut a b c = true ↔ (C.IsLineDart a → C.IsLineDart b → C.IsLineDart c →
      ¬ C.lineSetoid [a, b, c] a (C.boundaryMate a) →
      (∀ x ∈ [b, c], (C.lineSetoid [a, b, c] x a ∧
            C.lineSetoid [a, b, c] (C.boundaryMate x) (C.boundaryMate a)) ∨
          (C.lineSetoid [a, b, c] x (C.boundaryMate a) ∧
            C.lineSetoid [a, b, c] (C.boundaryMate x) a)) →
      C.IsSmallPart [a, b, c] a ∨ C.IsSmallPart [a, b, c] (C.boundaryMate a)) := by
  by_cases ha : C.IsLineDart a
  swap; · exact iff_of_true (by simp [DartTable.isGoodCut, (isLineAt_table_eq_false C a).2 ha])
            fun h => absurd h ha
  by_cases hb : C.IsLineDart b
  swap; · exact iff_of_true (by simp [DartTable.isGoodCut, (isLineAt_table_eq_false C b).2 hb])
            fun _ h => absurd h hb
  by_cases hc : C.IsLineDart c
  swap; · exact iff_of_true (by simp [DartTable.isGoodCut, (isLineAt_table_eq_false C c).2 hc])
            fun _ _ h => absurd h hc
  have hX : [(a : ℕ), (b : ℕ), (c : ℕ)] = [a, b, c].map Fin.val := rfl
  rw [DartTable.isGoodCut, mateAt_table, hX, (isLineAt_table C a).2 ha, (isLineAt_table C b).2 hb,
    (isLineAt_table C c).2 hc]
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true]
  rw [decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true,
    ← Bool.not_eq_true, lineLabels_table_eq_iff C ha ha.boundaryMate,
    isParallelAt_table C ha hb, isParallelAt_table C ha hc, isSmallAt_table C ha,
    isSmallAt_table C ha.boundaryMate]
  constructor
  · rintro ((((h | h) | h) | h) | h) - - - hn hall
    · exact absurd h hn
    · exact absurd (hall b (List.mem_cons_self ..)) h
    · exact absurd (hall c (List.mem_cons_of_mem _ (List.mem_cons_self ..))) h
    · exact Or.inl h
    · exact Or.inr h
  · intro h
    refine or_iff_not_imp_left.2 fun hsm => ?_
    simp only [not_or] at hsm
    obtain ⟨⟨⟨hn, hpb⟩, hpc⟩, hsa⟩ := hsm
    refine (h ha hb hc hn fun x hx => ?_).resolve_left hsa
    rcases List.mem_pair.1 hx with rfl | rfl
    exacts [or_iff_not_and_not.2 hpb, or_iff_not_and_not.2 hpc]

/-- **The final test is read off the table.** -/
theorem endTest_table : C.table.endTest = true ↔ C.PassesEndTest := by
  simp only [DartTable.endTest, Bool.and_eq_true, hasClosedMarks_table, all_range_table,
    isJoinedAt_table, isGoodCut_table, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    kindAt_table_eq_one, ← imp_iff_not_or]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    exact ⟨h₁, fun φ hφ => (isSphereAt_table φ).1 (h₂ _ hφ), fun φ ψ hφ hψ hc =>
      h₃ _ _ hφ hψ ((flagSetoid_boundary_iff φ ψ).1 hc), h₄⟩
  · intro h
    refine ⟨⟨⟨h.closed, fun d hd => ?_⟩, fun d e hd he hc => ?_⟩, h.cut⟩
    · exact (isSphereAt_table (⟨d, by rw [hd]; decide⟩, false)).2 (h.sphere (_, _) hd)
    · exact h.connected (⟨d, by rw [hd.2]; decide⟩, false) (⟨e, by rw [he.2]; decide⟩, false) hd he
        ((flagSetoid_boundary_iff _ _).2 hc)

end PatternedComplex

end NormalSurfaces.Knottedness
