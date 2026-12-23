import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveRetract
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointTransfer
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMove

/-!
# The coefficients of a third move in the first configuration

Let every allowed entry of the inclusions of the retract be a multiple of the formal one. The
edges into the state with both smoothings on the sliding strand changed fix the coefficient of the
correction before the slide; after it, those edges and the edges inside the layer of the isotopy
and into it make all coefficients one unit, as soon as no scalar kills the composites there.

## Main results

* `Canon.ClarkMorrisonWalker.FormalComparison.eq_entry_leftLink`;
* `Canon.ClarkMorrisonWalker.FormalComparison.exists_unit_entry_rightLink`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive]
  {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  (M : ReidemeisterThreeData D D') (κ : FormalComparison G hD) (κ' : FormalComparison G hD')

/-- A crossing added to a state that is neither straight nor in the summand. -/
private theorem three_corners {B : Finset (Fin D.numCrossings)}
    (hB : (Triangle.ofThree M).IsStraight B) :
    M.crossingC ∉ insert M.crossingB B ∧
      ¬(Triangle.ofThree M).InSummand (insert M.crossingB B) := by
  obtain ⟨hc, ha, hb⟩ := (three_isStraight_iff M).1 hB
  have hbc : M.crossingC ≠ M.crossingB := fun e => M.crossing_ne.2.2 e.symm
  have hc' : M.crossingC ∉ insert M.crossingB B := by simp [hc, hbc]
  refine ⟨hc', fun h => ?_⟩
  rcases (three_inSummand_iff M).1 h with h | ⟨-, h⟩
  · exact hc' h
  · exact h (Finset.mem_insert_self _ _)

namespace FormalComparison

open scoped Classical in
/-- An inclusion by the identities and corrections of straight states that is a chain map cancels
the edges of a straight state into the state with both corners on the sliding strand changed. -/
private theorem edgeMap_add_correction_eq_zero {g : ∀ B A, StateHom (D := D) (D' := D) R ω B A}
    (hone : ∀ B, (Triangle.ofThree M).InSummand B → g B B = 𝟙 _)
    (hzero : ∀ B A, (Triangle.ofThree M).InSummand B → A ≠ B →
      ¬((Triangle.ofThree M).IsStraight B ∧ A = (Triangle.ofThree M).toggle B) → g B A = 0)
    (hd : ∀ B C, (Triangle.ofThree M).InSummand B → ∑ A, g B A ≫ edgeMap ω D A C =
      ∑ B₁ ∈ Finset.univ.filter (Triangle.ofThree M).InSummand,
        (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g B₁ C)
    {B : Finset (Fin D.numCrossings)} (hB : (Triangle.ofThree M).IsStraight B) :
    edgeMap ω D B (insert M.crossingB B) + g B ((Triangle.ofThree M).toggle B) ≫
      edgeMap ω D ((Triangle.ofThree M).toggle B) (insert M.crossingB B) = 0 := by
  set T := Triangle.ofThree M with hT
  obtain ⟨hc, ha, hb⟩ := (three_isStraight_iff M).1 hB
  have hne : T.toggle B ≠ B := fun e => hb (e ▸ three_toggle_eq M hB ▸ Finset.mem_insert_self _ _)
  refine Eq.trans ?_ ((hd B (insert M.crossingB B) (.inr hB)).trans
    (Finset.sum_eq_zero fun B₁ hB₁ => ?_))
  · rw [← Finset.sum_subset (Finset.subset_univ {B, T.toggle B}) fun A _ hA => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hA
      rw [hzero B A (.inr hB) hA.1 fun h => hA.2 h.2, Limits.zero_comp],
      Finset.sum_pair hne.symm, hone B (.inr hB), Category.id_comp]
  · have hS := (Finset.mem_filter.1 hB₁).2
    rw [hzero B₁ _ hS (fun e => by subst e; exact (three_corners M hB).2 hS), Limits.comp_zero]
    rintro ⟨hs, e⟩
    have : M.crossingA ∈ T.toggle B₁ := e ▸ Finset.mem_insert_of_mem ha
    rw [three_toggle_eq M hs] at this
    rcases Finset.mem_insert.1 this with h | h
    · exact M.crossing_ne.1 h
    · exact (Finset.mem_erase.1 h).1 rfl

omit [G.Additive] in
/-- The formal link of a state with itself becomes the identity. -/
private theorem entry_leftLink_self (B : Finset (Fin D.numCrossings)) :
    κ.entry κ (linkEntry R hD hD B B (M.leftLink B B)) = 𝟙 _ := by
  simp only [ReidemeisterThreeData.leftLink, if_pos, linkEntry, Option.elim_some,
    pointSurface_eq_id, entry_id]

/-- The formal links join a state only to itself and, if straight, to its correction. -/
private theorem entry_leftLink_eq_zero {B A : Finset (Fin D.numCrossings)}
    (hB : (Triangle.ofThree M).InSummand B) (hAB : A ≠ B)
    (hs : ¬((Triangle.ofThree M).IsStraight B ∧ A = (Triangle.ofThree M).toggle B)) :
    κ.entry κ (linkEntry R hD hD B A (M.leftLink B A)) = 0 := by
  rw [ReidemeisterThreeData.leftLink, if_neg hAB, if_neg]
  · exact κ.entry_zero κ
  rintro ⟨hcB, rfl⟩
  have hst : (Triangle.ofThree M).IsStraight B := (three_isStraight_iff M).2
    ⟨hcB, ((three_inSummand_iff M).1 hB).resolve_left hcB⟩
  exact hs ⟨hst, (three_toggle_eq M hst).symm⟩

open scoped Classical in
/-- The formal inclusions become chain maps for the edges of the disoriented cubes. -/
private theorem sum_entry_comp_edgeMap (hD' : (ofLinkDiagram D').IsPlanar)
    (κ' : FormalComparison G hD') {B : Finset (Fin D.numCrossings)}
    (hB : (Triangle.ofThree M).InSummand B) :
    (∀ C, ∑ A, κ.entry κ (linkEntry R hD hD B A (M.leftLink B A)) ≫ edgeMap ω D A C =
      ∑ B₁ ∈ Finset.univ.filter (Triangle.ofThree M).InSummand,
        (∑ A, κ.entry κ (linkEntry R hD hD B A (M.leftLink B A)) ≫ edgeMap ω D A B₁) ≫
          κ.entry κ (linkEntry R hD hD B₁ C (M.leftLink B₁ C))) ∧
    ∀ C, ∑ A, κ.entry κ' (linkEntry R hD hD' B A (M.rightLink B A)) ≫ edgeMap ω D' A C =
      ∑ B₁ ∈ Finset.univ.filter (Triangle.ofThree M).InSummand,
        (∑ A, κ.entry κ (linkEntry R hD hD B A (M.leftLink B A)) ≫ edgeMap ω D A B₁) ≫
          κ.entry κ' (linkEntry R hD hD' B₁ C (M.rightLink B₁ C)) := by
  have hfilter : Finset.univ.filter M.InSummand =
      Finset.univ.filter (Triangle.ofThree M).InSummand :=
    Finset.filter_congr fun x _ => (three_inSummand_iff M).symm
  have hw : ∀ B₁, κ.entry κ (∑ A, linkEntry R hD hD B A (M.leftLink B A) ≫
      edgeMatrix R hD A B₁ : LinkHomology.StateHom R hD hD B B₁) =
        ∑ A, κ.entry κ (linkEntry R hD hD B A (M.leftLink B A)) ≫ edgeMap ω D A B₁ := fun B₁ =>
    (κ.entry_sum κ _ _).trans (Finset.sum_congr rfl fun A _ =>
      (κ.entry_comp κ κ _ _).trans (congrArg (_ ≫ ·) (κ.entry_edgeMatrix A B₁)))
  have h := M.sum_linkEntry_comp_edgeMatrix R hD hD' ((three_inSummand_iff M).1 hB)
  refine ⟨fun C => (hw C).symm.trans ((congrArg (κ.entry κ) (h.1 C)).trans
      ((κ.entry_sum κ _ _).trans (Finset.sum_congr hfilter fun B₁ _ =>
        (κ.entry_comp κ κ _ _).trans (congrArg (· ≫ _) (hw B₁))))), fun C => ?_⟩
  refine Eq.trans ?_ ((congrArg (κ.entry κ') (h.2 C)).trans
      ((κ.entry_sum κ' _ _).trans (Finset.sum_congr hfilter fun B₁ _ =>
        (κ.entry_comp κ κ' _ _).trans (congrArg (· ≫ _) (hw B₁)))))
  exact ((κ.entry_sum κ' _ _).trans (Finset.sum_congr rfl fun A _ =>
    (κ.entry_comp κ' κ' _ _).trans (congrArg (_ ≫ ·) (κ'.entry_edgeMatrix A C)))).symm

open scoped Classical in
/-- An allowed inclusion that is a chain map is the formal one. -/
theorem eq_entry_leftLink (κ' : FormalComparison G hD')
    (hlocal : ∀ B, (Triangle.ofThree M).IsStraight B → ∀ x,
      Triangle.IsEntryOf R ω
        ((Triangle.ofThree M).IsRetractEntry R B ((Triangle.ofThree M).toggle B)) x →
      ∃ c : R, x = c • κ.entry κ (linkEntry R hD hD B ((Triangle.ofThree M).toggle B)
        (M.leftLink B ((Triangle.ofThree M).toggle B))))
    (hfree : ∀ B, (Triangle.ofThree M).IsStraight B →
      ∀ c : R, c • edgeMap ω D B (insert M.crossingB B) = 0 → c = 0)
    {g : ∀ B A, StateHom (D := D) (D' := D) R ω B A}
    (hg : ∀ B A, (Triangle.ofThree M).InSummand B →
      Triangle.IsEntryOf R ω ((Triangle.ofThree M).IsRetractEntry R B A) (g B A))
    (hd : ∀ B C, (Triangle.ofThree M).InSummand B → ∑ A, g B A ≫ edgeMap ω D A C =
      ∑ B₁ ∈ Finset.univ.filter (Triangle.ofThree M).InSummand,
        (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g B₁ C)
    (B A : Finset (Fin D.numCrossings)) (hB : (Triangle.ofThree M).InSummand B) :
    g B A = κ.entry κ (linkEntry R hD hD B A (M.leftLink B A)) := by
  set T := Triangle.ofThree M with hT
  have hone : ∀ B, T.InSummand B → g B B = 𝟙 _ := fun B hB => by
    rcases hg B B hB with ⟨c, f, hcf, hf, e⟩ | ⟨hno, -⟩
    · rw [Triangle.IsRetractEntry, if_pos rfl] at hcf
      obtain ⟨rfl, rfl⟩ := hcf
      rw [e, one_smul]
      exact stateHom_crossingMate_refl D B
    · refine absurd ?_ (hno 1 (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B B)
        (samePoint D)))
      rw [Triangle.IsRetractEntry, if_pos rfl]
      exact ⟨rfl, rfl⟩
  have hzero : ∀ B A, T.InSummand B → A ≠ B → ¬(T.IsStraight B ∧ A = T.toggle B) → g B A = 0 :=
    fun B A hB hAB hs => by
      rcases hg B A hB with ⟨c, f, hcf, -⟩ | ⟨-, h0⟩
      · rw [Triangle.IsRetractEntry, if_neg hAB, if_neg hs] at hcf
        exact hcf.elim
      · exact h0
  by_cases hAB : A = B
  · subst hAB
    rw [hone A hB, κ.entry_leftLink_self M]
  by_cases hs : T.IsStraight B ∧ A = T.toggle B
  · obtain ⟨hs, rfl⟩ := hs
    obtain ⟨c, hc⟩ := hlocal B hs _ (hg B _ hB)
    have h₀ := edgeMap_add_correction_eq_zero M (fun B _ => κ.entry_leftLink_self M B)
      (fun B A hB hAB hs => κ.entry_leftLink_eq_zero M hB hAB hs)
      (fun B C hB => (κ.sum_entry_comp_edgeMap M hD' κ' hB).1 C) hs
    have h₁ := edgeMap_add_correction_eq_zero M hone hzero hd hs
    rw [hc, Linear.smul_comp, eq_neg_of_add_eq_zero_right h₀, smul_neg] at h₁
    have hc1 : 1 - c = 0 := hfree B hs (1 - c) (by
      rw [sub_smul, one_smul, sub_eq_add_neg]
      exact h₁)
    rw [hc, ← sub_eq_zero.1 hc1, one_smul]
  · rw [hzero B A hB hAB hs, κ.entry_leftLink_eq_zero M hB hAB hs]

/-- The entry after the slide at a state that no formal link reaches is zero. -/
private theorem entry_rightLink_eq_zero {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (hB : (Triangle.ofThree M).InSummand B)
    (hi : ¬((Triangle.ofThree M).InIsotopyLayer B ∧ B' = B.image (Triangle.ofThree M).position))
    (hs : ¬((Triangle.ofThree M).IsStraight B ∧ (B' = B.image (Triangle.ofThree M).position ∨
      B' = ((Triangle.ofThree M).toggle B).image (Triangle.ofThree M).position))) :
    κ.entry κ' (linkEntry R hD hD' B B' (M.rightLink B B')) = 0 := by
  suffices M.rightLink B B' = none by rw [this]; exact κ.entry_zero κ'
  simp only [ReidemeisterThreeData.rightLink]
  split_ifs with hcB h₁ h₂ h₃
  · exact absurd ⟨decide_eq_true hcB, h₁⟩ hi
  · rfl
  · have hst : (Triangle.ofThree M).IsStraight B := (three_isStraight_iff M).2
      ⟨hcB, ((three_inSummand_iff M).1 hB).resolve_left hcB⟩
    refine absurd ⟨hst, .inr (h₂.trans ?_)⟩ hs
    rw [three_toggle_eq M hst, Finset.image_insert]
    exact congrArg (insert _) (Finset.image_erase M.samePlace_injective B M.crossingA).symm
  · have hst : (Triangle.ofThree M).IsStraight B := (three_isStraight_iff M).2
      ⟨hcB, ((three_inSummand_iff M).1 hB).resolve_left hcB⟩
    exact absurd ⟨hst, .inl h₃⟩ hs
  · rfl

open scoped Classical in
/-- An allowed inclusion after the slide that is a chain map is one unit times the formal one. -/
theorem exists_unit_entry_rightLink
    (hlocal : ∀ B B', (Triangle.ofThree M).InIsotopyLayer B ∧
        B' = B.image (Triangle.ofThree M).position ∨
      (Triangle.ofThree M).IsStraight B ∧ (B' = B.image (Triangle.ofThree M).position ∨
        B' = ((Triangle.ofThree M).toggle B).image (Triangle.ofThree M).position) → ∀ x,
      Triangle.IsEntryOf R ω ((Triangle.ofThree M).IsSlideEntry R B B') x →
      ∃ u : Rˣ, x = (u : R) • κ.entry κ' (linkEntry R hD hD' B B' (M.rightLink B B')))
    (hisotopy : ∀ B x, (Triangle.ofThree M).InIsotopyLayer B → x ∉ B → ∀ c : R,
      c • (edgeMap ω D B (insert x B) ≫ κ.entry κ' (linkEntry R hD hD' (insert x B)
          ((insert x B).image (Triangle.ofThree M).position)
          (M.rightLink (insert x B) ((insert x B).image (Triangle.ofThree M).position)))) = 0 →
        c = 0)
    (hstraight : ∀ B, (Triangle.ofThree M).IsStraight B → ∀ c : R,
      (c • (edgeMap ω D B (insert M.crossingC B) ≫ κ.entry κ' (linkEntry R hD hD'
          (insert M.crossingC B) ((insert M.crossingC B).image (Triangle.ofThree M).position)
          (M.rightLink (insert M.crossingC B)
            ((insert M.crossingC B).image (Triangle.ofThree M).position)))) = 0 → c = 0) ∧
      (c • (κ.entry κ' (linkEntry R hD hD' B
          (((Triangle.ofThree M).toggle B).image (Triangle.ofThree M).position)
          (M.rightLink B (((Triangle.ofThree M).toggle B).image (Triangle.ofThree M).position))) ≫
        edgeMap ω D' (((Triangle.ofThree M).toggle B).image (Triangle.ofThree M).position)
          ((insert M.crossingB B).image (Triangle.ofThree M).position)) = 0 → c = 0))
    {g' : ∀ B B', StateHom (D := D) (D' := D') R ω B B'}
    (hg' : ∀ B B', (Triangle.ofThree M).InSummand B →
      Triangle.IsEntryOf R ω ((Triangle.ofThree M).IsSlideEntry R B B') (g' B B'))
    (hd : ∀ B C, (Triangle.ofThree M).InSummand B → ∑ B', g' B B' ≫ edgeMap ω D' B' C =
      ∑ B₁ ∈ Finset.univ.filter (Triangle.ofThree M).InSummand,
        (∑ A, κ.entry κ (linkEntry R hD hD B A (M.leftLink B A)) ≫ edgeMap ω D A B₁) ≫
          g' B₁ C) :
    ∃ u : Rˣ, ∀ B B', (Triangle.ofThree M).InSummand B →
      g' B B' = (u : R) • κ.entry κ' (linkEntry R hD hD' B B' (M.rightLink B B')) := by
  set T := Triangle.ofThree M with hT
  set r : ∀ B B', StateHom (D := D) (D' := D') R ω B B' := fun B B' =>
    κ.entry κ' (linkEntry R hD hD' B B' (M.rightLink B B')) with hr
  set w : ∀ B B₁, StateHom (D := D) (D' := D) R ω B B₁ := fun B B₁ =>
    ∑ A, κ.entry κ (linkEntry R hD hD B A (M.leftLink B A)) ≫ edgeMap ω D A B₁ with hw
  have hrd : ∀ B, T.InSummand B → ∀ C, ∑ B', r B B' ≫ edgeMap ω D' B' C =
      ∑ B₁ ∈ Finset.univ.filter T.InSummand, w B B₁ ≫ r B₁ C :=
    fun B hB => (κ.sum_entry_comp_edgeMap M hD' κ' hB).2
  have hinj : Function.Injective fun B : Finset (Fin D.numCrossings) => B.image T.position :=
    Finset.image_injective T.position.injective
  have hzero : ∀ B B', T.InSummand B → ¬(T.InIsotopyLayer B ∧ B' = B.image T.position) →
      ¬(T.IsStraight B ∧ (B' = B.image T.position ∨ B' = (T.toggle B).image T.position)) →
        g' B B' = 0 := fun B B' hB hi hs => by
    rcases hg' B B' hB with ⟨c, f, hcf, -⟩ | ⟨-, h0⟩
    · rw [Triangle.IsSlideEntry, if_neg hi, if_neg hs] at hcf
      exact hcf.elim
    · exact h0
  -- the sum of the rows of a family with these supports into a state of the isotopy layer
  have hsum : ∀ q : ∀ B B', StateHom (D := D) (D' := D') R ω B B',
      (∀ B B', T.InSummand B → ¬(T.InIsotopyLayer B ∧ B' = B.image T.position) →
        ¬(T.IsStraight B ∧ (B' = B.image T.position ∨ B' = (T.toggle B).image T.position)) →
          q B B' = 0) →
      ∀ B X, T.InIsotopyLayer X →
        ∑ B₁ ∈ Finset.univ.filter T.InSummand, w B B₁ ≫ q B₁ (X.image T.position) =
          w B X ≫ q X (X.image T.position) := fun q hq B X hX => by
    refine Finset.sum_eq_single X (fun B₁ hB₁ hne => ?_)
      fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl hX⟩) h
    rw [hq B₁ _ (Finset.mem_filter.1 hB₁).2 (fun h => hne (hinj h.2).symm), Limits.comp_zero]
    rintro ⟨hs, h | h⟩
    · exact hne (hinj h).symm
    · have hcX : M.crossingC ∈ X := of_decide_eq_true hX
      obtain ⟨hc, -, -⟩ := (three_isStraight_iff M).1 hs
      rw [hinj h, three_toggle_eq M hs] at hcX
      rcases Finset.mem_insert.1 hcX with e | e
      · exact M.crossing_ne.2.2 e.symm
      · exact hc (Finset.mem_of_mem_erase e)
  have hlayer : ∀ {B}, T.InIsotopyLayer B → ∀ (q : ∀ B B', StateHom (D := D) (D' := D') R ω B B'),
      (∀ B', B' ≠ B.image T.position → q B B' = 0) → ∀ C,
        ∑ B', q B B' ≫ edgeMap ω D' B' C = q B (B.image T.position) ≫
          edgeMap ω D' (B.image T.position) C := fun _ q hq C =>
    Finset.sum_eq_single _ (fun B' _ hB' => by rw [hq B' hB', Limits.zero_comp])
      fun h => absurd (Finset.mem_univ _) h
  have hnots : ∀ {B}, T.InIsotopyLayer B → ¬T.IsStraight B := fun hB hs =>
    ((three_isStraight_iff M).1 hs).1 (of_decide_eq_true hB)
  have hrzero : ∀ B B', T.InSummand B → ¬(T.InIsotopyLayer B ∧ B' = B.image T.position) →
      ¬(T.IsStraight B ∧ (B' = B.image T.position ∨ B' = (T.toggle B).image T.position)) →
        r B B' = 0 := fun B B' hB hi hs => κ.entry_rightLink_eq_zero M κ' hB hi hs
  choose v hv using fun (B : Finset (Fin D.numCrossings)) (hB : T.InIsotopyLayer B) =>
    hlocal B _ (.inl ⟨hB, rfl⟩) _ (hg' B (B.image T.position) (.inl hB))
  set u : Rˣ := v {M.crossingC} (decide_eq_true (Finset.mem_singleton_self _)) with hu
  -- one unit in the layer of the isotopy
  have hiso : ∀ B (hB : T.InIsotopyLayer B), v B hB = u := by
    have key : ∀ S : Finset (Fin D.numCrossings), M.crossingC ∉ S →
        ∀ hB, v (insert M.crossingC S) hB = u := by
      intro S
      induction S using Finset.induction with
      | empty => exact fun _ _ => rfl
      | insert x S hxS ih =>
        intro hcS
        rw [Finset.insert_comm]
        intro hB
        have hcx : x ≠ M.crossingC := fun e => hcS (e ▸ Finset.mem_insert_self _ _)
        have hS : T.InIsotopyLayer (insert M.crossingC S) :=
          decide_eq_true (Finset.mem_insert_self _ _)
        have hx : x ∉ insert M.crossingC S := by simp [hxS, hcx]
        have ih' := ih (fun h => hcS (Finset.mem_insert_of_mem h)) hS
        generalize hS' : insert M.crossingC S = S₀ at hS hx hB ih' ⊢
        have e₁ := (hd S₀ ((insert x S₀).image T.position) (.inl hS)).trans
          (hsum g' hzero S₀ _ hB)
        have e₂ := (hrd S₀ (.inl hS) ((insert x S₀).image T.position)).trans
          (hsum r hrzero S₀ _ hB)
        rw [hlayer hS g' fun B' h => hzero S₀ B' (.inl hS) (fun h' => h h'.2)
          fun h' => hnots hS h'.1, hv S₀ hS, ih', Linear.smul_comp, hv _ hB,
          Linear.comp_smul] at e₁
        rw [hlayer hS r fun B' h => hrzero S₀ B' (.inl hS) (fun h' => h h'.2)
          fun h' => hnots hS h'.1] at e₂
        have hwS : w S₀ (insert x S₀) = edgeMap ω D S₀ (insert x S₀) := by
          refine (Finset.sum_eq_single S₀ (fun A _ hA => ?_)
            fun h => absurd (Finset.mem_univ _) h).trans ?_
          · rw [κ.entry_leftLink_eq_zero M (.inl hS) hA fun h' => hnots hS h'.1, Limits.zero_comp]
          · rw [κ.entry_leftLink_self M, Category.id_comp]
        rw [hwS] at e₁ e₂
        refine Units.ext (sub_eq_zero.1 (hisotopy S₀ x hS hx _ ?_))
        rw [sub_smul, ← e₁, sub_eq_zero]
        exact congrArg ((u : R) • ·) e₂
    intro B hB
    have := key (B.erase M.crossingC) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase (of_decide_eq_true hB : M.crossingC ∈ B)] at this
    exact this hB
  -- the two entries of a straight state
  refine ⟨u, fun B B' hB => ?_⟩
  by_cases hi : T.InIsotopyLayer B ∧ B' = B.image T.position
  · obtain ⟨hi, rfl⟩ := hi
    rw [hv B hi, hiso B hi]
  by_cases hs : T.IsStraight B ∧ (B' = B.image T.position ∨ B' = (T.toggle B).image T.position)
  swap
  · rw [hzero B B' hB hi hs, κ.entry_rightLink_eq_zero M κ' hB hi hs, smul_zero]
  obtain ⟨hs, hB'⟩ := hs
  obtain ⟨hc, ha, hb⟩ := (three_isStraight_iff M).1 hs
  obtain ⟨c₁, hc₁⟩ := hlocal B _ (.inr ⟨hs, .inl rfl⟩) _ (hg' B (B.image T.position) hB)
  obtain ⟨c₂, hc₂⟩ :=
    hlocal B _ (.inr ⟨hs, .inr rfl⟩) _ (hg' B ((T.toggle B).image T.position) hB)
  have htb : M.crossingB ∈ T.toggle B := three_toggle_eq M hs ▸ Finset.mem_insert_self _ _
  have hne : B.image T.position ≠ (T.toggle B).image T.position := fun e => hb (by rwa [hinj e])
  have hpair : ∀ q : ∀ B B', StateHom (D := D) (D' := D') R ω B B',
      (∀ A, A ≠ B.image T.position → A ≠ (T.toggle B).image T.position → q B A = 0) → ∀ C,
      ∑ A, q B A ≫ edgeMap ω D' A C = q B (B.image T.position) ≫ edgeMap ω D' _ C +
        q B ((T.toggle B).image T.position) ≫ edgeMap ω D' _ C := fun q hq C => by
    refine Eq.trans ?_ (Finset.sum_pair (f := fun A => q B A ≫ edgeMap ω D' A C) hne)
    refine (Finset.sum_subset (Finset.subset_univ _) fun A _ hA => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hA
    rw [hq A hA.1 hA.2, Limits.zero_comp]
  have hoff : ∀ A, A ≠ B.image T.position → A ≠ (T.toggle B).image T.position →
      ¬(T.InIsotopyLayer B ∧ A = B.image T.position) ∧
        ¬(T.IsStraight B ∧ (A = B.image T.position ∨ A = (T.toggle B).image T.position)) :=
    fun A h₁ h₂ => ⟨fun h => h₁ h.2, fun h => h.2.elim h₁ h₂⟩
  have hnone : ∀ q : ∀ B B', StateHom (D := D) (D' := D') R ω B B',
      (∀ B B', T.InSummand B → ¬(T.InIsotopyLayer B ∧ B' = B.image T.position) →
        ¬(T.IsStraight B ∧ (B' = B.image T.position ∨ B' = (T.toggle B).image T.position)) →
          q B B' = 0) →
      ∑ B₁ ∈ Finset.univ.filter T.InSummand,
        w B B₁ ≫ q B₁ ((insert M.crossingB B).image T.position) = 0 := fun q hq => by
    refine Finset.sum_eq_zero fun B₁ hB₁ => ?_
    have hS := (Finset.mem_filter.1 hB₁).2
    rw [hq B₁ _ hS, Limits.comp_zero]
    · rintro ⟨hi₁, e⟩
      exact (three_corners M hs).2 (.inl (hinj e ▸ hi₁))
    · rintro ⟨hs₁, e | e⟩
      · exact (three_corners M hs).2 (hinj e ▸ hS)
      · have : M.crossingA ∈ T.toggle B₁ := hinj e ▸ Finset.mem_insert_of_mem ha
        rw [three_toggle_eq M hs₁] at this
        rcases Finset.mem_insert.1 this with h | h
        · exact M.crossing_ne.1 h
        · exact (Finset.mem_erase.1 h).1 rfl
  -- into the layer of the isotopy: the entry into the image is the unit times the formal one
  have hcX : T.InIsotopyLayer (insert M.crossingC B) :=
    decide_eq_true (Finset.mem_insert_self _ _)
  have h₁ : c₁ = u := by
    have hedge : edgeMap ω D' ((T.toggle B).image T.position)
        ((insert M.crossingC B).image T.position) = (0 : StateHom R ω _ _) := by
      refine if_neg fun h => ?_
      have hmem := h.1 (Finset.mem_image_of_mem T.position htb)
      rw [T.position.injective.mem_finset_image] at hmem
      rcases Finset.mem_insert.1 hmem with e | e
      · exact M.crossing_ne.2.2 e
      · exact hb e
    have hwX : w B (insert M.crossingC B) = edgeMap ω D B (insert M.crossingC B) := by
      refine (Finset.sum_eq_single B (fun A _ hA => ?_)
        fun h => absurd (Finset.mem_univ _) h).trans ?_
      · by_cases hA' : A = T.toggle B
        · subst hA'
          have : edgeMap ω D (T.toggle B) (insert M.crossingC B) = (0 : StateHom R ω _ _) := by
            refine if_neg fun h => ?_
            rcases Finset.mem_insert.1 (h.1 htb) with e | e
            · exact M.crossing_ne.2.2 e
            · exact hb e
          rw [this, Limits.comp_zero]
        · rw [κ.entry_leftLink_eq_zero M hB hA fun h' => hA' h'.2, Limits.zero_comp]
      · rw [κ.entry_leftLink_self M, Category.id_comp]
    have e₁ := (hd B ((insert M.crossingC B).image T.position) hB).trans (hsum g' hzero B _ hcX)
    have e₂ := (hrd B hB ((insert M.crossingC B).image T.position)).trans
      (hsum r hrzero B _ hcX)
    rw [hpair g' fun A h₁ h₂ => hzero B A hB (hoff A h₁ h₂).1 (hoff A h₁ h₂).2, hedge,
      Limits.comp_zero, add_zero, hc₁, hwX, hv _ hcX, hiso _ hcX, Linear.smul_comp,
      Linear.comp_smul] at e₁
    rw [hpair r fun A h₁ h₂ => hrzero B A hB (hoff A h₁ h₂).1 (hoff A h₁ h₂).2, hedge,
      Limits.comp_zero, add_zero, hwX] at e₂
    refine Units.ext (sub_eq_zero.1 ((hstraight B hs _).1 ?_))
    rw [sub_smul, ← e₁, sub_eq_zero]
    exact congrArg ((c₁ : R) • ·) e₂.symm
  -- into the state with both corners changed: both entries have one coefficient
  have h₂ : c₁ = c₂ := by
    have e₁ := (hd B ((insert M.crossingB B).image T.position) hB).trans (hnone g' hzero)
    have e₂ := (hrd B hB ((insert M.crossingB B).image T.position)).trans (hnone r hrzero)
    rw [hpair g' fun A h₁ h₂ => hzero B A hB (hoff A h₁ h₂).1 (hoff A h₁ h₂).2, hc₁, hc₂,
      Linear.smul_comp, Linear.smul_comp] at e₁
    rw [hpair r fun A h₁ h₂ => hrzero B A hB (hoff A h₁ h₂).1 (hoff A h₁ h₂).2] at e₂
    refine Units.ext (sub_eq_zero.1 ((hstraight B hs _).2 ?_)).symm
    rw [eq_neg_of_add_eq_zero_left e₂, smul_neg, neg_add_eq_sub] at e₁
    rw [sub_smul]
    exact e₁
  rcases hB' with rfl | rfl
  · rw [hc₁, h₁]
  · rw [hc₂, ← h₂, h₁]

end FormalComparison

end Canon.ClarkMorrisonWalker
