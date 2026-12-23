import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointReverse

/-!
# The coefficients of a third move in the second configuration

Let every allowed entry of the projections onto the retract be a multiple of the formal one. The
edges out of the state below a straight one fix the coefficient of the correction before the
slide; after it, those edges and the edges inside the layer of the isotopy and out of it make all
coefficients one unit, as soon as no scalar kills the composites there.

## Main results

* `Canon.ClarkMorrisonWalker.FormalComparison.eq_entry_mirrorLeftLink`;
* `Canon.ClarkMorrisonWalker.FormalComparison.exists_unit_entry_mirrorRightLink`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)
open Triangle (ofMirrorThree)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive]
  {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  (M : ReidemeisterThreeData D.mirror D'.mirror)

private theorem straight_corners {J : Finset (Fin D.numCrossings)} :
    (ofMirrorThree M).IsStraight J ↔ (ofMirrorThree M).c ∈ J ∧ (ofMirrorThree M).a ∉ J ∧
      (ofMirrorThree M).b ∈ J :=
  ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨of_decide_eq_true h₁, of_decide_eq_false h₂, of_decide_eq_true h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨decide_eq_true h₁, decide_eq_false h₂, decide_eq_true h₃⟩⟩

private theorem layer_iff {J : Finset (Fin D.numCrossings)} :
    (ofMirrorThree M).InIsotopyLayer J ↔ (ofMirrorThree M).c ∉ J :=
  ⟨fun h => of_decide_eq_false h, fun h => decide_eq_false h⟩

private theorem corners_ne : (ofMirrorThree M).a ≠ (ofMirrorThree M).b ∧
    (ofMirrorThree M).a ≠ (ofMirrorThree M).c ∧ (ofMirrorThree M).b ≠ (ofMirrorThree M).c :=
  M.crossing_ne

private theorem toggle_corners {J : Finset (Fin D.numCrossings)}
    (hJ : (ofMirrorThree M).IsStraight J) :
    (ofMirrorThree M).a ∈ (ofMirrorThree M).toggle J ∧
      (ofMirrorThree M).b ∉ (ofMirrorThree M).toggle J ∧
      (ofMirrorThree M).c ∈ (ofMirrorThree M).toggle J := by
  obtain ⟨hc, ha, hb⟩ := (straight_corners M).1 hJ
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  simp [Triangle.toggle, Finset.mem_symmDiff, hc, ha, hb, hac.symm, hbc.symm]

private theorem erase_b_notMem {J : Finset (Fin D.numCrossings)}
    (hJ : (ofMirrorThree M).IsStraight J) :
    ¬(ofMirrorThree M).InSummand (J.erase (ofMirrorThree M).b) := by
  obtain ⟨hc, ha, hb⟩ := (straight_corners M).1 hJ
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  rintro (h | h)
  · exact (layer_iff M).1 h (Finset.mem_erase.2 ⟨hbc.symm, hc⟩)
  · exact Finset.notMem_erase _ _ ((straight_corners M).1 h).2.2

namespace FormalComparison

variable (κ : FormalComparison G hD) (κ' : FormalComparison G hD')

open scoped Classical in
/-- A projection by the identities and corrections of straight states that is a chain map cancels
the edges into a straight state from the state below it with both corners changed. -/
theorem edgeMap_add_correction_eq_zero {g : ∀ A J, StateHom (D := D) (D' := D) R ω A J}
    (hone : ∀ J, (ofMirrorThree M).InSummand J → g J J = 𝟙 _)
    (hzero : ∀ A J, (ofMirrorThree M).InSummand J → A ≠ J →
      ¬((ofMirrorThree M).IsStraight J ∧ A = (ofMirrorThree M).toggle J) → g A J = 0)
    (hd : ∀ A J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap ω D A C ≫ g C J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand, g A J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫ g C J)
    {J : Finset (Fin D.numCrossings)} (hJ : (ofMirrorThree M).IsStraight J) :
    edgeMap ω D (J.erase (ofMirrorThree M).b) J + edgeMap ω D (J.erase (ofMirrorThree M).b)
      ((ofMirrorThree M).toggle J) ≫
      g ((ofMirrorThree M).toggle J) J = 0 := by
  obtain ⟨hc, ha, hb⟩ := (straight_corners M).1 hJ
  have hne : (ofMirrorThree M).toggle J ≠ J := fun e => ha (e ▸ (toggle_corners M hJ).1)
  refine Eq.trans ?_ ((hd (J.erase (ofMirrorThree M).b) J (.inr hJ)).trans
    (Finset.sum_eq_zero fun J₁ hJ₁ => ?_))
  · rw [← Finset.sum_subset (Finset.subset_univ {J, (ofMirrorThree M).toggle J}) fun A _ hA => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hA
      rw [hzero A J (.inr hJ) hA.1 fun h => hA.2 h.2, Limits.comp_zero],
      Finset.sum_pair hne.symm, hone J (.inr hJ), Category.comp_id]
  · have hS := (Finset.mem_filter.1 hJ₁).2
    rw [hzero _ J₁ hS (fun e => by subst e; exact erase_b_notMem M hJ hS), Limits.zero_comp]
    rintro ⟨hs, e⟩
    exact ha (Finset.mem_of_mem_erase (e ▸ (toggle_corners M hs).1))

omit [G.Additive] in
/-- The formal projection of a state onto itself becomes the identity. -/
private theorem entry_mirrorLeftLink_self (J : Finset (Fin D.numCrossings)) :
    κ.entry κ (mirrorEntry R hD hD J J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
      (Jᶜ : Finset (Fin D.numCrossings)))) = 𝟙 _ :=
  (congrArg (κ.entry κ) (M.mirrorEntry_leftLink_self R hD J)).trans κ.entry_id

/-- The formal links join a state only to itself and, if straight, to its correction. -/
private theorem entry_mirrorLeftLink_eq_zero {A J : Finset (Fin D.numCrossings)}
    (hJ : (ofMirrorThree M).InSummand J) (hA : A ≠ J)
      (hs : ¬((ofMirrorThree M).IsStraight J ∧ A = (ofMirrorThree M).toggle J)) :
    κ.entry κ (mirrorEntry R hD hD A J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
      (Aᶜ : Finset (Fin D.numCrossings)))) = 0 := by
  suffices M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
      (Aᶜ : Finset (Fin D.numCrossings)) = none by
    exact (congrArg (κ.entry κ) ((congrArg (mirrorEntry R hD hD A J) this).trans
      (smul_zero _))).trans (κ.entry_zero κ)
  refine M.leftLink_of_ne (fun e => hA (compl_injective e)) fun ⟨hcJ, e⟩ => hs ?_
  have hst : (ofMirrorThree M).IsStraight J := (mirrorThree_isStraight_iff M).2
    ⟨hcJ, ((mirrorThree_inSummand_iff M).1 hJ).resolve_left hcJ⟩
  exact ⟨hst, compl_injective (e.trans (mirrorThree_compl_toggle M hst).symm)⟩

/-- The formal links after the slide join a state only to its image and, if straight, to the image
of its correction. -/
private theorem entry_mirrorRightLink_eq_zero {B' : Finset (Fin D'.numCrossings)}
    {J : Finset (Fin D.numCrossings)} (hJ : (ofMirrorThree M).InSummand J)
    (hi : ¬((ofMirrorThree M).InIsotopyLayer J ∧ B' = J.image (ofMirrorThree M).position))
    (hs : ¬((ofMirrorThree M).IsStraight J ∧ (B' = J.image (ofMirrorThree M).position ∨
      B' = ((ofMirrorThree M).toggle J).image (ofMirrorThree M).position))) :
    κ'.entry κ (mirrorEntry R hD' hD B' J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
      (B'ᶜ : Finset (Fin D'.numCrossings)))) = 0 := by
  suffices M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
      (B'ᶜ : Finset (Fin D'.numCrossings)) = none by
    exact (congrArg (κ'.entry κ) ((congrArg (mirrorEntry R hD' hD B' J) this).trans
      (smul_zero _))).trans (κ'.entry_zero κ)
  simp only [ReidemeisterThreeData.rightLink]
  split_ifs with hcJ h₁ h₂ h₃
  · exact absurd ⟨(mirrorThree_inIsotopyLayer_iff M).2 hcJ,
      compl_injective (h₁.trans (mirrorThree_compl_image M J).symm)⟩ hi
  · rfl
  · have hst : (ofMirrorThree M).IsStraight J := (mirrorThree_isStraight_iff M).2
      ⟨hcJ, ((mirrorThree_inSummand_iff M).1 hJ).resolve_left hcJ⟩
    refine absurd ⟨hst, .inr (compl_injective (h₂.trans ?_))⟩ hs
    refine Eq.trans ?_ (mirrorThree_compl_image M _).symm
    refine Eq.trans ?_
      (congrArg (Finset.image M.samePlace) (mirrorThree_compl_toggle M hst).symm)
    exact ((Finset.image_insert _ _ _).trans (congrArg (insert _)
      (Finset.image_erase M.samePlace_injective _ _))).symm
  · have hst : (ofMirrorThree M).IsStraight J := (mirrorThree_isStraight_iff M).2
      ⟨hcJ, ((mirrorThree_inSummand_iff M).1 hJ).resolve_left hcJ⟩
    exact absurd ⟨hst, .inl (compl_injective
      (h₃.trans (mirrorThree_compl_image M J).symm))⟩ hs
  · rfl

open scoped Classical in
/-- The formal projections become chain maps for the edges of the disoriented cubes. -/
private theorem sum_edgeMap_comp_entry (hD' : (ofLinkDiagram D').IsPlanar)
    (κ' : FormalComparison G hD')
      {J : Finset (Fin D.numCrossings)} (hJ : (ofMirrorThree M).InSummand J) :
    (∀ A, ∑ C, edgeMap ω D A C ≫ κ.entry κ (mirrorEntry R hD hD C J
        (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D.numCrossings)))) =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        κ.entry κ (mirrorEntry R hD hD A J₁ (M.leftLink (J₁ᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D.numCrossings)))) ≫
        ∑ C, edgeMap ω D J₁ C ≫ κ.entry κ (mirrorEntry R hD hD C J
          (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D.numCrossings))))) ∧
    ∀ A, ∑ C, edgeMap ω D' A C ≫ κ'.entry κ (mirrorEntry R hD' hD C J
        (M.rightLink (Jᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D'.numCrossings)))) =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        κ'.entry κ (mirrorEntry R hD' hD A J₁ (M.rightLink (J₁ᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D'.numCrossings)))) ≫
        ∑ C, edgeMap ω D J₁ C ≫ κ.entry κ (mirrorEntry R hD hD C J
          (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D.numCrossings)))) := by
  have hfilter : (Finset.univ.filter fun S : Finset (Fin D.numCrossings) =>
      M.InSummand (Sᶜ : Finset (Fin D.numCrossings))) =
        Finset.univ.filter (ofMirrorThree M).InSummand :=
    Finset.filter_congr fun x _ => (mirrorThree_inSummand_iff M).symm
  have hw : ∀ J₁, κ.entry κ (∑ C, edgeMatrix R hD J₁ C ≫ mirrorEntry R hD hD C J
      (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D.numCrossings))) :
        LinkHomology.StateHom R hD hD J₁ J) =
      ∑ C, edgeMap ω D J₁ C ≫ κ.entry κ (mirrorEntry R hD hD C J
        (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D.numCrossings)))) :=
    fun J₁ => (κ.entry_sum κ _ _).trans (Finset.sum_congr rfl fun C _ =>
      (κ.entry_comp κ κ _ _).trans (congrArg (· ≫ _) (κ.entry_edgeMatrix J₁ C)))
  have h := M.sum_edgeMatrix_comp_mirrorEntry R hD hD' ((mirrorThree_inSummand_iff M).1 hJ)
  refine ⟨fun A => (hw A).symm.trans ((congrArg (κ.entry κ) (h.1 A)).trans
      ((κ.entry_sum κ _ _).trans (Finset.sum_congr hfilter fun J₁ _ =>
        (κ.entry_comp κ κ _ _).trans (congrArg (_ ≫ ·) (hw J₁))))), fun A => ?_⟩
  refine Eq.trans ?_ ((congrArg (κ'.entry κ) (h.2 A)).trans
      ((κ'.entry_sum κ _ _).trans (Finset.sum_congr hfilter fun J₁ _ =>
        (κ'.entry_comp κ κ _ _).trans (congrArg (_ ≫ ·) (hw J₁)))))
  exact ((κ'.entry_sum κ _ _).trans (Finset.sum_congr rfl fun C _ =>
    (κ'.entry_comp κ' κ _ _).trans (congrArg (· ≫ _) (κ'.entry_edgeMatrix A C)))).symm

open scoped Classical in
/-- An allowed projection that is a chain map is the formal one. -/
theorem eq_entry_mirrorLeftLink (κ' : FormalComparison G hD')
    (hlocal : ∀ J, (ofMirrorThree M).IsStraight J → ∀ x,
      Triangle.IsReverseEntryOf R ω
        ((ofMirrorThree M).IsRetractEntry R J ((ofMirrorThree M).toggle J)) x →
      ∃ c : R, x = c • κ.entry κ (mirrorEntry R hD hD ((ofMirrorThree M).toggle J) J
        (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
          (((ofMirrorThree M).toggle J)ᶜ : Finset (Fin D.numCrossings)))))
    (hfree : ∀ J, (ofMirrorThree M).IsStraight J → ∀ c : R,
      c • edgeMap ω D (J.erase (ofMirrorThree M).b) J = 0 → c = 0)
    {g : ∀ A J, StateHom (D := D) (D' := D) R ω A J}
    (hg : ∀ A J, (ofMirrorThree M).InSummand J →
      Triangle.IsReverseEntryOf R ω ((ofMirrorThree M).IsRetractEntry R J A) (g A J))
    (hd : ∀ A J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap ω D A C ≫ g C J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand, g A J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫ g C J)
    (A J : Finset (Fin D.numCrossings)) (hJ : (ofMirrorThree M).InSummand J) :
    g A J = κ.entry κ (mirrorEntry R hD hD A J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
      (Aᶜ : Finset (Fin D.numCrossings)))) := by
  have hone : ∀ J, (ofMirrorThree M).InSummand J → g J J = 𝟙 _ := fun J hJ => by
    rcases hg J J hJ with ⟨c, f, hcf, hf, e⟩ | ⟨hno, -⟩
    · rw [Triangle.IsRetractEntry, if_pos rfl] at hcf
      obtain ⟨rfl, rfl⟩ := hcf
      rw [e, one_smul]
      exact ofSurface_reverse_crossingMate_refl D J hf
    · refine absurd ?_ (hno 1 (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) J J)
        (samePoint D)))
      rw [Triangle.IsRetractEntry, if_pos rfl]
      exact ⟨rfl, rfl⟩
  have hzero : ∀ A J, (ofMirrorThree M).InSummand J → A ≠ J →
      ¬((ofMirrorThree M).IsStraight J ∧ A = (ofMirrorThree M).toggle J) →
      g A J = 0 := fun A J hJ hA hs => by
    rcases hg A J hJ with ⟨c, f, hcf, -⟩ | ⟨-, h0⟩
    · rw [Triangle.IsRetractEntry, if_neg hA, if_neg hs] at hcf
      exact hcf.elim
    · exact h0
  by_cases hA : A = J
  · subst hA
    rw [hone A hJ, κ.entry_mirrorLeftLink_self M]
  by_cases hs : (ofMirrorThree M).IsStraight J ∧ A = (ofMirrorThree M).toggle J
  · obtain ⟨hs, rfl⟩ := hs
    obtain ⟨c, hc⟩ := hlocal J hs _ (hg _ J hJ)
    have h₀ := edgeMap_add_correction_eq_zero M (fun J _ => κ.entry_mirrorLeftLink_self M J)
      (fun A J hJ hA hs => κ.entry_mirrorLeftLink_eq_zero M hJ hA hs)
      (fun A J hJ => (κ.sum_edgeMap_comp_entry M hD' κ' hJ).1 A) hs
    have h₁ := edgeMap_add_correction_eq_zero M hone hzero hd hs
    rw [hc, Linear.comp_smul, eq_neg_of_add_eq_zero_right h₀, smul_neg] at h₁
    have hc1 : 1 - c = 0 := hfree J hs (1 - c) (by
      rw [sub_smul, one_smul, sub_eq_add_neg]
      exact h₁)
    rw [hc, ← sub_eq_zero.1 hc1, one_smul]
  · rw [hzero A J hJ hA hs, κ.entry_mirrorLeftLink_eq_zero M hJ hA hs]

open scoped Classical in
/-- An allowed projection after the slide that is a chain map is one unit times the formal one. -/
theorem exists_unit_entry_mirrorRightLink
    (hlocal : ∀ A J, (ofMirrorThree M).InIsotopyLayer J ∧ A = J.image (ofMirrorThree M).position ∨
      (ofMirrorThree M).IsStraight J ∧
        (A = J.image (ofMirrorThree M).position ∨
          A = ((ofMirrorThree M).toggle J).image (ofMirrorThree M).position) → ∀ x,
      Triangle.IsReverseEntryOf R ω ((ofMirrorThree M).IsSlideEntry R J A) x →
      ∃ u : Rˣ, x = (u : R) • κ'.entry κ (mirrorEntry R hD' hD A J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            (Aᶜ : Finset (Fin D'.numCrossings)))))
    (hisotopy : ∀ J x, (ofMirrorThree M).InIsotopyLayer J →
      (ofMirrorThree M).InIsotopyLayer (insert x J) → x ∉ J → ∀ c : R,
      c • (κ'.entry κ (mirrorEntry R hD' hD (J.image (ofMirrorThree M).position) J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            ((J.image (ofMirrorThree M).position)ᶜ : Finset (Fin D'.numCrossings)))) ≫
        edgeMap ω D J (insert x J)) = 0 → c = 0)
    (hstraight : ∀ J, (ofMirrorThree M).IsStraight J → ∀ c : R,
      (c • (κ'.entry κ
        (mirrorEntry R hD' hD ((J.erase (ofMirrorThree M).c).image (ofMirrorThree M).position)
        (J.erase (ofMirrorThree M).c)
          (M.rightLink ((J.erase (ofMirrorThree M).c)ᶜ : Finset (Fin D.numCrossings))
            (((J.erase (ofMirrorThree M).c).image (ofMirrorThree M).position)ᶜ : Finset
              (Fin D'.numCrossings)))) ≫
        edgeMap ω D (J.erase (ofMirrorThree M).c) J) = 0 → c = 0) ∧
      (c • (edgeMap ω D' ((J.erase (ofMirrorThree M).b).image (ofMirrorThree M).position)
        (((ofMirrorThree M).toggle J).image (ofMirrorThree M).position) ≫
        κ'.entry κ (mirrorEntry R hD' hD
          (((ofMirrorThree M).toggle J).image (ofMirrorThree M).position) J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            ((((ofMirrorThree M).toggle J).image (ofMirrorThree M).position)ᶜ :
              Finset (Fin D'.numCrossings))))) = 0 → c = 0))
    {g' : ∀ A J, StateHom (D := D') (D' := D) R ω A J}
    (hg' : ∀ A J, (ofMirrorThree M).InSummand J →
      Triangle.IsReverseEntryOf R ω ((ofMirrorThree M).IsSlideEntry R J A) (g' A J))
    (hd : ∀ A J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap ω D' A C ≫ g' C J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand, g' A J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫
        κ.entry κ (mirrorEntry R hD hD C J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
          (Cᶜ : Finset (Fin D.numCrossings))))) :
    ∃ u : Rˣ, ∀ A J, (ofMirrorThree M).InSummand J →
      g' A J = (u : R) • κ'.entry κ (mirrorEntry R hD' hD A J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            (Aᶜ : Finset (Fin D'.numCrossings)))) := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  set r : ∀ A J, StateHom (D := D') (D' := D) R ω A J := fun A J =>
    κ'.entry κ (mirrorEntry R hD' hD A J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            (Aᶜ : Finset (Fin D'.numCrossings)))) with hr
  set w : ∀ J₁ J, StateHom (D := D) (D' := D) R ω J₁ J := fun J₁ J =>
    ∑ C, edgeMap ω D J₁ C ≫ κ.entry κ (mirrorEntry R hD hD C J
      (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D.numCrossings)))) with hw
  have hrd : ∀ J, (ofMirrorThree M).InSummand J → ∀ A, ∑ C, edgeMap ω D' A C ≫ r C J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand, r A J₁ ≫ w J₁ J :=
    fun J hJ => (κ.sum_edgeMap_comp_entry M hD' κ' hJ).2
  have hinj : Function.Injective fun B : Finset (Fin D.numCrossings)
      => B.image (ofMirrorThree M).position :=
    Finset.image_injective (ofMirrorThree M).position.injective
  have hrzero : ∀ A J, (ofMirrorThree M).InSummand J →
      ¬((ofMirrorThree M).InIsotopyLayer J ∧ A = J.image (ofMirrorThree M).position) →
      ¬((ofMirrorThree M).IsStraight J ∧
        (A = J.image (ofMirrorThree M).position ∨
          A = ((ofMirrorThree M).toggle J).image (ofMirrorThree M).position)) →
        r A J = 0 := fun A J hJ hi hs => κ.entry_mirrorRightLink_eq_zero M κ' hJ hi hs
  have hzero : ∀ A J, (ofMirrorThree M).InSummand J →
      ¬((ofMirrorThree M).InIsotopyLayer J ∧ A = J.image (ofMirrorThree M).position) →
      ¬((ofMirrorThree M).IsStraight J ∧
        (A = J.image (ofMirrorThree M).position ∨
          A = ((ofMirrorThree M).toggle J).image (ofMirrorThree M).position)) →
        g' A J = 0 := fun A J hJ hi hs => by
    rcases hg' A J hJ with ⟨c, f, hcf, -⟩ | ⟨-, h0⟩
    · rw [Triangle.IsSlideEntry, if_neg hi, if_neg hs] at hcf
      exact hcf.elim
    · exact h0
  have hnots : ∀ {J}, (ofMirrorThree M).InIsotopyLayer J → ¬(ofMirrorThree M).IsStraight J :=
      fun hJ hs =>
    (layer_iff M).1 hJ ((straight_corners M).1 hs).1
  -- the sums for a family with these supports out of a state of the layer of the isotopy
  have hsum : ∀ q : ∀ A J, StateHom (D := D') (D' := D) R ω A J,
      (∀ A J, (ofMirrorThree M).InSummand J →
        ¬((ofMirrorThree M).InIsotopyLayer J ∧ A = J.image (ofMirrorThree M).position) →
        ¬((ofMirrorThree M).IsStraight J ∧
          (A = J.image (ofMirrorThree M).position ∨
            A = ((ofMirrorThree M).toggle J).image (ofMirrorThree M).position)) →
          q A J = 0) →
      ∀ S J, (ofMirrorThree M).InIsotopyLayer S →
        ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
          q (S.image (ofMirrorThree M).position) J₁ ≫ w J₁ J =
          q (S.image (ofMirrorThree M).position) S ≫ w S J := fun q hq S J hS => by
    refine Finset.sum_eq_single S (fun J₁ hJ₁ hne => ?_)
      fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl hS⟩) h
    rw [hq _ J₁ (Finset.mem_filter.1 hJ₁).2 (fun h => hne (hinj h.2).symm), Limits.zero_comp]
    rintro ⟨hs, h | h⟩
    · exact hne (hinj h).symm
    · exact (layer_iff M).1 hS (hinj h ▸ (toggle_corners M hs).2.2)
  choose v hv using fun (J : Finset (Fin D.numCrossings)) (hJ : (ofMirrorThree M).InIsotopyLayer J)
    =>
    hlocal (J.image (ofMirrorThree M).position) J (.inl ⟨hJ, rfl⟩) _ (hg' _ J (.inl hJ))
  set u : Rˣ := v ∅ ((layer_iff M).2 (Finset.notMem_empty _)) with hu
  -- one unit in the layer of the isotopy
  have hiso : ∀ J (hJ : (ofMirrorThree M).InIsotopyLayer J), v J hJ = u := by
    intro J
    induction J using Finset.induction with
    | empty => exact fun _ => rfl
    | insert x S hxS ih =>
      intro hJ
      have hS : (ofMirrorThree M).InIsotopyLayer S :=
        (layer_iff M).2 fun h => (layer_iff M).1 hJ (Finset.mem_insert_of_mem h)
      have hcol : ∀ q : ∀ A J, StateHom (D := D') (D' := D) R ω A J,
          (∀ A, A ≠ (insert x S).image (ofMirrorThree M).position → q A (insert x S) = 0) →
          ∑ C, edgeMap ω D' (S.image (ofMirrorThree M).position) C ≫ q C (insert x S) =
            edgeMap ω D' (S.image (ofMirrorThree M).position)
              ((insert x S).image (ofMirrorThree M).position) ≫
              q ((insert x S).image (ofMirrorThree M).position) (insert x S) := fun q hq =>
        Finset.sum_eq_single _ (fun C _ hC => by rw [hq C hC, Limits.comp_zero])
          fun h => absurd (Finset.mem_univ _) h
      have hwS : w S (insert x S) = edgeMap ω D S (insert x S) := by
        refine (Finset.sum_eq_single (insert x S) (fun C _ hC => ?_)
          fun h => absurd (Finset.mem_univ _) h).trans ?_
        · rw [κ.entry_mirrorLeftLink_eq_zero M (.inl hJ) hC fun h' => hnots hJ h'.1,
            Limits.comp_zero]
        · rw [κ.entry_mirrorLeftLink_self M, Category.comp_id]
      have e₁ :=
          (hd (S.image (ofMirrorThree M).position) (insert x S) (.inl hJ)).trans
        (hsum g' hzero S _ hS)
      have e₂ := (hrd (insert x S) (.inl hJ) (S.image (ofMirrorThree M).position)).trans
        (hsum r hrzero S _ hS)
      rw [hcol g' fun A h => hzero A _ (.inl hJ) (fun h' => h h'.2) fun h' => hnots hJ h'.1,
        hv _ hJ, Linear.comp_smul, hwS, hv S hS, ih hS, Linear.smul_comp] at e₁
      rw [hcol r fun A h => hrzero A _ (.inl hJ) (fun h' => h h'.2) fun h' => hnots hJ h'.1,
        hwS] at e₂
      refine Units.ext (sub_eq_zero.1 (hisotopy S x hS hJ hxS _ ?_))
      rw [sub_smul, ← e₁, sub_eq_zero]
      exact (congrArg ((v _ hJ : R) • ·) e₂).symm
  -- the two entries of a straight state
  refine ⟨u, fun A J hJ => ?_⟩
  by_cases hi : (ofMirrorThree M).InIsotopyLayer J ∧ A = J.image (ofMirrorThree M).position
  · obtain ⟨hi, rfl⟩ := hi
    rw [hv J hi, hiso J hi]
  by_cases hs : (ofMirrorThree M).IsStraight J ∧
      (A = J.image (ofMirrorThree M).position ∨
          A = ((ofMirrorThree M).toggle J).image (ofMirrorThree M).position)
  swap
  · rw [hzero A J hJ hi hs, κ.entry_mirrorRightLink_eq_zero M κ' hJ hi hs, smul_zero]
  obtain ⟨hs, hA⟩ := hs
  obtain ⟨hc, ha, hb⟩ := (straight_corners M).1 hs
  obtain ⟨hta, htb, htc⟩ := toggle_corners M hs
  obtain ⟨c₁, hc₁⟩ :=
      hlocal (J.image (ofMirrorThree M).position) J (.inr ⟨hs, .inl rfl⟩) _ (hg' _ J hJ)
  obtain ⟨c₂, hc₂⟩ :=
    hlocal (((ofMirrorThree M).toggle J).image (ofMirrorThree M).position) J (.inr ⟨hs, .inr rfl⟩)
      _ (hg' _ J hJ)
  have hne : J.image (ofMirrorThree M).position ≠ ((ofMirrorThree M).toggle J).image
      (ofMirrorThree M).position :=
    fun e => ha (by rwa [hinj e])
  have hpair : ∀ q : ∀ A J, StateHom (D := D') (D' := D) R ω A J,
      (∀ A J, (ofMirrorThree M).InSummand J →
        ¬((ofMirrorThree M).InIsotopyLayer J ∧ A = J.image (ofMirrorThree M).position) →
        ¬((ofMirrorThree M).IsStraight J ∧
          (A = J.image (ofMirrorThree M).position ∨
            A = ((ofMirrorThree M).toggle J).image (ofMirrorThree M).position)) →
          q A J = 0) → ∀ P,
      ∑ C, edgeMap ω D' P C ≫ q C J =
        edgeMap ω D' P (J.image (ofMirrorThree M).position) ≫
          q (J.image (ofMirrorThree M).position) J +
          edgeMap ω D' P (((ofMirrorThree M).toggle J).image (ofMirrorThree M).position) ≫
            q (((ofMirrorThree M).toggle J).image (ofMirrorThree M).position) J := fun q hq P => by
    refine Eq.trans ?_ (Finset.sum_pair (f := fun C => edgeMap ω D' P C ≫ q C J) hne)
    refine (Finset.sum_subset (Finset.subset_univ _) fun C _ hC => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hC
    rw [hq C J hJ (fun h => hC.1 h.2) fun h => h.2.elim hC.1 hC.2, Limits.comp_zero]
  have hnone : ∀ q : ∀ A J, StateHom (D := D') (D' := D) R ω A J,
      (∀ A J, (ofMirrorThree M).InSummand J →
        ¬((ofMirrorThree M).InIsotopyLayer J ∧ A = J.image (ofMirrorThree M).position) →
        ¬((ofMirrorThree M).IsStraight J ∧
          (A = J.image (ofMirrorThree M).position ∨
            A = ((ofMirrorThree M).toggle J).image (ofMirrorThree M).position)) →
          q A J = 0) →
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        q ((J.erase (ofMirrorThree M).b).image (ofMirrorThree M).position) J₁ ≫ w J₁ J = 0 :=
          fun q hq => by
    refine Finset.sum_eq_zero fun J₁ hJ₁ => ?_
    have hS := (Finset.mem_filter.1 hJ₁).2
    rw [hq _ J₁ hS, Limits.zero_comp]
    · rintro ⟨hi₁, e⟩
      exact erase_b_notMem M hs (.inl (hinj e ▸ hi₁))
    · rintro ⟨hs₁, e | e⟩
      · exact erase_b_notMem M hs (hinj e ▸ hS)
      · exact ha (Finset.mem_of_mem_erase (hinj e ▸ (toggle_corners M hs₁).1))
  -- out of the layer of the isotopy: the entry into the image is the unit times the formal one
  have hcX : (ofMirrorThree M).InIsotopyLayer (J.erase (ofMirrorThree M).c) :=
      (layer_iff M).2 (Finset.notMem_erase _ _)
  have h₁ : c₁ = u := by
    have hbX : (ofMirrorThree M).b ∈ J.erase (ofMirrorThree M).c := Finset.mem_erase.2 ⟨hbc, hb⟩
    have hedge : edgeMap ω D' ((J.erase (ofMirrorThree M).c).image (ofMirrorThree M).position)
        (((ofMirrorThree M).toggle J).image (ofMirrorThree M).position) = (0 : StateHom R ω _ _) :=
          by
      refine if_neg fun h => htb ?_
      exact (ofMirrorThree M).position.injective.mem_finset_image.1
        (h.1 (Finset.mem_image_of_mem (ofMirrorThree M).position hbX))
    have hwX : w (J.erase (ofMirrorThree M).c) J = edgeMap ω D (J.erase (ofMirrorThree M).c) J := by
      refine (Finset.sum_eq_single J (fun C _ hC => ?_)
        fun h => absurd (Finset.mem_univ _) h).trans ?_
      · by_cases hC' : C = (ofMirrorThree M).toggle J
        · subst hC'
          have : edgeMap ω D (J.erase (ofMirrorThree M).c) ((ofMirrorThree M).toggle J) =
              (0 : StateHom R ω _ _) :=
            if_neg fun h => htb (h.1 hbX)
          rw [this, Limits.zero_comp]
        · rw [κ.entry_mirrorLeftLink_eq_zero M hJ hC fun h' => hC' h'.2, Limits.comp_zero]
      · rw [κ.entry_mirrorLeftLink_self M, Category.comp_id]
    have e₁ :=
        (hd ((J.erase (ofMirrorThree M).c).image (ofMirrorThree M).position) J hJ).trans
      (hsum g' hzero _ J hcX)
    have e₂ :=
        (hrd J hJ ((J.erase (ofMirrorThree M).c).image (ofMirrorThree M).position)).trans
      (hsum r hrzero _ J hcX)
    rw [hpair g' hzero, hedge, Limits.zero_comp, add_zero, hc₁, hwX, hv _ hcX, hiso _ hcX,
      Linear.smul_comp, Linear.comp_smul] at e₁
    rw [hpair r hrzero, hedge, Limits.zero_comp, add_zero, hwX] at e₂
    refine Units.ext (sub_eq_zero.1 ((hstraight J hs _).1 ?_))
    rw [sub_smul, ← e₁, sub_eq_zero]
    exact congrArg ((c₁ : R) • ·) e₂.symm
  -- out of the state with both corners changed: both entries have one coefficient
  have h₂ : c₁ = c₂ := by
    have e₁ :=
        (hd ((J.erase (ofMirrorThree M).b).image (ofMirrorThree M).position) J hJ).trans
      (hnone g' hzero)
    have e₂ :=
        (hrd J hJ ((J.erase (ofMirrorThree M).b).image (ofMirrorThree M).position)).trans
      (hnone r hrzero)
    rw [hpair g' hzero, hc₁, hc₂, Linear.comp_smul, Linear.comp_smul] at e₁
    rw [hpair r hrzero] at e₂
    refine Units.ext (sub_eq_zero.1 ((hstraight J hs _).2 ?_)).symm
    rw [eq_neg_of_add_eq_zero_left e₂, smul_neg, neg_add_eq_sub] at e₁
    rw [sub_smul]
    exact e₁
  rcases hA with rfl | rfl
  · rw [hc₁, h₁]
  · rw [hc₂, ← h₂, h₁]

end FormalComparison

end Canon.ClarkMorrisonWalker
