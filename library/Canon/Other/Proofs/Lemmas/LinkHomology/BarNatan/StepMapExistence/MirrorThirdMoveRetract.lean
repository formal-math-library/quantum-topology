import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveRetract

/-!
# The common retract of a third move in the second configuration as a complex

The links of the mirror images, turned upside down, that project onto the common retract of the
two sides are a chain map: an edge before the projection is the projection followed by its part
between states of the retract. The two formal maps between the sides are inverse up to homotopy.

## Main results

* `Canon.LinkHomology.ReidemeisterThreeData.sum_edgeMatrix_comp_mirrorEntry`;
* `Canon.LinkHomology.ReidemeisterThreeData.exists_homotopyEquiv_carrying_projections`.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterThreeData

open BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram CategoryTheory

variable (k : Type*) [CommRing k] {D D' : LinkDiagram}
  (M : ReidemeisterThreeData D.mirror D'.mirror)
  (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)

/-- A state of the retract is linked to itself by the identity. -/
theorem mirrorEntry_leftLink_self (J : Finset (Fin D.numCrossings)) :
    mirrorEntry k hD hD J J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
      (Jᶜ : Finset (Fin D.numCrossings))) = 𝟙 _ := by
  refine (congrArg (mirrorEntry k hD hD _ _) (M.leftLink_self _)).trans
    ((mirrorEntry_of_sum_eq rfl).trans
      ((pointSurface_congr k hD hD (R' := Eq) ?_ ?_).trans (pointSurface_eq_id k hD _)))
  · rintro p z ⟨z', p', rfl, rfl, rfl⟩
    exact ⟨_, _, rfl, rfl, rfl⟩
  · rintro p _ rfl
    obtain ⟨p', rfl⟩ := mirrorPoint_surjective D p
    exact ⟨_, _, ⟨p', p', rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Between two other states of the retract there is no link. -/
theorem mirrorEntry_leftLink_of_inSummand {J J₁ : Finset (Fin D.numCrossings)}
    (hJ₁ : M.InSummand (J₁ᶜ : Finset (Fin D.numCrossings))) (hne : J₁ ≠ J) :
    mirrorEntry k hD hD J₁ J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
      (J₁ᶜ : Finset (Fin D.numCrossings))) = 0 := by
  refine (congrArg (mirrorEntry k hD hD _ _)
    (M.leftLink_of_ne (fun e => hne (compl_injective e)) ?_)).trans (smul_zero _)
  rintro ⟨hc, e⟩
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  rcases (congrArg M.InSummand e).mp hJ₁ with h | ⟨-, h⟩
  · rcases Finset.mem_insert.1 h with h | h
    · exact hbc h.symm
    · exact hc (Finset.mem_of_mem_erase h)
  · exact h (Finset.mem_insert_self _ _)

open Classical in
/-- Both projections onto the common retract are chain maps for the differential that the edges
of the first diagram induce on it. -/
theorem sum_edgeMatrix_comp_mirrorEntry {J : Finset (Fin D.numCrossings)}
    (hJ : M.InSummand (Jᶜ : Finset (Fin D.numCrossings))) :
    (∀ A, ∑ C, edgeMatrix k hD A C ≫ mirrorEntry k hD hD C J
        (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D.numCrossings))) =
      ∑ J₁ with M.InSummand (J₁ᶜ : Finset (Fin D.numCrossings)), mirrorEntry k hD hD A J₁
          (M.leftLink (J₁ᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D.numCrossings))) ≫
        ∑ C, edgeMatrix k hD J₁ C ≫ mirrorEntry k hD hD C J
          (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D.numCrossings)))) ∧
    ∀ A, ∑ C, edgeMatrix k hD' A C ≫ mirrorEntry k hD' hD C J
        (M.rightLink (Jᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D'.numCrossings))) =
      ∑ J₁ with M.InSummand (J₁ᶜ : Finset (Fin D.numCrossings)), mirrorEntry k hD' hD A J₁
          (M.rightLink (J₁ᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D'.numCrossings))) ≫
        ∑ C, edgeMatrix k hD J₁ C ≫ mirrorEntry k hD hD C J
          (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D.numCrossings))) := by
  obtain ⟨Z, dZ, R, R', -, -, col, span⟩ := M.exists_mirror_retraction_pair k hD hD'
  obtain ⟨u, hl, hr⟩ := col J hJ
  choose c hc hc' using span
  let P : ∀ A J, LinkHomology.StateHom k hD hD A J := fun A J => mirrorEntry k hD hD A J
    (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D.numCrossings)))
  let w : ∀ J₁, LinkHomology.StateHom k hD hD J₁ J := fun J₁ =>
    ∑ z, ∑ z', c z J₁ ≫ dZ z z' ≫ u z'
  have key : ∀ {E : LinkDiagram} {hE : (ofLinkDiagram E).IsPlanar}
      (Q : DeformationRetraction (edgeMatrix k hE) dZ)
      (N : ∀ A (J₁ : Finset (Fin D.numCrossings)), LinkHomology.StateHom k hE hD A J₁),
      (∀ A, N A J = ∑ z, Q.f A z ≫ u z) →
      (∀ z A, Q.f A z =
        ∑ J₁ with M.InSummand (J₁ᶜ : Finset (Fin D.numCrossings)), N A J₁ ≫ c z J₁) →
      ∀ A, ∑ C, edgeMatrix k hE A C ≫ N C J =
        ∑ J₁ with M.InSummand (J₁ᶜ : Finset (Fin D.numCrossings)), N A J₁ ≫ w J₁ := by
    intro E hE Q N hN hQ A
    calc ∑ C, edgeMatrix k hE A C ≫ N C J
        = ∑ C, ∑ z', (edgeMatrix k hE A C ≫ Q.f C z') ≫ u z' :=
          Finset.sum_congr rfl fun C _ => by
            rw [hN C, Preadditive.comp_sum]
            exact Finset.sum_congr rfl fun z _ => (Category.assoc _ _ _).symm
      _ = ∑ z', (∑ z, Q.f A z ≫ dZ z z') ≫ u z' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [← Preadditive.sum_comp]
          refine congrArg (· ≫ u z') ((Mat_.comp_apply (edgeMatrix k hE) Q.f A z').symm.trans ?_)
          rw [Q.comm_f]
          exact Mat_.comp_apply Q.f dZ A z'
      _ = ∑ z', ∑ z, ∑ J₁ with M.InSummand (J₁ᶜ : Finset (Fin D.numCrossings)),
            N A J₁ ≫ c z J₁ ≫ dZ z z' ≫ u z' := by
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hQ z A, Preadditive.sum_comp, Preadditive.sum_comp]
          simp only [Category.assoc]
      _ = ∑ J₁ with M.InSummand (J₁ᶜ : Finset (Fin D.numCrossings)), N A J₁ ≫ w J₁ := by
          rw [Finset.sum_comm]
          simp only [w, Preadditive.comp_sum]
          exact (Finset.sum_congr rfl fun z _ => Finset.sum_comm).trans Finset.sum_comm
  have hP : ∀ z A, R.f A z =
      ∑ J₁ with M.InSummand (J₁ᶜ : Finset (Fin D.numCrossings)), P A J₁ ≫ c z J₁ := fun z A =>
    (hc z A).trans (Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl)
  have hw : ∀ J₁, M.InSummand (J₁ᶜ : Finset (Fin D.numCrossings)) →
      w J₁ = ∑ C, edgeMatrix k hD J₁ C ≫ P C J := fun J₁ hJ₁ => by
    refine Eq.symm ((key R P hl hP J₁).trans ((Finset.sum_eq_single J₁ (fun J₂ _ hne => ?_)
      fun h => absurd (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hJ₁)
        h).trans ?_))
    · rw [show P J₁ J₂ = 0 from M.mirrorEntry_leftLink_of_inSummand k hD hJ₁ hne.symm,
        Limits.zero_comp]
    · rw [show P J₁ J₁ = 𝟙 _ from M.mirrorEntry_leftLink_self k hD J₁, Category.id_comp]
  let N : ∀ A J₁, LinkHomology.StateHom k hD' hD A J₁ := fun A J₁ => mirrorEntry k hD' hD A J₁
    (M.rightLink (J₁ᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D'.numCrossings)))
  exact ⟨fun A => (key R P hl hP A).trans (Finset.sum_congr rfl fun J₁ hJ₁ =>
      congrArg (_ ≫ ·) (hw J₁ (Finset.mem_filter.1 hJ₁).2)),
    fun A => (key R' N hr (fun z A => (hc' z A).trans
        (Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl)) A).trans
      (Finset.sum_congr rfl fun J₁ hJ₁ => congrArg (_ ≫ ·) (hw J₁ (Finset.mem_filter.1 hJ₁).2))⟩

open Classical in
/-- In the layer where the slide is an isotopy it commutes with every edge between states of
that layer. -/
theorem edgeMatrix_comp_mirrorEntry_rightLink {S : Finset (Fin D.numCrossings)}
    {x : Fin D.numCrossings} (hS : M.crossingC ∈ ((insert x S)ᶜ : Finset (Fin D.numCrossings))) :
    edgeMatrix k hD' (S.image (finCongr (M.numCrossings_eq : D.numCrossings = D'.numCrossings)))
          ((insert x S).image (finCongr (M.numCrossings_eq : D.numCrossings = D'.numCrossings))) ≫
        mirrorEntry k hD' hD ((insert x S).image
            (finCongr (M.numCrossings_eq : D.numCrossings = D'.numCrossings))) (insert x S)
          (M.rightLink ((insert x S)ᶜ : Finset (Fin D.numCrossings))
            (((insert x S).image
                (finCongr (M.numCrossings_eq : D.numCrossings = D'.numCrossings)))ᶜ :
              Finset (Fin D'.numCrossings))) =
      mirrorEntry k hD' hD
          (S.image (finCongr (M.numCrossings_eq : D.numCrossings = D'.numCrossings))) S
          (M.rightLink (Sᶜ : Finset (Fin D.numCrossings))
            ((S.image (finCongr (M.numCrossings_eq : D.numCrossings = D'.numCrossings)))ᶜ :
                Finset (Fin D'.numCrossings))) ≫
        edgeMatrix k hD S (insert x S) := by
  have himage : ∀ T : Finset (Fin D.numCrossings),
      ((T.image (finCongr (M.numCrossings_eq : D.numCrossings = D'.numCrossings)))ᶜ :
          Finset (Fin D'.numCrossings)) =
        (Tᶜ : Finset (Fin D.numCrossings)).image M.samePlace := fun T => by
    ext y
    obtain ⟨y, rfl⟩ :=
        (finCongr (M.numCrossings_eq : D.numCrossings = D'.numCrossings)).surjective y
    refine Finset.mem_compl.trans (Iff.trans (not_congr (Equiv.injective _).mem_finset_image) ?_)
    exact Finset.mem_compl.symm.trans M.samePlace_injective.mem_finset_image.symm
  have hC : M.crossingC ∈ (Sᶜ : Finset (Fin D.numCrossings)) :=
    Finset.compl_subset_compl.2 (Finset.subset_insert x S) hS
  have hsum := (M.sum_edgeMatrix_comp_mirrorEntry k hD hD' (.inl hS)).2
    (S.image (finCongr (M.numCrossings_eq : D.numCrossings = D'.numCrossings)))
  refine Eq.trans ?_ (hsum.trans ?_)
  · refine (Finset.sum_eq_single (f := fun C => edgeMatrix k hD' (S.image _) C ≫
        mirrorEntry k hD' hD C (insert x S) (M.rightLink
          ((insert x S)ᶜ : Finset (Fin D.numCrossings)) (Cᶜ : Finset (Fin D'.numCrossings))))
      ((insert x S).image (finCongr (M.numCrossings_eq : D.numCrossings = D'.numCrossings)))
          (fun C _ hC' => ?_)
      fun h => absurd (Finset.mem_univ _) h).symm
    have : M.rightLink ((insert x S)ᶜ : Finset (Fin D.numCrossings))
        (Cᶜ : Finset (Fin D'.numCrossings)) = none := by
      exact (if_pos hS).trans
        (if_neg fun e => hC' (compl_injective (e.trans (himage _).symm)))
    exact (congrArg (_ ≫ ·) ((congrArg (mirrorEntry k hD' hD C _) this).trans (smul_zero _))).trans
      Limits.comp_zero
  · refine (Finset.sum_eq_single S (fun S₁ _ hne => ?_) fun h => ?_).trans ?_
    · suffices M.rightLink (S₁ᶜ : Finset (Fin D.numCrossings))
          ((S.image (finCongr (M.numCrossings_eq : D.numCrossings = D'.numCrossings)))ᶜ :
              Finset (Fin D'.numCrossings)) = none by
        exact (congrArg (· ≫ _) ((congrArg (mirrorEntry k hD' hD _ S₁) this).trans
          (smul_zero _))).trans Limits.zero_comp
      have hm := Finset.mem_image_of_mem M.samePlace hC
      rw [← himage] at hm
      simp only [rightLink]
      split_ifs with hc h₁ h₂ h₃
      · exact absurd (compl_injective (Finset.image_injective M.samePlace_injective
          ((himage S).symm.trans h₁))).symm hne
      · rfl
      · rw [h₂] at hm
        rcases Finset.mem_insert.1 hm with e | e
        · exact absurd (M.samePlace_injective e) M.crossing_ne.2.2.symm
        · exact absurd (M.samePlace_injective.mem_finset_image.1 (Finset.mem_of_mem_erase e)) hc
      · exact absurd (M.samePlace_injective.mem_finset_image.1 (h₃ ▸ hm)) hc
      · rfl
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl hC⟩) h
    · refine congrArg (_ ≫ ·) ((Finset.sum_eq_single
        (f := fun C => edgeMatrix k hD S C ≫ mirrorEntry k hD hD C (insert x S)
          (M.leftLink ((insert x S)ᶜ : Finset (Fin D.numCrossings))
            (Cᶜ : Finset (Fin D.numCrossings))))
        (insert x S) (fun C _ hC' => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_)
      · refine (congrArg (_ ≫ ·) ((congrArg (mirrorEntry k hD hD C _)
          (M.leftLink_of_ne (fun e => hC' (compl_injective e)) fun e => e.1 hS)).trans
            (smul_zero _))).trans Limits.comp_zero
      · exact (congrArg (_ ≫ ·) (M.mirrorEntry_leftLink_self k hD _)).trans (Category.comp_id _)

/-- The formal map of a third move in the second configuration that is given by a matrix and
carries the projection onto the common retract of the side after the move to that of the side
before it is a homotopy equivalence of degree zero. -/
theorem exists_homotopyEquiv_carrying_projections :
    ∃ (e : HomotopyEquiv ((ofLinkDiagram D).bracket k hD) ((ofLinkDiagram D').bracket k hD'))
      (F : allStates k hD ⟶ allStates k hD'),
      IsDegreeZero k hD hD' F ∧
      (∀ r, e.hom.f r =
        Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D').stateDegree F r r) ∧
      IsHomogeneousMap 0 e.hom ∧ IsHomogeneousMap 0 e.inv ∧
      (ReidemeisterMove.mirrorThree M).IsFormalMoveMap k hD hD' e.hom ∧
      ∀ B (J : Finset (Fin D.numCrossings)), M.InSummand (Jᶜ : Finset (Fin D.numCrossings)) →
        ∑ A, F B A ≫ mirrorEntry k hD' hD A J
            (M.rightLink (Jᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D'.numCrossings))) =
          mirrorEntry k hD hD B J
            (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Bᶜ : Finset (Fin D.numCrossings))) := by
  classical
  obtain ⟨Z, dZ, R, R', ⟨hF, hFh⟩, ⟨hG, hGh⟩, col, -⟩ :=
    M.exists_mirror_retraction_pair k hD hD'
  obtain ⟨e, he, hh, hh'⟩ := exists_homotopyEquiv_of_retraction_pair R R' hF hFh hG hGh
  refine ⟨e, R.f ≫ R'.g, hF, he, hh, hh', fun r B J hJ => ?_, fun B J hJ => ?_⟩
  · simp only [chainEntry, he, Mat_.block]
    obtain ⟨u, hl, hr⟩ := col _ hJ
    exact ((Finset.sum_congr rfl fun A' _ => congrArg (_ ≫ ·) (hr (layerState A'))).trans
      (sum_layer_comp_column R R' hF u B)).trans (hl (layerState B)).symm
  · obtain ⟨u, hl, hr⟩ := col J hJ
    calc ∑ A, (R.f ≫ R'.g) B A ≫ mirrorEntry k hD' hD A J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D'.numCrossings)))
        = ∑ z, ((R.f ≫ R'.g) ≫ R'.f) B z ≫ u z := by
          refine (Finset.sum_congr rfl fun A _ => (congrArg (_ ≫ ·) (hr A)).trans
            ((Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun z _ =>
              (Category.assoc _ _ _).symm))).trans (Finset.sum_comm.trans
                (Finset.sum_congr rfl fun z _ => (Preadditive.sum_comp _ _ _).symm.trans
                  (congrArg (· ≫ u z) (Mat_.comp_apply (R.f ≫ R'.g) R'.f B z).symm)))
      _ = _ := by
          refine Eq.trans ?_ (hl B).symm
          rw [Category.assoc, R'.g_f, Category.comp_id]

end Canon.LinkHomology.ReidemeisterThreeData
