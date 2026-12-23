import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Uniqueness

/-!
# The common retract of a third move as a complex

The links that include the common retract of the two sides of a third move are a chain map: an
edge after the inclusion is its part between states of the retract, followed by the inclusion.
The two formal maps between the sides are inverse up to homotopy.

## Main results

* `Canon.LinkHomology.exists_homotopyEquiv_of_retraction_pair`;
* `Canon.LinkHomology.ReidemeisterThreeData.sum_linkEntry_comp_edgeMatrix`;
* `Canon.LinkHomology.ReidemeisterThreeData.exists_homotopyEquiv_carrying_inclusions`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram CategoryTheory

/-- Two retractions onto one matrix with composites of degree zero give a homotopy equivalence of
the brackets, by the composites. -/
theorem exists_homotopyEquiv_of_retraction_pair {k : Type*} [CommRing k] {D D' : LinkDiagram}
    {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    {Z : Mat_ (UndottedCob k 0)} {dZ : Z ⟶ Z} (R : DeformationRetraction (edgeMatrix k hD) dZ)
    (R' : DeformationRetraction (edgeMatrix k hD') dZ)
    (hF : IsDegreeZero k hD hD' (R.f ≫ R'.g)) (hFh : IsHomogeneousMatrix 0 (R.f ≫ R'.g))
    (hG : IsDegreeZero k hD' hD (R'.f ≫ R.g)) (hGh : IsHomogeneousMatrix 0 (R'.f ≫ R.g)) :
    ∃ e : HomotopyEquiv ((ofLinkDiagram D).bracket k hD) ((ofLinkDiagram D').bracket k hD'),
      (∀ r, e.hom.f r = Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D').stateDegree
        (R.f ≫ R'.g) r r) ∧
      IsHomogeneousMap 0 e.hom ∧ IsHomogeneousMap 0 e.inv := by
  classical
  obtain ⟨φ, hφ⟩ := exists_hom_of_matrix hF
    (by rw [← Category.assoc, R.comm_f, Category.assoc, R'.comm_g, Category.assoc])
  obtain ⟨ψ, hψ⟩ := exists_hom_of_matrix hG
    (by rw [← Category.assoc, R'.comm_f, Category.assoc, R.comm_g, Category.assoc])
  have hφ' : ∀ r, φ.f r = Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D').stateDegree
      (R.f ≫ R'.g) r r := fun r => Mat_.hom_ext _ _ (hφ r)
  have hψ' : ∀ r, ψ.f r = Mat_.block (ofLinkDiagram D').stateDegree (ofLinkDiagram D).stateDegree
      (R'.f ≫ R.g) r r := fun r => Mat_.hom_ext _ _ (hψ r)
  have hcomp : ∀ r, (φ ≫ ψ).f r = Mat_.block (ofLinkDiagram D).stateDegree
      (ofLinkDiagram D).stateDegree ((R.f ≫ R'.g) ≫ R'.f ≫ R.g) r r := fun r => by
    rw [HomologicalComplex.comp_f, hφ', hψ']
    exact (Mat_.block_comp _ _ _ (R.f ≫ R'.g) (R'.f ≫ R.g) hF (add_zero r)).symm
  have hcomp' : ∀ r, (ψ ≫ φ).f r = Mat_.block (ofLinkDiagram D').stateDegree
      (ofLinkDiagram D').stateDegree ((R'.f ≫ R.g) ≫ R.f ≫ R'.g) r r := fun r => by
    rw [HomologicalComplex.comp_f, hφ', hψ']
    exact (Mat_.block_comp _ _ _ (R'.f ≫ R.g) (R.f ≫ R'.g) hG (add_zero r)).symm
  have hone : ∀ (E : LinkDiagram) (hE : (ofLinkDiagram E).IsPlanar) (r : ℤ),
      (𝟙 ((ofLinkDiagram E).bracket k hE) : (ofLinkDiagram E).bracket k hE ⟶ _).f r =
        Mat_.block (ofLinkDiagram E).stateDegree (ofLinkDiagram E).stateDegree
          (𝟙 (allStates k hE)) r r := fun E hE r =>
    (Mat_.block_id (M := allStates k hE) _ r).symm
  obtain ⟨H₁⟩ := nonempty_homotopy_of_matrix (H := -R.h) hcomp (hone D hD) <| by
    conv_rhs => rw [← R.homotopy]
    rw [Category.assoc, ← Category.assoc R'.g, R'.g_f, Category.id_comp, Preadditive.comp_neg,
      Preadditive.neg_comp]
    abel
  obtain ⟨H₂⟩ := nonempty_homotopy_of_matrix (H := -R'.h) hcomp' (hone D' hD') <| by
    conv_rhs => rw [← R'.homotopy]
    rw [Category.assoc, ← Category.assoc R.g, R.g_f, Category.id_comp, Preadditive.comp_neg,
      Preadditive.neg_comp]
    abel
  refine ⟨⟨φ, ψ, H₁, H₂⟩, hφ', fun r i j => ?_, fun r i j => ?_⟩
  · exact (congrArg (· ∈ UndottedCob.homDegree k 0 _ _) (hφ r i j)).mpr (hFh _ _)
  · exact (congrArg (· ∈ UndottedCob.homDegree k 0 _ _) (hψ r i j)).mpr (hGh _ _)

end Canon.LinkHomology

namespace Canon.LinkHomology.ReidemeisterThreeData

open BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram CategoryTheory

variable (k : Type*) [CommRing k] {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')
  (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)

/-- Between two states of the retract the link is the identity or there is none. -/
theorem linkEntry_leftLink_of_inSummand {S S₁ : Finset (Fin D.numCrossings)}
    (hS₁ : M.InSummand S₁) (hne : S₁ ≠ S) :
    linkEntry k hD hD S S₁ (M.leftLink S S₁) = 0 := by
  rw [leftLink, if_neg hne, if_neg]
  · rfl
  · rintro ⟨hc, rfl⟩
    obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
    rcases hS₁ with h | ⟨-, h⟩
    · rcases Finset.mem_insert.1 h with h | h
      · exact hbc h.symm
      · exact hc (Finset.mem_of_mem_erase h)
    · exact h (Finset.mem_insert_self _ _)

open Classical in
/-- Both inclusions of the common retract are chain maps for the differential that the edges of
the first diagram induce on it. -/
theorem sum_linkEntry_comp_edgeMatrix {S : Finset (Fin D.numCrossings)} (hS : M.InSummand S) :
    (∀ C, ∑ A, linkEntry k hD hD S A (M.leftLink S A) ≫ edgeMatrix k hD A C =
      ∑ S₁ with M.InSummand S₁,
        (∑ A, linkEntry k hD hD S A (M.leftLink S A) ≫ edgeMatrix k hD A S₁) ≫
          linkEntry k hD hD S₁ C (M.leftLink S₁ C)) ∧
    ∀ C, ∑ A, linkEntry k hD hD' S A (M.rightLink S A) ≫ edgeMatrix k hD' A C =
      ∑ S₁ with M.InSummand S₁,
        (∑ A, linkEntry k hD hD S A (M.leftLink S A) ≫ edgeMatrix k hD A S₁) ≫
          linkEntry k hD hD' S₁ C (M.rightLink S₁ C) := by
  obtain ⟨Z, dZ, R, R', -, -, row, span⟩ :=
    M.exists_retraction_pair k hD hD'
  obtain ⟨u, hl, hr⟩ := row S hS
  choose c hc hc' using span
  let L : ∀ B A, LinkHomology.StateHom k hD hD B A := fun B A =>
    linkEntry k hD hD B A (M.leftLink B A)
  let w : ∀ S₁, LinkHomology.StateHom k hD hD S S₁ := fun S₁ =>
    ∑ z, ∑ z', u z ≫ dZ z z' ≫ c z' S₁
  have key : ∀ {E : LinkDiagram} {hE : (ofLinkDiagram E).IsPlanar}
      (Q : DeformationRetraction (edgeMatrix k hE) dZ)
          (N : ∀ B A, LinkHomology.StateHom k hD hE B A),
      (∀ A, N S A = ∑ z, u z ≫ Q.g z A) →
      (∀ z A, Q.g z A = ∑ S₁ with M.InSummand S₁, c z S₁ ≫ N S₁ A) →
      ∀ C, ∑ A, N S A ≫ edgeMatrix k hE A C = ∑ S₁ with M.InSummand S₁, w S₁ ≫ N S₁ C := by
    intro E hE Q N hN hQ C
    calc ∑ A, N S A ≫ edgeMatrix k hE A C
        = ∑ A, ∑ z, u z ≫ Q.g z A ≫ edgeMatrix k hE A C :=
          Finset.sum_congr rfl fun A _ => by
            rw [hN A, Preadditive.sum_comp]
            exact Finset.sum_congr rfl fun z _ => Category.assoc _ _ _
      _ = ∑ z, u z ≫ ∑ z', dZ z z' ≫ Q.g z' C := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Preadditive.comp_sum]
          refine congrArg (u z ≫ ·) ((Mat_.comp_apply Q.g (edgeMatrix k hE) z C).symm.trans ?_)
          rw [← Q.comm_g]
          exact Mat_.comp_apply dZ Q.g z C
      _ = ∑ z, ∑ z', ∑ S₁ with M.InSummand S₁, (u z ≫ dZ z z' ≫ c z' S₁) ≫ N S₁ C := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [hQ z' C, Preadditive.comp_sum, Preadditive.comp_sum]
          simp only [Category.assoc]
      _ = ∑ S₁ with M.InSummand S₁, w S₁ ≫ N S₁ C := by
          simp only [w, Preadditive.sum_comp]
          exact (Finset.sum_congr rfl fun z _ => Finset.sum_comm).trans Finset.sum_comm
  have hw : ∀ S₁, M.InSummand S₁ → w S₁ = ∑ A, L S A ≫ edgeMatrix k hD A S₁ := fun S₁ hS₁ => by
    refine Eq.symm ((key R L hl hc S₁).trans ((Finset.sum_eq_single S₁ (fun S₂ _ hne => ?_)
      fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₁⟩) h).trans ?_))
    · rw [show L S₂ S₁ = 0 from M.linkEntry_leftLink_of_inSummand k hD hS₁ hne.symm,
        Limits.comp_zero]
    · simp only [L, leftLink, if_pos, linkEntry, Option.elim_some, pointSurface_eq_id,
        Category.comp_id]
  exact ⟨fun C => (key R L hl hc C).trans (Finset.sum_congr rfl fun S₁ hS₁ =>
      congrArg (· ≫ _) (hw S₁ (Finset.mem_filter.1 hS₁).2)),
    fun C => (key R' (fun B A => linkEntry k hD hD' B A (M.rightLink B A)) hr hc' C).trans
      (Finset.sum_congr rfl fun S₁ hS₁ =>
        congrArg (· ≫ _) (hw S₁ (Finset.mem_filter.1 hS₁).2))⟩

open Classical in
/-- In the layer where the slide is an isotopy it commutes with every edge. -/
theorem linkEntry_rightLink_comp_edgeMatrix {S : Finset (Fin D.numCrossings)}
    (hS : M.crossingC ∈ S) (x : Fin D.numCrossings) :
    linkEntry k hD hD' S (S.image M.samePlace) (M.rightLink S (S.image M.samePlace)) ≫
        edgeMatrix k hD' (S.image M.samePlace) ((insert x S).image M.samePlace) =
      edgeMatrix k hD S (insert x S) ≫ linkEntry k hD hD' (insert x S)
        ((insert x S).image M.samePlace)
        (M.rightLink (insert x S) ((insert x S).image M.samePlace)) := by
  have hC : M.crossingC ∈ insert x S := Finset.mem_insert_of_mem hS
  have hsum := (M.sum_linkEntry_comp_edgeMatrix k hD hD' (.inl hS)).2
    ((insert x S).image M.samePlace)
  refine Eq.trans ?_ (hsum.trans ?_)
  · refine (Finset.sum_eq_single (f := fun A => linkEntry k hD hD' S A (M.rightLink S A) ≫
      edgeMatrix k hD' A ((insert x S).image M.samePlace)) (S.image M.samePlace)
      (fun A _ hA => ?_) fun h => absurd (Finset.mem_univ _) h).symm
    have : M.rightLink S A = none := by simp [rightLink, hS, hA]
    exact (congrArg (· ≫ _) (congrArg (linkEntry k hD hD' S A) this)).trans Limits.zero_comp
  · refine (Finset.sum_eq_single (insert x S) (fun S₁ _ hne => ?_) fun h => ?_).trans ?_
    · suffices M.rightLink S₁ ((insert x S).image M.samePlace) = none by
        exact (congrArg (_ ≫ ·) (congrArg (linkEntry k hD hD' S₁ _) this)).trans Limits.comp_zero
      simp only [rightLink]
      split_ifs with hc h₁ h₂ h₃
      · exact absurd (Finset.image_injective M.samePlace_injective h₁).symm hne
      · rfl
      · have hm := Finset.mem_image_of_mem M.samePlace hC
        rw [h₂] at hm
        rcases Finset.mem_insert.1 hm with e | e
        · exact absurd (M.samePlace_injective e) M.crossing_ne.2.2.symm
        · exact absurd (M.samePlace_injective.mem_finset_image.1 (Finset.mem_of_mem_erase e)) hc
      · exact absurd (M.samePlace_injective.mem_finset_image.1
          (h₃ ▸ Finset.mem_image_of_mem M.samePlace hC)) hc
      · rfl
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl hC⟩) h
    · refine congrArg (· ≫ _) ((Finset.sum_eq_single S (fun A _ hA => ?_)
        fun h => absurd (Finset.mem_univ _) h).trans ?_)
      · rw [leftLink, if_neg hA, if_neg fun e => e.1 hS]
        exact Limits.zero_comp
      · simp only [leftLink, if_pos, linkEntry, Option.elim_some, pointSurface_eq_id,
          Category.id_comp]
        rfl

/-- The formal map of a third move that is given by a matrix and carries the inclusion of the
common retract to the other one is a homotopy equivalence of degree zero. -/
theorem exists_homotopyEquiv_carrying_inclusions :
    ∃ (e : HomotopyEquiv ((ofLinkDiagram D).bracket k hD) ((ofLinkDiagram D').bracket k hD'))
      (F : allStates k hD ⟶ allStates k hD'),
      IsDegreeZero k hD hD' F ∧
      (∀ r, e.hom.f r =
        Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D').stateDegree F r r) ∧
      IsHomogeneousMap 0 e.hom ∧ IsHomogeneousMap 0 e.inv ∧
      (ReidemeisterMove.three M).IsFormalMoveMap k hD hD' e.hom ∧
      ∀ S, M.InSummand S → ∀ B',
        ∑ A, linkEntry k hD hD S A (M.leftLink S A) ≫ F A B' =
          linkEntry k hD hD' S B' (M.rightLink S B') := by
  classical
  obtain ⟨Z, dZ, R, R', ⟨hF, hFh⟩, ⟨hG, hGh⟩, row, -⟩ := M.exists_retraction_pair k hD hD'
  obtain ⟨e, he, hh, hh'⟩ := exists_homotopyEquiv_of_retraction_pair R R' hF hFh hG hGh
  refine ⟨e, R.f ≫ R'.g, hF, he, hh, hh', fun r S S' hS => ?_, fun S hS B' => ?_⟩
  · simp only [chainEntry, he, Mat_.block]
    obtain ⟨u, hl, hr⟩ := row _ hS
    exact sum_layer_comp_of_rows u hl hr
      (by rw [← Category.assoc, R.g_f, Category.id_comp])
      (fun A hA => (M.stateDegree_eq_of_leftLink k hD hS hA).trans S.2) (layerState S')
  · obtain ⟨u, hl, hr⟩ := row S hS
    calc ∑ A, linkEntry k hD hD S A (M.leftLink S A) ≫ (R.f ≫ R'.g) A B'
        = ∑ z, u z ≫ (R.g ≫ R.f ≫ R'.g) z B' := by
          simp only [hl, Preadditive.sum_comp, Category.assoc]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => (Preadditive.comp_sum _ _ _).symm.trans
            (congrArg (u z ≫ ·) (Mat_.comp_apply R.g (R.f ≫ R'.g) z B').symm)
      _ = linkEntry k hD hD' S B' (M.rightLink S B') := by
          refine Eq.trans ?_ (hr B').symm
          rw [← Category.assoc R.g, R.g_f, Category.id_comp]

end Canon.LinkHomology.ReidemeisterThreeData
