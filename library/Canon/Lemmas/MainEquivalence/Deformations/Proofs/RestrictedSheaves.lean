import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.RestrictedSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.UnderlyingComplexes
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationSheaf

/-!
# Pullbacks of sheaves of representations

Sections over the trivial torsors of an affine group scheme are realised by sheaves on its
classifying stack.  So complexes of representations give sheaves, as a monoidal functor.  Along a
homomorphism of groups pullback of these sheaves is restriction of the complexes, as a monoidal
functor.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsRealisation η G`: the symmetric monoidal functor `G` realises
  sections by sheaves; `exists_isRealisation`.
* `SatakeTheory.MainEquivalence.IsRealisation.exists_iso`: pullback is restriction.
-/

noncomputable section

universe u

open CategoryTheory SSet InfinityCat InfinityCat.Operators InfinityCat.HomotopyAction
  MonoidalCategory DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ComoduleTuple
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors LanglandsSpectral
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H']
  {Z Z' : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {η' : classifyingPoints k H' ⟶ Z'.obj}

/-- A symmetric monoidal equivalence from sections over the trivial torsors to sheaves *realises*
the sections if restriction along some lift of the trivial torsors inverts it. -/
structure IsRealisation (η : classifyingPoints k H ⟶ Z.obj)
    (G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1})) : Prop where
  /-- The functor is symmetric monoidal. -/
  isSymMon : IsSymMonFunctor (sectionsProj k H) (qcohProj Z) G
  /-- It is an equivalence. -/
  isEquivalence : InfinityCat.IsEquivalence G
  /-- Restriction along a lift of the trivial torsors inverts it. -/
  exists_lift : ∃ (s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}))
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s),
      AreNaturallyEquivalentOver (sectionsProj k H)
        (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq) (𝟙 _)

/-- Realisations exist. -/
theorem exists_isRealisation (hη : IsClassifyingStack k H η) : ∃ G, IsRealisation η G := by
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, he, h⟩ := exists_sectionsInverse hη hs
  exact ⟨G, hG, he, s, hs, h⟩

variable {G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1})}
  {G' : (sections k H' : SSet.{u + 1}) ⟶ (QCohTensor Z' : SSet.{u + 1})} {f : Z' ⟶ Z} {π}

/-- **The sheaves of restricted complexes** are the pullbacks of the sheaves of the complexes. -/
theorem IsRealisation.areNaturallyEquivalentOver (hf : IsInducedClassifyingMap π η' η f)
    (hG : IsRealisation η G) (hG' : IsRealisation η' G') :
    AreNaturallyEquivalentOver (qcohProj Z') ((toSections k H ≫ G) ≫ Prestack.pullback f)
      (nerveMap (ComoduleTuple.restrict π) ≫ toSections k H' ≫ G') := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hS : IsCoCartesianFibration (sectionsProj k H') := hM.isCoCartesianFibration_familiesProj
  have hQ : IsCoCartesianFibration (qcohProj Z') := hM.isCoCartesianFibration_familiesProj
  have := hS.1
  have := quasicategory_of_innerFibration (sectionsProj k H')
  obtain ⟨s, hs, h⟩ := hG.exists_lift
  obtain ⟨s', hs', h'⟩ := hG'.exists_lift
  have hR : IsEquivalenceOver (qcohProj Z') (sectionsProj k H')
      (coCartesianSectionsRestrictTo (moduleFamilyProj k) s' hs'.restrict_eq) :=
    (hG'.isEquivalence.of_comp_left (IsEquivalence.of_areNaturallyEquivalent
      (isEquivalence_identity _) h'.areNaturallyEquivalent.symm)).isEquivalenceOver hQ hS
        (coCartesianSectionsRestrictTo_proj _ _)
  have e : AreNaturallyEquivalentOver (dgPoints.algebra Z) (s' ≫ dgPointsMap f)
      (nerveMap (torsorsAlong π) ≫ s) :=
    ((hs'.comp_right f).areNaturallyEquivalentOver_iff
      (hs.comp_left (nerveMap (torsorsAlong π)))).1 hf
  have hf' : (s' ≫ dgPointsMap f) ▷ NFin.{u + 1} ≫ dgPoints.algebra Z ▷ NFin.{u + 1} =
      resolutionsMap k H' ▷ NFin.{u + 1} := by
    rw [← comp_whiskerRight, Category.assoc, dgPointsMap_algebra, comp_whiskerRight,
      hs'.restrict_eq]
  have hs₀ : (nerveMap (torsorsAlong π) ≫ s) ▷ NFin.{u + 1} ≫ dgPoints.algebra Z ▷ NFin.{u + 1} =
      resolutionsMap k H' ▷ NFin.{u + 1} := by
    rw [comp_whiskerRight, Category.assoc, hs.restrict_eq]
    rfl
  refine CatTransfer.areNaturallyEquivalentOver_of_comp hQ hS hR
    (CatTransfer.areNaturallyEquivalentOver_trans hS
      (G := (toSections k H ≫ G) ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) _ hs₀) ?_
    (CatTransfer.areNaturallyEquivalentOver_trans hS
      (G := toSections k H ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k)
        (nerveMap (torsorsAlong π)) (torsorsAlong_resolutionsMap π)) ?_
    (CatTransfer.areNaturallyEquivalentOver_trans hS (areNaturallyEquivalentOver_toSections π) ?_)))
  · have h₁ : ((toSections k H ≫ G) ≫ Prestack.pullback f) ≫
        coCartesianSectionsRestrictTo (moduleFamilyProj k) s' hs'.restrict_eq =
          (toSections k H ≫ G) ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) _ hf' :=
      (Category.assoc _ _ _).trans (congrArg ((toSections k H ≫ G) ≫ ·)
        (coCartesianSectionsRestrictTo_comp (dgPointsMap f)
          (by rw [← comp_whiskerRight, dgPointsMap_algebra]) s' hs'.restrict_eq))
    rw [h₁]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left (toSections k H ≫ G)
      (areNaturallyEquivalentOver_restrictTo hM e hf' hs₀)
  · have h₂ : (toSections k H ≫ G) ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) _ hs₀ =
        toSections k H ≫ (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq) ≫
          coCartesianSectionsRestrictTo (moduleFamilyProj k) (nerveMap (torsorsAlong π))
            (torsorsAlong_resolutionsMap π) :=
      (Category.assoc _ _ _).trans (congrArg (toSections k H ≫ ·)
        ((congrArg (G ≫ ·) (coCartesianSectionsRestrictTo_comp _ _ _ _).symm).trans
          (Category.assoc _ _ _).symm))
    rw [h₂]
    have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left (toSections k H)
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := sectionsProj k H')
        (coCartesianSectionsRestrictTo (moduleFamilyProj k) (nerveMap (torsorsAlong π))
          (torsorsAlong_resolutionsMap π)) (coCartesianSectionsRestrictTo_proj _ _) h)
    rwa [Category.id_comp] at h₃
  · have h₄ := CatTransfer.areNaturallyEquivalentOver_symm hS
      (CatTransfer.areNaturallyEquivalentOver_comp_left
        (nerveMap (ComoduleTuple.restrict π) ≫ toSections k H') h')
    rw [Category.comp_id] at h₄
    exact h₄

/-- **Pullback of sheaves of complexes of representations** is restriction of the complexes, as a
monoidal functor. -/
theorem IsRealisation.exists_iso (hf : IsInducedClassifyingMap π η' η f)
    (hG : IsRealisation η G) (hG' : IsRealisation η' G') :
    ∃ e : complexColours (D := sheafTensor Z) (isSymMonFunctor_toSections_comp hG.isSymMon) ⋙
        colourPullback f ≅ restrictColours π ⋙ complexColours (D := sheafTensor Z')
          (isSymMonFunctor_toSections_comp hG'.isSymMon), NatTrans.IsMonoidal e.hom := by
  have hl : IsSymMonFunctor (ComoduleTuple.proj k H) (sheafTensor Z).proj (toSections k H ≫ G) :=
    isSymMonFunctor_toSections_comp hG.isSymMon
  have hl' : IsSymMonFunctor (ComoduleTuple.proj k H') (sheafTensor Z').proj
      (toSections k H' ≫ G') := isSymMonFunctor_toSections_comp hG'.isSymMon
  obtain ⟨Φ, h₀, h₁, hΦ, hi⟩ :=
    (IsRealisation.areNaturallyEquivalentOver hf hG hG').exists_invertibleTransformation
  let R := (representationOperatorMap hl).comp (ofSymMon (isSymmetricMonoidalFunctor_pullback f))
  let R' := (restrictOperators π).comp (representationOperatorMap hl')
  have hR : R.functor = nerveToHo ⋙ toBaseHo ((toSections k H ≫ G) ≫ Prestack.pullback f) := by
    rw [toBaseHo_comp]
    rfl
  have hR' : R'.functor = nerveToHo ⋙ toBaseHo (nerveMap (ComoduleTuple.restrict π) ≫
      toSections k H' ≫ G') := by
    rw [toBaseHo_comp, ← Functor.assoc]
    exact congrArg (· ⋙ toBaseHo (toSections k H' ≫ G'))
      (nerveToHo_comp_nerveMap (ComoduleTuple.restrict π)).symm
  obtain ⟨ν, hν, -⟩ := exists_nerveIso (D := sheafTensor Z') h₀ h₁ hΦ
    (fun v => isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hi v)) hR hR'
  let hP := isOperatorCategory_toFinPtd k H
  let hP' := isOperatorCategory_toFinPtd k H'
  let hZ := isOperatorCategory_homotopyIndex (sheafTensor Z)
  let hZ' := isOperatorCategory_homotopyIndex (sheafTensor Z')
  let t : colourFunctor hP hZ' R ⟶ colourFunctor hP hZ' R' :=
    colourTrans hP hZ' ν.hom fun a => (hν a).choose_spec
  have : ∀ x, IsIso (t.app x) := fun x =>
    @isIso_colourHom _ _ _ _ _ _ (inferInstanceAs (IsIso (ν.hom.app x.1)))
  have := NatIso.isIso_of_isIso_app t
  have : NatTrans.IsMonoidal t := inferInstanceAs (NatTrans.IsMonoidal (colourTrans _ _ _ _))
  let c := colourFunctorComp hP hZ hZ' (representationOperatorMap hl)
    (ofSymMon (isSymmetricMonoidalFunctor_pullback f))
  let c' := colourFunctorComp hP hP' hZ' (restrictOperators π) (representationOperatorMap hl')
  have : NatTrans.IsMonoidal c.hom := inferInstance
  have : NatTrans.IsMonoidal c'.hom := inferInstance
  exact ⟨c.symm ≪≫ asIso t ≪≫ c', inferInstanceAs (NatTrans.IsMonoidal (c.inv ≫ t ≫ c'.hom))⟩

end SatakeTheory.MainEquivalence

end
