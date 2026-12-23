import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalFamily
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.FunctorMultiples
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.PointMultiples
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.RestrictedScalars

/-!
# Crystals of multiples of complexes of D-modules

In a family that compares complexes of D-modules with crystals the multiple of a complex by a scalar
goes to multiplication of its crystal by this scalar.

## Main results

* `SatakeTheory.map_smul_of_reductionPoints`: the crystals of multiples.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex InfinityCat.MarkedPair InfinityCat.RelativeLocalization
  CobordismGeneral.Localisation AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.SmoothCrystals
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

open SmoothCrystalsLight

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] smooth_hom isSeparated_hom

variable {G : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}
  {j : ReductionPoint.diagram (smoothSeparatedFiniteType k).ι ⟶ G ⋙ Prestack.dgPointsFunctor k}

/-- **Multiples of complexes give multiples of their crystals.** -/
theorem map_smul_of_reductionPoints
    (hj : j ≫ dgPointsAlgebras G = reductionPairs.resolvedAlgebras k _)
    (hres : ∀ X, InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (G.obj X) ▷ NFin.{u + 1}) (j.app X)))
    {Φ : (familyPairs DModuleTuple.proj G : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ X, (dModuleOver X).toSSet ⟶ Prestack.QCohTensor (G.obj X)}
    (hΦ : IsFamilyOver DModuleTuple.proj G Φ Λ)
    (he : AreNaturallyEquivalentOver (moduleFamilyProj k) (pairsMap j ≫ Φ)
      (reductionPairs.family (smoothSeparatedFiniteType k)))
    {X : (smoothSeparatedFiniteType k).FullSubcategory}
    {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    {l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ QCoh (G.obj X)}
    (hs : s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X))
    (hl : l ≫ (QCoh (G.obj X)).ι = s ≫ Λ X)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (c : k) :
    (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map l)).map
      (ObjectProperty.homMk (c • 𝟙 K.obj) : K ⟶ K) = sectionScalar _ c := by
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have := hM.1
  let v : nerve (ReductionPoint X.obj) ⟶ DGAlgebra k :=
    nerveMap (ReductionPoint.forget X.obj) ≫ resolvedPoints k
  let t : nerve (ReductionPoint X.obj) ⟶ (dgPoints (G.obj X) : SSet.{u + 1}) := j.app X
  have ht : t ≫ dgPoints.algebra (G.obj X) = v := NatTrans.congr_app hj X
  have ha : t ▷ NFin.{u + 1} ≫ dgPoints.algebra (G.obj X) ▷ NFin.{u + 1} = v ▷ NFin.{u + 1} :=
    (comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) ht)
  let Γ := coCartesianSectionsProj (moduleFamilyProj k) (v ▷ NFin.{u + 1})
  have hΓ : IsCoCartesianFibration Γ := hM.isCoCartesianFibration_familiesProj
  have hΓQ : IsCoCartesianFibration (qcohProj (G.obj X)) := hM.isCoCartesianFibration_familiesProj
  have : InnerFibration Γ := hΓ.1
  have : InnerFibration (qcohProj (G.obj X)) := hΓQ.1
  let R := coCartesianSectionsRestrictTo (moduleFamilyProj k) t ha
  have hR : InfinityCat.IsEquivalence R := (hres X).comp (isEquivalence_homOfLE_of_eq ha _)
  have hRo : IsEquivalenceOver (qcohProj (G.obj X)) Γ R :=
    hR.isEquivalenceOver hΓQ hΓ (coCartesianSectionsRestrictTo_proj t ha)
  obtain ⟨φ, hφ, hφf⟩ := exists_isIso_sectionsAt_of_isPullback
    (isPullback_moduleOneProj (k := k)) hM (fst (nerve (ReductionPoint X.obj)) Δ[0] ≫ v)
    (stdSimplex.obj₀Equiv.symm 0) (v ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) (by
      rw [baseAt_fst, baseAt, lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id,
        SSet.comp_const])
  let n := SmoothCrystalsLight.crystalPointSections X ≫ φ
  have hnf : familyOf (n ≫ (MarkedPair.sectionsAt (moduleFamilyProj k) (v ▷ NFin.{u + 1})
      (NFin.pt.{u + 1} 1)).ι) = nerveProdMap _ _ ≫ ReductionPoint.crystalFamily X := by
    refine Eq.trans ?_ (SmoothCrystalsLight.crystalPointSections_sectionFamily X)
    refine Eq.trans ?_ (congrArg (nerve (ReductionPoint X.obj) ◁
      SmoothCrystalsLight.crystalPointSections X ≫ ·) hφf)
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_natural_left]
    rfl
  have hsp : (s ≫ Λ X) ≫ qcohProj (G.obj X) = SSet.const (NFin.pt 1) := by
    rw [← hl, Category.assoc, fibre_ι_comp, comp_const]
  have hfm : AreNaturallyEquivalentOver Γ
      ((s ≫ Λ X) ≫ R)
      (n ≫ (MarkedPair.sectionsAt (moduleFamilyProj k) (v ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1)).ι) := by
    refine areNaturallyEquivalentOver_of_familyOf ?_ ?_
    · exact ((Category.assoc _ _ _).trans ((congrArg ((s ≫ Λ X) ≫ ·) hRo.1).trans hsp)).trans
        ((Category.assoc _ _ _).trans ((congrArg (n ≫ ·) (fibre_ι_comp _ _)).trans
          (SSet.comp_const _ _))).symm
    have e : familyOf ((s ≫ Λ X) ≫ R) = nerve (ReductionPoint X.obj) ◁ s ≫
        pairsAt DModuleTuple.proj (ReductionPoint.diagram (smoothSeparatedFiniteType k).ι) X ≫
          pairsMap j ≫ Φ := by
      refine (familyOf_restrictTo t ha (s ≫ Λ X)).trans ?_
      have e₁ : familyOf (q := moduleFamilyProj k)
          (g := dgPoints.algebra (G.obj X) ▷ NFin.{u + 1}) (s ≫ Λ X) =
          (dgPoints (G.obj X) : SSet.{u + 1}) ◁ s ≫ pairsOver DModuleTuple.proj G X ≫ Φ := by
        rw [← hΦ.restrict X, ← MonoidalClosed.uncurry_natural_left]
        exact congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)
      rw [e₁, ← whisker_exchange_assoc]
      exact congrArg (nerve (ReductionPoint X.obj) ◁ s ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ)
          (pairsAt_pairsMap DModuleTuple.proj j X).symm).trans (Category.assoc _ _ _)))
    refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) e hnf).mpr ?_
    rw [← crystalPairs_single X s hs]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left _
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ he)
  let e := InfinityCat.fibreMap R hRo.1 (NFin.pt.{u + 1} 1)
  have hι : e ≫ (fibre Γ (NFin.pt.{u + 1} 1)).ι = (QCoh (G.obj X)).ι ≫ R :=
    Straightening.fibreMap_ι _ _ _
  have hab : AreNaturallyEquivalent (l ≫ e) n := by
    obtain ⟨H, h₀, h₁, hHp, hH⟩ := hfm.exists_invertibleTransformation
    refine areNaturallyEquivalent_fibre (q := Γ) H (h₀.trans ?_) h₁ (hHp.trans ?_) hH
    · exact (congrArg (· ≫ R) hl).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (l ≫ ·) hι).symm.trans (Category.assoc _ _ _).symm))
    · exact congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg ((s ≫ Λ X) ≫ ·) hRo.1).trans hsp))
  have : (mapHomotopyCategory ((truncation 2).map e)).IsEquivalence :=
    isEquivalence_hoFunctor_map (hRo.isEquivalence_fibreMap _)
  obtain ⟨θ⟩ := hab.nonempty_iso_hoFunctor
  rw [SSet.hoFunctor.map_comp] at θ
  refine map_eq_sectionScalar_of_restriction (f := t) (hf := ht) (φ := e) hι
    (map_eq_sectionScalar_of_iso (Functor.isoWhiskerLeft nerveToHo θ.symm) ?_)
  exact map_eq_sectionScalar_of_functor (fun z => crystalModel_map_smul X z K c)
    (hnf.trans (crystalFamily_eq X))

end SatakeTheory
