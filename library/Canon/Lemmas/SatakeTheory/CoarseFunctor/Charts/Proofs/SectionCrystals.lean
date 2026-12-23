import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ReductionPoints
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.FamilyPullback
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalPullback
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekCrystalsEquivalence
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Descent.Proofs.AffineCrystalFamilies

/-!
# Crystals of complexes of D-modules on an affine open

There are two functors from complexes of D-modules to crystals on smooth schemes: one comes from a
family over all schemes and keeps tensor products, the other is made of modules over the operators
on an affine scheme.  On K-flat complexes and their sections over an affine open they agree.

## Main results

* `SatakeTheory.areNaturallyEquivalent_openSections`: maps to crystals.
* `SatakeTheory.nonempty_openSections_iso`: functors to homotopy categories.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SmoothCrystals

noncomputable section

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {Q : PointModels k R}
  [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  [Algebra ℚ k]

/-- The family of the crystals of complexes. -/
theorem familyOf_crystalSections (hQ : Q.IsResolved) {Y : SSet.{u + 1}}
    (T : Y ⟶ nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)) :
    familyOf (q := moduleFamilyProj k) (g := Q.pointAlgebras ▷ NFin.{u + 1})
      ((T ≫ crystalSections hQ) ≫ (InfinityCat.fibre _ _).ι) =
        _ ◁ T ≫ pointPairs ≫ Q.resolvedComparison := by
  rw [← (exists_crystalTuples hQ).choose_spec.1, ← MonoidalClosed.uncurry_natural_left,
    Category.assoc, crystalSections, Subcomplex.lift_ι, familyOf, Category.assoc]

end DerivedGeometry.SmoothCrystals.PointModels

namespace SatakeTheory

section Sections

variable {P Q S X Y Z : SSet.{u}} {q : X ⟶ S} {g : Q ⊗ Z ⟶ S} {z : Z _⦋0⦌}

/-- Maps to the sections over a point with naturally equivalent families are naturally
equivalent. -/
theorem areNaturallyEquivalent_of_familyOf [Quasicategory S] [Quasicategory Z] [InnerFibration q]
    {f f' : Y ⟶ InfinityCat.fibre (coCartesianSectionsProj q g) z}
    (h : AreNaturallyEquivalentOver q (familyOf (f ≫ (InfinityCat.fibre _ z).ι))
      (familyOf (f' ≫ (InfinityCat.fibre _ z).ι))) : AreNaturallyEquivalent f f' :=
  areNaturallyEquivalent_of_ι (areNaturallyEquivalentOver_of_familyOf (by
    simp only [Category.assoc, fibre_ι_comp, SSet.comp_const]) h)

end Sections

section Underlying

variable {P Q S X Y : SSet.{u + 1}} {q : X ⟶ S} {g : Q ⊗ NFin.{u + 1} ⟶ S}
  {g₁ : P ⊗ NFin.{u + 1} ⟶ S}

/-- The family of the restriction of a map to sections. -/
theorem familyOf_underlyingMap_restrictTo (a : P ⟶ Q) (h : a ▷ NFin.{u + 1} ≫ g = g₁)
    (f : Y ⟶ (underlying (coCartesianSectionsProj q g) : SSet.{u + 1})) :
    familyOf ((f ≫ InfinityCat.underlyingMap (coCartesianSectionsRestrictTo q a h)
      (coCartesianSectionsRestrictTo_proj a h)) ≫ (underlying (coCartesianSectionsProj q g₁)).ι) =
        a ▷ Y ≫ familyOf (f ≫ (underlying (coCartesianSectionsProj q g)).ι) := by
  rw [Category.assoc, InfinityCat.underlyingMap_ι, ← Category.assoc]
  exact familyOf_restrictTo a h _

end Underlying

open SmoothCrystalsLight
open InfinityCat.diagramMappingSimplex (pairsMap)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] smooth_hom isSeparated_hom functionsModule sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- The two descriptions of the points in reductions as dg points agree. -/
theorem toSchemeDeRhamPoints_eq (X : Over (Spec (CommRingCat.of k))) :
    ReductionPoint.toSchemeDeRhamPoints X = LanglandsTheory.CrystalPoint.finiteTypePoints X := by
  refine (ReductionPoint.isPullback_schemePointOfDgPoint X).hom_ext ?_ ?_
  · rw [ReductionPoint.toSchemeDeRhamPoints_point]
    have h₁ := (Prestack.isPullback_dgPoints
      (LanglandsTheory.CrystalPoint.schemePrestack X).deRham).lift_fst _ _
        (LanglandsTheory.CrystalPoint.toDeRham_proj (LanglandsTheory.CrystalPoint.schemePrestack X))
    have h₂ := (isPullback_fibreProduct
      (LanglandsTheory.CrystalPoint.schemePrestack X).pointsProjection
        (animatedAlgebras.reducedPiZero k)).lift_fst _ _
          (LanglandsTheory.CrystalPoint.nerveMap_toPoint_proj
            (LanglandsTheory.CrystalPoint.schemePrestack X))
    refine (congrArg (nerveMap (LanglandsTheory.CrystalPoint.ofReductionPoint X) ≫ ·)
      ((congrArg (· ≫ _) h₁).trans h₂)).symm.trans ?_
    rfl
  · rw [ReductionPoint.toSchemeDeRhamPoints_algebra]
    exact (LanglandsTheory.CrystalPoint.finiteTypePoints_algebra X).symm

variable {Φ : (familyPairs DModuleTuple.proj ((smoothSeparatedFiniteType k).ι ⋙ schemeDeRham k) :
      SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      (dModuleOver X).toSSet ⟶ QCohTensor ((schemeDeRham k).obj X.obj)}
    (hΦ : IsFamilyOver DModuleTuple.proj _ Φ Λ)
    (he : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (pairsMap (LanglandsTheory.CrystalPoint.finiteTypePointsFamily
        (smoothSeparatedFiniteType k).ι) ≫ Φ)
      (reductionPairs.family (smoothSeparatedFiniteType k)))
    {X : (smoothSeparatedFiniteType k).FullSubcategory}
    {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    (hs : s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X))
    {l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
      QCoh ((schemeDeRham k).obj X.obj)}
    (hl : l ≫ (QCoh ((schemeDeRham k).obj X.obj)).ι = s ≫ Λ X)
    {W : X.obj.left.Opens} (hW : IsAffineOpen W)

include hΦ hl in
/-- The family of the crystals of K-flat complexes on one scheme. -/
theorem familyOf_crystals :
    familyOf (q := moduleFamilyProj k) (g := dgPoints.algebra _ ▷ NFin.{u + 1})
        (l ≫ (QCoh ((schemeDeRham k).obj X.obj)).ι) =
      (dgPoints ((schemeDeRham k).obj X.obj) : SSet.{u + 1}) ◁ s ≫
        pairsOver DModuleTuple.proj ((smoothSeparatedFiniteType k).ι ⋙ schemeDeRham k) X ≫ Φ := by
  rw [← hΦ.restrict X, ← MonoidalClosed.uncurry_natural_left]
  exact congrArg MonoidalClosed.uncurry ((congrArg (· ≫ _) hl).trans (Category.assoc _ _ _))

include hΦ he hs hl in
/-- **The crystals of complexes of D-modules on an affine open** are those of their sections. -/
theorem areNaturallyEquivalent_openSections :
    haveI := smooth_functions (k := k) hW
    AreNaturallyEquivalent (l ≫ restrictSchemeDeRham (openPoint hW))
      (nerveMap (openSectionsComplex hW) ≫
        PointModels.crystalSections (PointModels.isResolved_standard k Γ(X.obj.left, W)) ≫
          restrictFiniteType k Γ(X.obj.left, W)) := by
  have := smooth_functions (k := k) hW
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have := hM.1
  have f₁ := (familyOf_underlyingMap_restrictTo (q := moduleFamilyProj k) _
    (whiskerRight_schemeDeRhamPoints_algebra (openPoint hW)) l).trans
      (congrArg (_ ▷ _ ≫ ·) (familyOf_crystals hΦ hl))
  have f₂ := (familyOf_underlyingMap_restrictTo (q := moduleFamilyProj k) _
    (comp_whiskerRight (nerveMap (finiteTypePoints k Γ(X.obj.left, W)).ι)
      (PointModels.standard k Γ(X.obj.left, W)).pointAlgebras NFin.{u + 1}).symm
      (nerveMap (openSectionsComplex hW) ≫
        PointModels.crystalSections (PointModels.isResolved_standard k _))).trans
      (congrArg (_ ▷ _ ≫ ·) (PointModels.familyOf_crystalSections _ _))
  refine areNaturallyEquivalent_of_familyOf ((congrArg₂ (AreNaturallyEquivalentOver _) f₁
    f₂).mpr ?_)
  let r : nerve (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ⟶
      nerve (ReductionPoint X.obj) := nerveMap (ClassicalPoint.toReductionPoint (openPoint hW))
  let j := LanglandsTheory.CrystalPoint.finiteTypePointsFamily (smoothSeparatedFiniteType k).ι
  have e₁ : (r ≫ ReductionPoint.toSchemeDeRhamPoints X.obj) ▷
        nerve (isKFlatDModuleComplex X.obj).FullSubcategory ≫
      (dgPoints ((schemeDeRham k).obj X.obj) : SSet.{u + 1}) ◁ s ≫
        pairsOver DModuleTuple.proj ((smoothSeparatedFiniteType k).ι ⋙ schemeDeRham k) X ≫ Φ =
      r ▷ _ ≫ nerve (ReductionPoint X.obj) ◁ s ≫ pairsAt DModuleTuple.proj
        (ReductionPoint.diagram (smoothSeparatedFiniteType k).ι) X ≫ pairsMap j ≫ Φ := by
    rw [toSchemeDeRhamPoints_eq, comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc]
    exact congrArg (r ▷ _ ≫ nerve (ReductionPoint X.obj) ◁ s ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ)
        (pairsAt_pairsMap DModuleTuple.proj j X).symm).trans (Category.assoc _ _ _)))
  have e₂ : nerveMap (finiteTypePoints k Γ(X.obj.left, W)).ι ▷ _ ≫
      _ ◁ nerveMap (openSectionsComplex hW) ≫ PointModels.pointPairs ≫
        (PointModels.standard k Γ(X.obj.left, W)).resolvedComparison =
      nerveProdMap _ _ ≫ nerveMap ((finiteTypePoints k Γ(X.obj.left, W)).ι.prod
        (openSectionsComplex hW)) ≫
          (PointModels.standard k Γ(X.obj.left, W)).resolvedComparison :=
    rfl
  have e₃ : r ▷ _ ≫ nerveProdMap _ _ ≫ ReductionPoint.crystalFamily X =
      nerveProdMap _ _ ≫ nerveMap (landsInPairs hW) ≫ ReductionPoint.crystalFamily X :=
    rfl
  refine (congrArg₂ (AreNaturallyEquivalentOver _) e₁ e₂).mpr
    (CatTransfer.areNaturallyEquivalentOver_trans hM
      (CatTransfer.areNaturallyEquivalentOver_comp_left _
        (CatTransfer.areNaturallyEquivalentOver_comp_left _
          (CatTransfer.areNaturallyEquivalentOver_comp_left _ he)))
      ((congrArg (AreNaturallyEquivalentOver _ · _) ((congrArg (r ▷ _ ≫ ·)
        (crystalPairs_single X s hs)).trans e₃)).mpr
        (CatTransfer.areNaturallyEquivalentOver_comp_left _
          (areNaturallyEquivalentOver_crystalFamily_openSections hW))))

include hΦ he hs hl in
/-- **The crystals of complexes of D-modules on an affine scheme** are those of their sections, on
homotopy categories. -/
theorem nonempty_openSections_iso [IsIso (openPoint hW)]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {LX : (isKFlatDModuleComplex X.obj).FullSubcategory ⥤
      hoFunctor.obj (QCoh ((schemeDeRham k).obj X.obj) : SSet.{u + 1})}
    (eX : LX ≅ nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map l))
    {cA : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.obj.left, W))) ℤ) ⟶
      QCoh ((schemeDeRham k).obj X.obj)}
    (hA : haveI := smooth_functions (k := k) hW
      AreNaturallyEquivalent (cA ≫ restrictSchemeDeRham (openPoint hW))
        (PointModels.crystalSections (PointModels.isResolved_standard k Γ(X.obj.left, W)) ≫
          restrictFiniteType k Γ(X.obj.left, W)))
    {LA : CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.obj.left, W))) ℤ ⥤
      hoFunctor.obj (QCoh ((schemeDeRham k).obj X.obj) : SSet.{u + 1})}
    (eA : LA ≅ nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cA)) :
    Nonempty (openSectionsComplex hW ⋙ LA ≅ LX) := by
  have := smooth_functions (k := k) hW
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have Ej : InfinityCat.IsEquivalence (restrictSchemeDeRham (openPoint hW)) :=
    isEquivalence_underlyingMap_restrictTo hq _
      (whiskerRight_schemeDeRhamPoints_algebra (openPoint hW))
      (ClassicalPoint.isEquivalence_restrict_schemeDeRham (openPoint hW) hT)
  have := Ej.1
  have := Ej.2.1
  let H := (hoFunctor.map (restrictSchemeDeRham (openPoint hW))).toFunctor
  have : H.IsEquivalence := isEquivalence_hoFunctor_map Ej
  obtain ⟨i⟩ := nonempty_comp_iso_of_areNaturallyEquivalent (openSectionsComplex hW)
    (areNaturallyEquivalent_openSections hΦ he hs hl hW) eX (Iso.refl _)
  obtain ⟨j⟩ := nonempty_comp_iso_of_areNaturallyEquivalent (𝟭 _)
    ((congrArg (AreNaturallyEquivalent _) (Category.id_comp _)).mpr hA) eA (Iso.refl _)
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful H).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (openSectionsComplex hW) j.symm ≪≫ i)⟩

end SatakeTheory

end
