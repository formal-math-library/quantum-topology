import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.InverseImageTransfer
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsInvariance
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Proofs.ShriekCrystalsEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Shriek

/-!
# Pullback of crystals along a map of smooth affine schemes

Under the equivalences of crystals with modules over the operators, pullback of crystals along a
map of smooth affine schemes with coordinates is the derived tensor product with the transfer
module, that is, derived inverse image.

## Main results

* `DerivedGeometry.exists_inverseImage_crystals`: pullback is derived inverse image.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat SatakeTheory.RankOne.InfinityCat InfinityFoundations AlgebraicGeometry
open LanglandsStatement (schemeDeRham)
open CochainComplex (SemifreeResolution.functor SemifreeResolution.augmentation)

namespace SatakeTheory.RankOne

/-- Two functors from a localization to the homotopy category of a simplicial set agree if they do
on the objects before localization and after an equivalence. -/
theorem InfinityCat.nonempty_iso_of_localization {C C' : Type (u + 1)} [Category.{u} C]
    [Category.{u} C'] {D D' : Type*} [Category* D] [Category* D'] (L : C ⥤ D) {L' : C' ⥤ D'}
    (W : MorphismProperty C) [L.IsLocalization W] {G : D ⥤ D'} {K : C ⥤ C'}
    (eG : L ⋙ G ≅ K ⋙ L') {U V U' V' T : SSet.{u + 1}} {EA : D ⥤ hoFunctor.obj U}
    {EB : D' ⥤ hoFunctor.obj V} {a : nerve C ⟶ U} {b : nerve C' ⟶ V}
    (eA : L ⋙ EA ≅ nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map a))
    (eB : L' ⋙ EB ≅ nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map b))
    (P : U ⟶ V) (R : V ⟶ T) [(hoFunctor.map R).toFunctor.IsEquivalence] {a' : nerve C ⟶ U'}
    {b' : nerve C' ⟶ V'} (m : U' ⟶ V') (r : V' ⟶ T)
    (i₀ : nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map (a' ≫ m)) ≅
      K ⋙ nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map b'))
    (i₁ : (hoFunctor.map (a ≫ P ≫ R)).toFunctor ≅ (hoFunctor.map ((a' ≫ m) ≫ r)).toFunctor)
    (i₂ : (hoFunctor.map (b ≫ R)).toFunctor ≅ (hoFunctor.map (b' ≫ r)).toFunctor) :
    Nonempty (G ⋙ EB ≅ EA ⋙ (hoFunctor.map P).toFunctor) := by
  let H := (hoFunctor.map R).toFunctor
  let S := (hoFunctor.map r).toFunctor
  let hoIso {X Y Z : SSet.{u + 1}} (x : X ⟶ Y) (y : Y ⟶ Z) :
      (hoFunctor.map (x ≫ y)).toFunctor ≅
        (hoFunctor.map x).toFunctor ⋙ (hoFunctor.map y).toFunctor :=
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp x y))
  let j₁ : L ⋙ (G ⋙ EB) ⋙ H ≅ K ⋙ nerveToHo ⋙ (hoFunctor.map b').toFunctor ⋙ S :=
    Functor.isoWhiskerRight eG (EB ⋙ H) ≪≫ Functor.isoWhiskerLeft K
      (Functor.isoWhiskerRight eB H ≪≫
        Functor.isoWhiskerLeft nerveToHo ((hoIso b R).symm ≪≫ i₂ ≪≫ hoIso b' r))
  let j₂ : L ⋙ (EA ⋙ (hoFunctor.map P).toFunctor) ⋙ H ≅
      nerveToHo ⋙ (hoFunctor.map (a' ≫ m)).toFunctor ⋙ S :=
    Functor.isoWhiskerRight eA ((hoFunctor.map P).toFunctor ⋙ H) ≪≫
      Functor.isoWhiskerLeft nerveToHo (Functor.isoWhiskerLeft _ (hoIso P R).symm ≪≫
        (hoIso a (P ≫ R)).symm ≪≫ i₁ ≪≫ hoIso (a' ≫ m) r)
  let j : L ⋙ (G ⋙ EB) ⋙ H ≅ L ⋙ (EA ⋙ (hoFunctor.map P).toFunctor) ⋙ H :=
    j₁ ≪≫ Functor.isoWhiskerRight i₀.symm S ≪≫ j₂.symm
  let : Localization.Lifting L W (L ⋙ (G ⋙ EB) ⋙ H) ((G ⋙ EB) ⋙ H) := ⟨Iso.refl _⟩
  let : Localization.Lifting L W (L ⋙ (EA ⋙ (hoFunctor.map P).toFunctor) ⋙ H)
      ((EA ⋙ (hoFunctor.map P).toFunctor) ⋙ H) := ⟨Iso.refl _⟩
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful H).whiskeringRight _).preimageIso
    (Localization.liftNatIso L W _ _ ((G ⋙ EB) ⋙ H)
      ((EA ⋙ (hoFunctor.map P).toFunctor) ⋙ H) j)⟩

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open _root_.DerivedGeometry.SmoothCrystals SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k A B : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  [CommRing B] [Algebra k B] [Algebra.Smooth k B] [Algebra A B] [IsScalarTower k A B]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))]
  {X Y : Over (Spec (CommRingCat.of k))}
  (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ X)
  (q : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ Y) [IsIso q]
  [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] (f : Y ⟶ X)
  (hf : q ≫ f =
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (structureMap k A B)).op ≫ p)
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  {EA : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    hoFunctor.obj (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1})}
  {cA : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k A)) ℤ) ⟶
    Prestack.QCoh (schemeDeRham X)}
  (hA : AreNaturallyEquivalent (cA ≫ restrictSchemeDeRham p)
    (PointModels.crystalSections (PointModels.isResolved_standard k A) ≫ restrictFiniteType k A))
  (eA : DerivedCategory.Q ⋙ EA ≅
    nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cA))
  {EB : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
    hoFunctor.obj (Prestack.QCoh (schemeDeRham Y) : SSet.{u + 1})}
  {cB : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k B)) ℤ) ⟶
    Prestack.QCoh (schemeDeRham Y)}
  (hB : AreNaturallyEquivalent (cB ≫ restrictSchemeDeRham q)
    (PointModels.crystalSections (PointModels.isResolved_standard k B) ≫ restrictFiniteType k B))
  (eB : DerivedCategory.Q ⋙ EB ≅
    nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cB))

include hf hT hA eA hB eB in
/-- **Pullback of crystals is derived inverse image.** -/
theorem exists_inverseImage_crystals :
    ∃ (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
        DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
      (_ : G.CommShift ℤ) (_ : G.IsTriangulated)
      (_ : ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) G)
      (eG : G.obj (DerivedCategory.freeObject (differentialOperators k A)) ≅ transferObject k A B),
      (∀ r : differentialOperators k A,
        G.map ((DerivedCategory.singleFunctor _ 0).map
          (FilteredAlgebra.rightScalar (MulOpposite.op r))) ≫
            eG.hom = eG.hom ≫ (DerivedCategory.singleFunctor _ 0).map
          (DifferentialFrame.transferAction (differentialOperators k B) (transferOperators k A B)
            (MulOpposite.op r))) ∧
      Nonempty (DerivedCategory.Q ⋙ G ≅
        (SemifreeResolution.functor (differentialOperators k A) ⋙
          (inverseImage k A B).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q) ∧
      Nonempty (G ⋙ EB ≅ EA ⋙ (hoFunctor.map
        (Prestack.underlyingPullback (ReductionPoint.schemeDeRhamPrestackMap f))).toFunctor) := by
  let hQA := PointModels.isResolved_standard k A
  let hQB := PointModels.isResolved_standard k B
  let DA := differentialOperators k A
  let DB := differentialOperators k B
  let F := SemifreeResolution.functor DA
  obtain ⟨G, _, _, _, e, he, hres⟩ :=
    BalancedTensorProduct.exists_derived_leftTensor DB DA (transferOperators k A B)
  refine ⟨G, ‹_›, ‹_›, ‹_›, e, he, ?_⟩
  have : ∀ K, QuasiIso ((SemifreeResolution.augmentation DA).app K) := fun K =>
    CochainComplex.SemifreeResolution.quasiIso_augmentation_app _ K
  obtain ⟨eQ⟩ := hres F (SemifreeResolution.augmentation DA) fun K =>
    CochainComplex.SemifreeResolution.isKProjective_complex K
  let eG : DerivedCategory.Q ⋙ G ≅
      (F ⋙ PointModels.inverseImageComplexes k A B) ⋙ DerivedCategory.Q :=
    eQ ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft F
      (NatIso.mapHomologicalComplex (inverseImageTransferIso k A B) (ComplexShape.up ℤ))) _
  refine ⟨⟨eG⟩, ?_⟩
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have Ej : InfinityCat.IsEquivalence (restrictSchemeDeRham q) :=
    isEquivalence_underlyingMap_restrictTo hq _ (whiskerRight_schemeDeRhamPoints_algebra q)
      (ClassicalPoint.isEquivalence_restrict_schemeDeRham q hT)
  have := Ej.1
  have := Ej.2.1
  have : (hoFunctor.map (restrictSchemeDeRham q)).toFunctor.IsEquivalence :=
    isEquivalence_hoFunctor_map Ej
  let r := nerveMap (ClassicalPoint.comapFiniteType (structureMap k A B))
  have hd : Prestack.dgPointsMap (ReductionPoint.schemeDeRhamPrestackMap f) ▷ NFin.{u + 1} ≫
      Prestack.dgPoints.algebra (schemeDeRham X) ▷ NFin.{u + 1} =
        Prestack.dgPoints.algebra (schemeDeRham Y) ▷ NFin.{u + 1} := by
    rw [← comp_whiskerRight, Prestack.dgPointsMap_algebra]
  have hr : r ▷ NFin.{u + 1} ≫
      (nerveMap (finiteTypePoints k A).ι ≫ (PointModels.standard k A).pointAlgebras) ▷
        NFin.{u + 1} =
      (nerveMap (finiteTypePoints k B).ι ≫ (PointModels.standard k B).pointAlgebras) ▷
        NFin.{u + 1} := (comp_whiskerRight _ _ _).symm
  have hc : nerveMap (ClassicalPoint.comap (structureMap k A B)) ▷ NFin.{u + 1} ≫
      (PointModels.standard k A).pointAlgebras ▷ NFin.{u + 1} =
        (PointModels.standard k B).pointAlgebras ▷ NFin.{u + 1} :=
    (comp_whiskerRight _ _ _).symm
  let t := InfinityCat.underlyingMap (coCartesianSectionsRestrictTo (moduleFamilyProj k) r hr)
    (coCartesianSectionsRestrictTo_proj r hr)
  have s₁ : Prestack.underlyingPullback (ReductionPoint.schemeDeRhamPrestackMap f) ≫
      restrictSchemeDeRham q = restrictSchemeDeRham p ≫ t :=
    underlyingMap_restrictTo_square (q := moduleFamilyProj k) _ hd _
      (whiskerRight_schemeDeRhamPoints_algebra q) _ (whiskerRight_schemeDeRhamPoints_algebra p) r
      hr (ClassicalPoint.toSchemeDeRhamPoints_comap _ f hf)
  have s₂ : PointModels.comapSections (S := B) (PointModels.standard k A) ≫
      restrictFiniteType k B = restrictFiniteType k A ≫ t :=
    underlyingMap_restrictTo_square (q := moduleFamilyProj k) _ hc _
      (comp_whiskerRight _ _ _).symm _ (comp_whiskerRight _ _ _).symm r hr rfl
  have h₁ : AreNaturallyEquivalent
      (cA ≫ Prestack.underlyingPullback (ReductionPoint.schemeDeRhamPrestackMap f) ≫
        restrictSchemeDeRham q)
      ((PointModels.crystalSections hQA ≫ PointModels.comapSections (S := B)
        (PointModels.standard k A)) ≫ restrictFiniteType k B) := by
    exact (congrArg₂ AreNaturallyEquivalent
      ((congrArg (cA ≫ ·) s₁).trans (Category.assoc _ _ _).symm)
      (((Category.assoc _ _ _).trans (congrArg (PointModels.crystalSections hQA ≫ ·) s₂)).trans
        (Category.assoc _ _ _).symm)).mpr (hA.comp_right t)
  obtain ⟨i₁⟩ := h₁.nonempty_iso_hoFunctor
  obtain ⟨i₂⟩ := hB.nonempty_iso_hoFunctor
  obtain ⟨i₀⟩ := PointModels.nonempty_iso_crystalSections_resolvedInverseImage (S := B) hQA
  exact nonempty_iso_of_localization DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} DA) (ComplexShape.up ℤ)) eG eA eB
    (Prestack.underlyingPullback (ReductionPoint.schemeDeRhamPrestackMap f))
    (restrictSchemeDeRham q) _ (restrictFiniteType k B) i₀ i₁ i₂

end SatakeTheory.RankOne.DerivedGeometry

end
