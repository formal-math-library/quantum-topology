import Canon.DerivedGeometry.FlatDescent.Proofs
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Proofs.LiftedFiniteType
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.AssemblyFamilies
import Canon.Lemmas.SatakeTheory.IndProper.Proofs.CrystalLocalisation
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Forgetful.FamilySides

/-!
# Pullback along the map to the de Rham prestack forgets the action, for cheap affine points

On the derived stacks of smooth separated schemes of finite type there are functors from tuples of
D-modules to crystals which localise single complexes, and which pullback along any map to the
de Rham prestack turns into the inverse images of the underlying modules: it forgets the action.

## Main definitions and results

* `SatakeTheory.SmoothCrystalsLight.IsExtendedInverseImage`: functors extending the inverse images;
* `SatakeTheory.SmoothCrystalsLight.exists_forgetfulCrystals`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex InfinityCat.RelativeLocalization AlgebraicGeometry

noncomputable section

namespace SatakeTheory.SmoothCrystalsLight

open DerivedGeometry DerivedGeometry.Prestack

attribute [local instance] smooth_hom isSeparated_hom

variable {k : Type u} [Field k] [CharZero k]
  {F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}
  (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

/-- The functors `Λ₀` come from a family extending the inverse images at lifted points. -/
def IsExtendedInverseImage (c : CocartesianLifts (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)))
    (D : DiscreteHomotopy k) (Λ₀ : ∀ X, kFlatFibre X ⟶ QCohTensor (F.obj X)) : Prop :=
  ∃ Φ₀ : qcohPairs F ⟶ moduleFamily k, IsFamilyOver Scheme.KFlatTuple.proj F Φ₀ Λ₀ ∧
    AreNaturallyEquivalentOver (moduleFamilyProj k) (liftedPairs.toQCohPairs D F η ≫ Φ₀)
      (liftedPairs.family smoothSeparatedFiniteType_le_qcsSchemes c D F η)

/-- **Restriction of quasi-coherent sheaves to lifted points**, on derived stacks of smooth
separated schemes of finite type, is an equivalence. -/
theorem isEquivalence_restrict_toDgPointsAt (D : DiscreteHomotopy k)
    (X : (smoothSeparatedFiniteType k).FullSubcategory)
    (hη : IsUniversalMapTo IsDerivedStack (η.app X)) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (F.obj X) ▷ NFin.{u + 1})
      (liftedPoints.toDgPointsAt D F η X)) := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨XM, qM, j, hqM, hj, hw⟩ :=
    IsCoCartesianFamily.exists_replacement (isCoCartesianFamily_moduleFamilyProj k) hT
  exact liftedPoints.isEquivalence_restrict_toDgPointsAt D F η X hT
    (isCoCartesianFibration_moduleFamilyProj k) hqM.1 hj hw
    (isEquivalence_restrict_descentCone hT
      (fun R S φ hφ Z hZ hR =>
        (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 Z hZ hR).2.2.2.1) hqM.1 hj hw) hη

/-- Pullback along a map to the de Rham prestack turns functors with the modules of the underlying
tuples at points in reductions into those of a family extending the inverse images, after forgetting
the action. -/
theorem isForgetfulSquare_of_reductionPoints
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    {c : CocartesianLifts (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k))} {D : DiscreteHomotopy k}
    {Λ₀ : ∀ X, kFlatFibre X ⟶ QCohTensor (F.obj X)} (hΛ₀ : IsExtendedInverseImage η c D Λ₀)
    (X : (smoothSeparatedFiniteType k).FullSubcategory) {q : F.obj X ⟶ deRham (F.obj X)}
    (hq : IsToDeRham q) {Λ : (dModuleOver X).toSSet ⟶ DModTensor (F.obj X)}
    (hΛ : Λ ≫ qcohProj (deRham (F.obj X)) =
      (operatorFibre DModuleTuple.proj X).ι ≫ operatorToNFin DModuleTuple.proj)
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k)
      ((nerveMap (toReductionPoint X.obj) ≫ ReductionPoint.toDgPoints (η.app X)) ▷ _ ≫
        MonoidalClosed.uncurry (Λ ≫ (DModTensor (F.obj X)).ι ≫ fst _ _))
      (finiteTypePairs smoothSeparatedFiniteType_le_qcsSchemes c X)) :
    IsForgetfulSquare q Λ (Λ₀ X) := by
  obtain ⟨Φ₀, hΦ₀, he₀⟩ := hΛ₀
  have : Smooth X.obj.hom := inferInstance
  have : LocallyOfFinitePresentation X.obj.hom := inferInstance
  have hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints (η.app X)) :=
    isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hη X)
  obtain ⟨j, hjs, hj⟩ := liftedPoints.exists_finiteTypeLifts D F η X
    (isEquivalence_restrict_toDgPointsAt η D X (hη X))
  obtain ⟨W, hW₀, hW₁, hW⟩ := exists_homotopy_reductionPoints D F η hq hcl hjs
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  exact isForgetfulSquare_of_points hΛ (hΦ₀.proj X) hj W hW₀ hW₁ hW
    (CatTransfer.areNaturallyEquivalentOver_trans hM h
      (CatTransfer.areNaturallyEquivalentOver_symm hM
        (areNaturallyEquivalentOver_inverseImage_side smoothSeparatedFiniteType_le_qcsSchemes c η X
          D hΦ₀ he₀ hjs)))

/-- Pullback along a map to the de Rham prestack turns the functors of a family extending the
crystals into those of a family extending the inverse images, after forgetting the action. -/
theorem isForgetfulSquare_of_extends
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    {c : CocartesianLifts (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k))} {D : DiscreteHomotopy k}
    {Φ : crystalPairs F ⟶ moduleFamily k} {Λ : ∀ X, (dModuleOver X).toSSet ⟶ DModTensor (F.obj X)}
    (hΦ : IsFamilyOver DModuleTuple.proj (F ⋙ deRhamFunctor k) Φ Λ)
    (he : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (pairsMap (ReductionPoint.toPointsFamily η) ≫ Φ)
      (reductionPairs.family (smoothSeparatedFiniteType k)))
    {Λ₀ : ∀ X, kFlatFibre X ⟶ QCohTensor (F.obj X)}
    (hΛ₀ : IsExtendedInverseImage η c D Λ₀)
    (X : (smoothSeparatedFiniteType k).FullSubcategory) {q : F.obj X ⟶ deRham (F.obj X)}
    (hq : IsToDeRham q) : IsForgetfulSquare q (Λ X) (Λ₀ X) :=
  isForgetfulSquare_of_reductionPoints η hη hΛ₀ X hq (hΦ.proj X)
    (areNaturallyEquivalentOver_crystal_side (β := ReductionPoint.toPointsFamily η)
      smoothSeparatedFiniteType_le_qcsSchemes c X hΦ he)

/-- **Crystals localise complexes of D-modules, and pullback forgets the action.** -/
theorem exists_forgetfulCrystals (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) :
    ∃ Λ : ∀ X, (dModuleOver X).toSSet ⟶ DModTensor (F.obj X),
      (∀ X, ∃ L, IsCompatibleLocalization (Λ X) L) ∧
        ∀ (c : CocartesianLifts (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)))
          (D : DiscreteHomotopy k) (Λ₀ : ∀ X, kFlatFibre X ⟶ QCohTensor (F.obj X)),
          IsExtendedInverseImage η c D Λ₀ → ∀ (X : (smoothSeparatedFiniteType k).FullSubcategory)
            (q : F.obj X ⟶ deRham (F.obj X)), IsToDeRham q →
              IsForgetfulSquare q (Λ X) (Λ₀ X) := by
  obtain ⟨Φ, Λ, hΦ, he⟩ := exists_isFamilyOver_crystalPairs_of_isUniversalMapTo η hη
    (reductionPairs.isFamily_family _ η) (reductionPairs.isCoCartesianEdge_family _)
  refine ⟨Λ, fun X => ?_, fun c D Λ₀ hΛ₀ X q hq =>
    isForgetfulSquare_of_extends η hη hΦ he hΛ₀ X hq⟩
  obtain ⟨s, l, hs, hlι, hl⟩ := exists_isLocalizationAt_of_extends_crystals η hη hΦ he X
  have := X.property.2.2
  have : X.obj.left.IsSeparated := ⟨by
    rw [Limits.terminal.hom_ext (Limits.terminal.from X.obj.left)
      (X.obj.hom ≫ Limits.terminal.from _)]
    infer_instance⟩
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  exact exists_isCompatibleLocalization_of_isLocalizationAt hs hlι hl

end SatakeTheory.SmoothCrystalsLight

end
