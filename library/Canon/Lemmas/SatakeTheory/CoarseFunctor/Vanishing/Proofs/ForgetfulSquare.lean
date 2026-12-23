import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.SchemeDeRhamPoints
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalFamily
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Forgetful.Proofs.ForgetfulPullback

/-!
# Pullback to the stack of a scheme forgets the action

Crystals on the de Rham prestacks of smooth schemes compare with D-modules on them.  The de Rham
prestack of the stack of a scheme is that of the scheme, and points of the scheme in reductions of
algebras of finite type correspond to each other.  So pullback of these crystals to the stack has
the underlying quasi-coherent sheaves of the D-modules.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.toDgPoints_comp_dgPointsMap`
* `SatakeTheory.CoarseFunctor.exists_deRham_reductionPoints`
* `SatakeTheory.CoarseFunctor.isForgetfulSquare_schemeDeRham`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex InfinityCat.RelativeLocalization AlgebraicGeometry
  DerivedGeometry DerivedGeometry.Prestack
open LanglandsTheory.CrystalPoint (finiteTypePoints finiteTypePointsFamily)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open SmoothCrystalsLight

attribute [local instance] smooth_hom isSeparated_hom

variable {k : Type u} [Field k] [CharZero k]

/-- A map to the de Rham prestack of a scheme that keeps classical points keeps the points in
reductions. -/
theorem toDgPoints_comp_dgPointsMap {X : Over (Spec (CommRingCat.of k))} {Y : Prestack k}
    {η : (schemeOrdinaryPoints k).obj X ⟶ Y.obj}
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve X}
    (he : schemeOnClassicalPoints η ≫ e = 𝟙 _) {φ : deRham Y ⟶ (schemeDeRham k).obj X}
    (hφ : Hom.points φ ≫ (fibreProduct (ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj X)).pointsProjection
          (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ =
            ClosedSupport.deRhamClassicalPoint Y ≫ e) :
    ReductionPoint.toDgPoints η ≫ dgPointsMap φ = finiteTypePoints X := by
  refine ((isPullback_dgPoints ((schemeDeRham k).obj X)).paste_horiz
    (isPullback_functorDeRham_points ((Scheme.schemePoints (CommRingCat.of k)).obj X))).hom_ext
      ?_ ?_
  · have h : (ReductionPoint.toDgPoints η ≫ dgPointsMap φ) ≫
        ((dgPoints ((schemeDeRham k).obj X)).ι ≫ fst _ _) ≫ _ ≫ fst _ _ =
        (ReductionPoint.toDgPoints η ≫ ClosedSupport.dgClassicalPoint Y) ≫ e :=
      congrArg (fun f => ReductionPoint.toDgPoints η ≫ ((dgPoints (deRham Y)).ι ≫ fst _ _) ≫ f) hφ
    refine h.trans ?_
    rw [ReductionPoint.toDgPoints_classical, ReductionPoint.toClassicalPoints, Category.assoc, he,
      Category.comp_id]
    exact (congrArg (nerveMap (LanglandsTheory.CrystalPoint.ofReductionPoint X) ≫ ·)
      ((congrArg (· ≫ _ ≫ fst _ _) ((isPullback_dgPoints _).lift_fst _ _
        (LanglandsTheory.CrystalPoint.toDeRham_proj _))).trans
          ((isPullback_fibreProduct _ _).lift_fst _ _
            (LanglandsTheory.CrystalPoint.nerveMap_toPoint_proj _)))).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (dgPointsMap_algebra φ)).trans
      ((ReductionPoint.toDgPoints_algebra η).trans
        (LanglandsTheory.CrystalPoint.finiteTypePoints_algebra X).symm))

/-- **The de Rham prestack of the stack of a scheme** is that of the scheme, points in reductions
corresponding to each other. -/
theorem exists_deRham_reductionPoints {X : Over (Spec (CommRingCat.of k))} {Y : Prestack k}
    (η : (schemeOrdinaryPoints k).obj X ⟶ Y.obj)
    (hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints η)) :
    ∃ φ : deRham Y ⟶ (schemeDeRham k).obj X, IsPointwiseEquivalence φ ∧
      ReductionPoint.toDgPoints η ≫ dgPointsMap φ = finiteTypePoints X :=
  let ⟨_, φ, _, he, hφ, hφe⟩ := LanglandsSpectral.RankOne.exists_deRham_classicalPoints η hcl
  ⟨φ, hφ, toDgPoints_comp_dgPointsMap he hφe⟩

/-- **Pullback to the stack of a smooth scheme forgets the action** of D-modules, for a comparison
of crystals on the de Rham prestacks of schemes. -/
theorem isForgetfulSquare_schemeDeRham
    {F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}
    (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    {Φ : (familyPairs DModuleTuple.proj ((smoothSeparatedFiniteType k).ι ⋙
      Prestack.schemeDeRham k) : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      (dModuleOver X).toSSet ⟶ Prestack.QCohTensor ((Prestack.schemeDeRham k).obj X.obj)}
    (hΦ : IsFamilyOver DModuleTuple.proj _ Φ Λ)
    (he : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (pairsMap (finiteTypePointsFamily (smoothSeparatedFiniteType k).ι) ≫ Φ)
      (reductionPairs.family (smoothSeparatedFiniteType k)))
    {c : CocartesianLifts (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k))} {D : DiscreteHomotopy k}
    {Λ₀ : ∀ X, kFlatFibre X ⟶ QCohTensor (F.obj X)} (hΛ₀ : IsExtendedInverseImage η c D Λ₀)
    (X : (smoothSeparatedFiniteType k).FullSubcategory) {q : F.obj X ⟶ deRham (F.obj X)}
    (hq : IsToDeRham q) {φ : deRham (F.obj X) ⟶ (Prestack.schemeDeRham k).obj X.obj}
    (hφ : ReductionPoint.toDgPoints (η.app X) ≫ dgPointsMap φ = finiteTypePoints X.obj) :
    IsForgetfulSquare q (Λ X ≫ pullback φ) (Λ₀ X) := by
  refine isForgetfulSquare_of_reductionPoints η hη hΛ₀ X hq
    ((Category.assoc _ _ _).trans ((congrArg (Λ X ≫ ·) (pullback_proj φ)).trans (hΦ.proj X)))
    (cast (congrArg (fun a => AreNaturallyEquivalentOver (moduleFamilyProj k) a _) ?_)
      (areNaturallyEquivalentOver_crystal_side smoothSeparatedFiniteType_le_qcsSchemes c X hΦ he))
  refine Eq.trans ?_ (congrArg ((nerveMap (toReductionPoint X.obj) ≫
    ReductionPoint.toDgPoints (η.app X)) ▷ _ ≫ ·) (familyOf_comp_pullback φ (Λ X))).symm
  rw [← comp_whiskerRight_assoc, Category.assoc, hφ]
  rfl

end SatakeTheory.CoarseFunctor

end
