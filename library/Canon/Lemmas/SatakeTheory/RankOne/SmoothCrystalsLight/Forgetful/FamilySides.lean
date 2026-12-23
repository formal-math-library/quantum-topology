import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Criterion
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Forgetful.FibreComparison
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Forgetful.StrictFamily

/-!
# The functors of the two families at points of finite type, for cheap affine points

At points of finite type of a scheme both the functor of an extended family of crystals and,
after forgetting the action, that of an extended family of inverse images have the modules of the
underlying tuples pulled back to the points.

## Main results

* `SatakeTheory.SmoothCrystalsLight.areNaturallyEquivalentOver_crystal_side`;
* `SatakeTheory.SmoothCrystalsLight.areNaturallyEquivalentOver_inverseImage_side`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization InfinityCat.diagramMappingSimplex SSet

noncomputable section

namespace SatakeTheory.RankOne.SmoothCrystalsLight

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry _root_.DerivedGeometry.Prestack
open SatakeTheory.RankOne.DerivedGeometry.DeRhamLine (finiteTypeAlgebras)

/-- A map of pairs over one object, restricted along points. -/
theorem comp_whiskerRight_pairs {E A B T P P' M : SSet.{u}} (r : E ⟶ A) (t : A ⟶ B)
    (m : A ⊗ T ⟶ P') (m' : B ⊗ T ⟶ P) (p : P' ⟶ P) (Φ : P ⟶ M) (h : m ≫ p = t ▷ T ≫ m') :
    (r ≫ t) ▷ T ≫ m' ≫ Φ = r ▷ T ≫ m ≫ p ≫ Φ := by
  rw [comp_whiskerRight, Category.assoc, reassoc_of% h]

/-- Pairs over one object along a map of the categories over the base. -/
theorem pairsAt_fibreProductLeft {C T T' : Type (u + 1)} [Category.{u} C] [Category.{u} T]
    [Category.{u} T'] {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {pr' : T' ⥤ Cᵒᵖ × FinPtd.{u + 1}}
    {G : C ⥤ SSet.{u + 1}} (c : C) (f : nerve T' ⟶ nerve T)
    (hf : f ≫ operatorToBase pr = operatorToBase pr')
    (Ψ : (operatorFibre pr' c : SSet.{u + 1}) ⟶ (operatorFibre pr c : SSet.{u + 1}))
    (h : Ψ ≫ (operatorFibre pr c).ι = (operatorFibre pr' c).ι ≫ f) :
    pairsAt pr' G c ≫ fibreProductLeft f hf = G.obj c ◁ Ψ ≫ pairsAt pr G c := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨z, σ⟩ := x
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h d) σ).symm
  · rfl

/-- A map of pairs over one object, restricted along points, after a change of the tuples. -/
theorem whiskerRight_comp_pairs {E A T T' P' P M : SSet.{u}} (r : E ⟶ A) (Ψ : T' ⟶ T)
    (m' : A ⊗ T' ⟶ P') (m : A ⊗ T ⟶ P) (p : P' ⟶ P) (g : P ⟶ M) (h : m' ≫ p = A ◁ Ψ ≫ m) :
    r ▷ T' ≫ m' ≫ p ≫ g = E ◁ Ψ ≫ r ▷ T ≫ m ≫ g := by
  rw [reassoc_of% h, whisker_exchange_assoc]

variable {k : Type u} [Field k] [CharZero k]
    {P : ObjectProperty (Over (AlgebraicGeometry.Spec (CommRingCat.of k)))}
  (hP : P ≤ qcsSchemes k) (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
  {F : P.FullSubcategory ⥤ Prestack k} (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
  (X : P.FullSubcategory)

/-- The affine points of the points of finite type, with tuples over the scheme. -/
abbrev finiteTypePairs :
    nerve ((finiteTypeAlgebras k).ι ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
        (dModuleOver X : SSet.{u + 1}) ⟶ moduleFamily k :=
  _ ◁ forgetOver X ≫ nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
      ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj)) ▷ _ ≫
    pairsAt Scheme.KFlatTuple.proj (affinePointsDiagram P) X ≫ pointPairs.family P hP c

/-- The strict chains have the underlying tuples with their points. -/
theorem strictChains_forget_family :
    strictChains hP X ≫ nerveMap (DTuplePoint.forget hP) ≫ TuplePoint.family hP c =
      finiteTypePairs hP c X := by
  have h₁ := reassoc_of% (dPointPairs.toDTuplePoint_forget (P := P) hP)
  have h₂ : pairsAt DModuleTuple.proj (affinePointsDiagram P) X ≫ dPointPairs.forget P =
      (affinePointsDiagram P).obj X ◁ forgetOver X ≫
        pairsAt Scheme.KFlatTuple.proj (affinePointsDiagram P) X :=
    pairsAt_fibreProductLeft X (nerveMap DModuleTuple.forget) (dPointPairs.forget_base P)
      (forgetOver X) (Subcomplex.lift_ι _ _)
  rw [strictChains, Category.assoc, Category.assoc, h₁]
  exact whiskerRight_comp_pairs (nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
      ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj))) (forgetOver X)
    (pairsAt DModuleTuple.proj (affinePointsDiagram P) X)
    (pairsAt Scheme.KFlatTuple.proj (affinePointsDiagram P) X) (dPointPairs.forget P)
    (pointPairs.family P hP c) h₂

/-- **The functor of crystals at points of finite type.** -/
theorem areNaturallyEquivalentOver_crystal_side
    [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
    {Φ : crystalPairs F ⟶ moduleFamily k} {Λ : ∀ X, (dModuleOver X).toSSet ⟶ DModTensor (F.obj X)}
    (hΦ : IsFamilyOver DModuleTuple.proj (F ⋙ deRhamFunctor k) Φ Λ)
    (he : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (pairsMap (ReductionPoint.toPointsFamily η) ≫ Φ) (reductionPairs.family P)) :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      ((nerveMap (toReductionPoint X.obj) ≫ ReductionPoint.toDgPoints (η.app X)) ▷ _ ≫
        MonoidalClosed.uncurry (Λ X ≫ (DModTensor (F.obj X)).ι ≫ fst _ _))
      (finiteTypePairs hP c X) := by
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have e₁ : (nerveMap (toReductionPoint X.obj) ≫ ReductionPoint.toDgPoints (η.app X)) ▷ _ ≫
        MonoidalClosed.uncurry (Λ X ≫ (DModTensor (F.obj X)).ι ≫ fst _ _) =
      nerveMap (toReductionPoint X.obj) ▷ _ ≫
        pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X ≫
          pairsMap (ReductionPoint.toPointsFamily η) ≫ Φ :=
    (congrArg ((nerveMap (toReductionPoint X.obj) ≫ ReductionPoint.toDgPoints (η.app X)) ▷ _ ≫ ·)
      (hΦ.restrict X)).trans
      (comp_whiskerRight_pairs (nerveMap (toReductionPoint X.obj))
        ((ReductionPoint.toPointsFamily η).app X)
        (pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X)
        (pairsOver DModuleTuple.proj (F ⋙ deRhamFunctor k) X)
        (pairsMap (ReductionPoint.toPointsFamily η)) Φ
        (pairsAt_pairsMap DModuleTuple.proj (ReductionPoint.toPointsFamily η) X))
  rw [e₁, ← strictChains_forget_family hP c X]
  refine CatTransfer.areNaturallyEquivalentOver_trans hq ?_
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (reductionPairs.areNaturallyEquivalentOver_family_strict hP X)
      (CatTransfer.areNaturallyEquivalentOver_comp_left _
        (areNaturallyEquivalentOver_strictToAffine_family hP c)))
  exact CatTransfer.areNaturallyEquivalentOver_comp_left _
    (CatTransfer.areNaturallyEquivalentOver_comp_left _ he)

/-- **The functor of inverse images at lifted points of finite type.** -/
theorem areNaturallyEquivalentOver_inverseImage_side (D : DiscreteHomotopy k)
    {Φ₀ : qcohPairs F ⟶ moduleFamily k} {Λ₀ : ∀ X, kFlatFibre X ⟶ QCohTensor (F.obj X)}
    (hΦ₀ : IsFamilyOver Scheme.KFlatTuple.proj F Φ₀ Λ₀)
    (he : AreNaturallyEquivalentOver (moduleFamilyProj k) (liftedPairs.toQCohPairs D F η ≫ Φ₀)
      (liftedPairs.family hP c D F η))
    {j : nerve ((finiteTypeAlgebras k).ι ⋙
        (Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶
      (liftsAt D F η X : SSet.{u + 1})}
    (hj : j ≫ pointwiseLifts.source = nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
      ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj))) :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (_ ◁ forgetOver X ≫ (j ≫ liftedPoints.toDgPointsAt D F η X) ▷ _ ≫
        MonoidalClosed.uncurry (Λ₀ X ≫ (QCohTensor (F.obj X)).ι ≫ fst _ _))
      (finiteTypePairs hP c X) := by
  have e₁ : (j ≫ liftedPoints.toDgPointsAt D F η X) ▷ _ ≫
        MonoidalClosed.uncurry (Λ₀ X ≫ (QCohTensor (F.obj X)).ι ≫ fst _ _) =
      j ▷ _ ≫ pairsAt Scheme.KFlatTuple.proj (liftedPoints D F η) X ≫
        liftedPairs.toQCohPairs D F η ≫ Φ₀ :=
    (congrArg ((j ≫ liftedPoints.toDgPointsAt D F η X) ▷ _ ≫ ·) (hΦ₀.restrict X)).trans
      (comp_whiskerRight_pairs j ((liftedPoints.toDgPoints D F η).app X)
        (pairsAt Scheme.KFlatTuple.proj (liftedPoints D F η) X)
        (pairsOver Scheme.KFlatTuple.proj F X) (liftedPairs.toQCohPairs D F η) Φ₀
        (pairsAt_pairsMap Scheme.KFlatTuple.proj (liftedPoints.toDgPoints D F η) X))
  have e₂ : nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
        ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj)) ▷ _ ≫
          pairsAt Scheme.KFlatTuple.proj (affinePointsDiagram P) X ≫ pointPairs.family P hP c =
      j ▷ _ ≫ pairsAt Scheme.KFlatTuple.proj (liftedPoints D F η) X ≫
        liftedPairs.family hP c D F η := by
    rw [← hj]
    exact comp_whiskerRight_pairs j ((liftedPoints.source D F η).app X)
      (pairsAt Scheme.KFlatTuple.proj (liftedPoints D F η) X)
      (pairsAt Scheme.KFlatTuple.proj (affinePointsDiagram P) X)
      (liftedPairs.toPointPairs D F η) (pointPairs.family P hP c)
      (pairsAt_pairsMap Scheme.KFlatTuple.proj (liftedPoints.source D F η) X)
  rw [e₁, finiteTypePairs, e₂]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left _
    (CatTransfer.areNaturallyEquivalentOver_comp_left _
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ he))

end SatakeTheory.RankOne.SmoothCrystalsLight

end
