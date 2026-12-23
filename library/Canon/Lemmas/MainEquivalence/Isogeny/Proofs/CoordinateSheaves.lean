import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.DescendsSmallModel
import Canon.Lemmas.LanglandsTheory.Family.LiftableArrow
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.Equivalence
import Canon.Lemmas.MainEquivalence.Isogeny.CoordinateModules
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GlobalData

/-!
# Sheaves over the module without labels

For a connected reductive group, the chains of Hecke actions over the module without labels are
bundles with a square root of the line.  So the sheaves on chains with a point of affine space, over
this module, are those on the product of the gerbe of roots with affine space.

## Main results

* `MainEquivalence.isEquivalence_bunIdentityPoint`
* `MainEquivalence.isEquivalence_coordinateSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands SSet
  LanglandsTheory
open DerivedGeometry.ClassicalPrestack (classicalPoints isPullback_classicalPoints deRhamMap)
open SatakeTheory.MainEquivalence (prodFst prodSnd)

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

include hH

/-- **The identity points are bundles with roots.** -/
theorem isEquivalence_bunIdentityPoint : IsEquivalence (bunIdentityPoint χ hχ) ∧
    AreNaturallyEquivalent (𝟙 _) (IdentityPoints.fromGerbe χ hχ ≫ bunIdentityPoint χ hχ) := by
  have := quasicategory_dgAlgebra k
  have hW := leftFibrations_dgLift (leftFibrations_globalPoints hH χ hχ)
  have h₁ := LanglandsTheory.leftFibrations_operationPoints hW (Operation.identity
    (π := HeckeActionOperad.toFinPtd) (HeckeActionOperad.moduleObject.{u + 1} 0) bunPosition)
  have h₂ := Prestack.leftFibrations_dgPointsAlgebra (squareRootGerbe L).deRham
  have e₂ := leftFibrations.areNaturallyEquivalent_of_homotopy h₂
    (IdentityPoints.gerbeHomotopy χ hχ) (Prestack.dgPointsHomotopy_algebra _ _)
      (IdentityPoints.ι₀_gerbeHomotopy χ hχ) (IdentityPoints.ι₁_gerbeHomotopy χ hχ)
  have e₁ := leftFibrations.areNaturallyEquivalent_of_homotopy h₁
    (IdentityPoints.pointHomotopy χ hχ) (IdentityPoints.pointHomotopy_algebra χ hχ)
      (IdentityPoints.ι₀_pointHomotopy χ hχ) (IdentityPoints.ι₁_pointHomotopy χ hχ)
  have := h₁.innerFibration
  have := h₂.innerFibration
  have q₁ := quasicategory_of_innerFibration (LanglandsSpectral.operationPoints.base
    (globalOperations χ hχ) (pullback.snd _ _) (Operation.identity
      (π := HeckeActionOperad.toFinPtd) (HeckeActionOperad.moduleObject.{u + 1} 0) bunPosition))
  have q₂ := quasicategory_of_innerFibration (Prestack.dgPoints.algebra (squareRootGerbe L).deRham)
  refine ⟨⟨q₁, q₂, IdentityPoints.fromGerbe χ hχ, ?_, ?_⟩, e₂⟩
  · exact e₁
  · exact e₂.symm

variable {n : ℕ} {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ uliftFunctor.{u + 1})

/-- **The identity points with coordinates are bundles with roots and coordinates.** -/
theorem isEquivalence_coordinateIdentityPoint :
    IsEquivalence (coordinateIdentityPoint χ hχ α) := by
  have hl : leftFibrations (Prestack.dgPointsMap (deRhamMap
      (prodFst (squareRootGerbe L) (.ofFunctor F)))) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_dgPointsMap_prodFst (squareRootGerbe L) (.ofFunctor F)).flip
      (Prestack.leftFibrations_dgPointsAlgebra _)
  obtain ⟨h₁, h₂⟩ := isEquivalence_bunIdentityPoint hH χ hχ
  exact (hl.isCoCartesianFibration.exists_isEquivalence_lift_of_isPullback
    (isPullback_coordinateIdentityPoint χ hχ α).flip h₁ h₂).1

/-- **Sheaves on bundles with roots and coordinates are those over the module without labels.** -/
theorem isEquivalence_coordinateSheaves : IsEquivalence (coordinateSheaves χ hχ α) := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hE := (isAlgebraDatum_globalCoordinateSpace χ hχ n).isCoCartesianFibration hH
  have := hE.1
  have : Quasicategory (LanglandsSpectral.tupleFibre (globalDatumOperations _)
      (globalDatumAlgebras (globalCoordinateSpace χ hχ n).hom) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject.{u + 1} 0))) :=
    quasicategory_fibre (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom) _
  exact LevelFibre.isEquivalence_sectionsToFibre eq_bunPosition.{u} (globalDatumOperations _)
    (globalDatumAlgebras _) (moduleFamilyProj k) _ _ (coordinateIdentityPoint_algebra χ hχ α) hp
      (MarkedPair.descends_of_isEquivalence hp _ (isEquivalence_coordinateIdentityPoint hH χ hχ α))

end MainEquivalence
