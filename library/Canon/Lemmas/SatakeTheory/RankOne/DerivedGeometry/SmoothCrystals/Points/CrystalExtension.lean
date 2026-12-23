import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Points.FamilyExtension
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Points.Restriction

/-!
# The crystal family from a family at classical points

A family of modules over the pairs of a chain of tuples of D-modules and classical points of the de
Rham prestack of its last scheme extends to one over the pairs with dg points of the de Rham
prestacks, with functors on every scheme, D-modules being the sections over the classical points.

## Main results

* `DerivedGeometry.exists_isFamilyOver_crystalPairs`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open SatakeTheory.RankOne.DerivedGeometry.DeRhamLine (finiteTypeEmbedding)

/-- **Families at classical points extend to the pairs of the crystal comparison.** -/
theorem exists_isFamilyOver_crystalPairs {k : Type u} [Field k] [CharZero k]
    {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} {F : P.FullSubcategory ⥤ Prestack k}
    (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hU : ∀ X, IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (Prestack.restrictedPoints.point (Prestack.deRham (F.obj X))
            (finiteTypeEmbedding k))
          (Prestack.restrictedPoints.point_proj _ _) :
        Over.mk (Prestack.restrictedPoints.base (Prestack.deRham (F.obj X))
            (finiteTypeEmbedding k) ≫ finiteTypeEmbedding k) ⟶
          Over.mk (Prestack.deRham (F.obj X)).proj))
    (hη : ∀ X, InfinityCat.IsEquivalence (schemeOnClassicalPoints (η.app X)))
    {Φ' : (pairs (operatorToBase (DModuleTuple.proj (P := P))) (ReductionPoint.diagram P.ι) :
      SSet.{u + 1}) ⟶ moduleFamily k}
    (hΦ' : IsFamily (operatorToNFin (DModuleTuple.proj (P := P)))
      (ReductionPoint.toPointsFamily η ≫ dgPointsAlgebras (F ⋙ Prestack.deRhamFunctor k)) (𝟙 _)
      (moduleFamilyProj k) (𝟙 _) Φ')
    (hcart : ∀ e : (pairs (operatorToBase (DModuleTuple.proj (P := P)))
        (ReductionPoint.diagram P.ι) : SSet.{u + 1}) _⦋1⦌,
      (DModuleTuple.proj (P := P)).IsStronglyCocartesian
          ((DModuleTuple.proj (P := P)).map
            (show ComposableArrows (DModuleTuple P) 1 from e.1.1).hom)
          (show ComposableArrows (DModuleTuple P) 1 from e.1.1).hom →
        IsCoCartesianEdge (moduleFamilyProj k) (Φ'.app _ e)) :
    ∃ (Φ : crystalPairs F ⟶ moduleFamily k)
      (Λ : ∀ X, (dModuleOver X).toSSet ⟶ Prestack.DModTensor (F.obj X)),
      IsFamilyOver DModuleTuple.proj (F ⋙ Prestack.deRhamFunctor k) Φ Λ ∧
        AreNaturallyEquivalentOver (moduleFamilyProj k)
          (pairsMap (ReductionPoint.toPointsFamily η) ≫ Φ) Φ' :=
  exists_isFamilyOver_of_restrict (pr := DModuleTuple.proj (P := P))
    (G := F ⋙ Prestack.deRhamFunctor k) (ReductionPoint.toPointsFamily η)
    (isCoCartesianFibration_moduleFamilyProj k)
    (fun X => ReductionPoint.isEquivalence_restrict (η.app X) hT (hU X) (hη X)) hΦ' hcart

end SatakeTheory.RankOne.DerivedGeometry

end
