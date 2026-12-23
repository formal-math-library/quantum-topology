import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Proofs.CoordinateLocalisation
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsCompact

/-!
# Crystals on a smooth affine scheme with coordinates and modules over its operators

For an algebra with étale coordinates the crystal of a complex of modules over the differential
operators, spread from the classical points to all points of the de Rham prestack of its spectrum,
is a localisation at quasi-isomorphisms.  So the homotopy category of quasi-coherent sheaves on the
de Rham prestack is the derived category of modules over the operators.

## Main results

* `DerivedGeometry.exists_crystals_localisation_schemeDeRham`: the localisation.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  SatakeTheory.RankOne.InfinityCat
open InfinityFoundations AlgebraicGeometry CobordismGeneral.Localisation
open LanglandsStatement (schemeDeRham)

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open _root_.DerivedGeometry.SmoothCrystals SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  (σ : Type u) [Finite σ] [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R] {X : Over (Spec (CommRingCat.of k))}
  (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X) [IsIso p]
  [LocallyOfFiniteType X.hom] [IsSeparated X.hom]

omit [IsIso p] [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [Algebra.Smooth k R] in
/-- The points of finite type of the algebra among the points of the de Rham prestack lie over
their standard models. -/
theorem whiskerRight_schemeDeRhamPoints_algebra :
    (nerveMap (ClassicalPoint.toReductionPoint p) ≫ ReductionPoint.toSchemeDeRhamPoints X) ▷
        NFin.{u + 1} ≫ Prestack.dgPoints.algebra (schemeDeRham X) ▷ NFin.{u + 1} =
      (nerveMap (finiteTypePoints k R).ι ≫ (PointModels.standard k R).pointAlgebras) ▷
        NFin.{u + 1} :=
  (comp_whiskerRight _ _ _).symm.trans
    (congrArg (· ▷ NFin.{u + 1}) (ClassicalPoint.toSchemeDeRhamPoints_algebra p))

/-- Restriction of sheaves on the de Rham prestack to the points of finite type of the algebra. -/
abbrev restrictSchemeDeRham :
    (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1}) ⟶
      underlying (coCartesianSectionsProj (moduleFamilyProj k)
        ((nerveMap (finiteTypePoints k R).ι ≫ (PointModels.standard k R).pointAlgebras) ▷
          NFin.{u + 1})) :=
  InfinityCat.underlyingMap (coCartesianSectionsRestrictTo (moduleFamilyProj k)
      (nerveMap (ClassicalPoint.toReductionPoint p) ≫ ReductionPoint.toSchemeDeRhamPoints X)
      (whiskerRight_schemeDeRhamPoints_algebra p))
    (coCartesianSectionsRestrictTo_proj _ (whiskerRight_schemeDeRhamPoints_algebra p))

/-- Restriction of sections over the classical points to the points of finite type. -/
abbrev restrictFiniteType (k R : Type u) [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] :
    (PointModels.standard k R).sections ⟶
      underlying (coCartesianSectionsProj (moduleFamilyProj k)
        ((nerveMap (finiteTypePoints k R).ι ≫ (PointModels.standard k R).pointAlgebras) ▷
          NFin.{u + 1})) :=
  InfinityCat.underlyingMap (coCartesianSectionsRestrictTo (moduleFamilyProj k)
      (nerveMap (finiteTypePoints k R).ι)
      (comp_whiskerRight _ (PointModels.standard k R).pointAlgebras NFin.{u + 1}).symm)
    (coCartesianSectionsRestrictTo_proj _ _)

include σ in
/-- **The crystals localise complexes over the operators, on the de Rham prestack.** -/
theorem exists_crystals_localisation_schemeDeRham (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    ∃ c : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
        Prestack.QCoh (schemeDeRham X),
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
        (ModuleCat.{u} (differentialOperators k R)) (ComplexShape.up ℤ))) c ∧
      AreNaturallyEquivalent (c ≫ restrictSchemeDeRham p)
        (PointModels.crystalSections (PointModels.isResolved_standard k R) ≫
          restrictFiniteType k R) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have Ei : InfinityCat.IsEquivalence (restrictFiniteType k R) :=
    isEquivalence_underlyingMap_restrictTo hq _ (comp_whiskerRight _ _ _).symm
      (isEquivalence_restrict_finiteTypePoints (PointModels.standard k R))
  have Ej : InfinityCat.IsEquivalence (restrictSchemeDeRham p) :=
    isEquivalence_underlyingMap_restrictTo hq _ (whiskerRight_schemeDeRhamPoints_algebra p)
      (ClassicalPoint.isEquivalence_restrict_schemeDeRham p hT)
  obtain ⟨hd, hs, G, h₁, h₂⟩ := id Ej
  refine ⟨(PointModels.crystalSections (PointModels.isResolved_standard k R) ≫
    restrictFiniteType k R) ≫ G,
    isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_comp_of_isEquivalence
      (PointModels.isLocalizationAt_crystalSections_of_formallyEtale σ
        (PointModels.isResolved_standard k R)) Ei)
      ⟨hs, hd, restrictSchemeDeRham p, h₂.symm, h₁.symm⟩, ?_⟩
  simpa only [Category.assoc, Category.comp_id] using
    h₂.comp_left (PointModels.crystalSections (PointModels.isResolved_standard k R) ≫
      restrictFiniteType k R)

end SatakeTheory.RankOne.DerivedGeometry

end
