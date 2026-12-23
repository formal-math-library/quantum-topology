import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalFamily

/-!
# Functors from D-modules to crystals that come from the values of complexes

Crystals on smooth schemes are one family of modules over the pairs of a tuple of complexes of
D-modules and a point of the de Rham prestack.  Over the points in reductions of schemes it consists
of the values of complexes.  On K-flat complexes this family gives functors from the derived
categories of D-modules to crystals.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 5.

## Main definitions

* `SatakeTheory.ExtendsReductionPoints`: functors that come from such a family.
-/

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat SSet
open DerivedGeometry.SmoothCrystals (fromKFlat)
open InfinityCat.diagramMappingSimplex (pairsMap)
open LanglandsTheory.CrystalPoint (finiteTypePointsFamily isSeparated_of_fullSubcategory
  schemePrestack smooth_of_fullSubcategory)

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]

/-- The functors `E X` from the derived categories of D-modules on smooth schemes to crystals come
from one family of modules, which over the points in reductions consists of the values of
complexes. -/
def ExtendsReductionPoints
    (E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})) : Prop :=
  ∃ (Φ : (familyPairs DModuleTuple.proj ((smoothSeparatedFiniteType k).ι ⋙ schemeDeRham k) :
      SSet.{u + 1}) ⟶ moduleFamily k)
    (Λ : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      (dModuleOver X).toSSet ⟶ QCohTensor ((schemeDeRham k).obj X.obj)),
    IsFamilyOver DModuleTuple.proj _ Φ Λ ∧
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (pairsMap (finiteTypePointsFamily (smoothSeparatedFiniteType k).ι) ≫ Φ)
      (SmoothCrystalsLight.reductionPairs.family (smoothSeparatedFiniteType k)) ∧
    ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      ∃ (s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet)
        (l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
          QCoh (schemePrestack X.obj).deRham),
        s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X) ∧
        l ≫ (QCoh (schemePrestack X.obj).deRham).ι = s ≫ Λ X ∧
        Nonempty (fromKFlat X.obj ⋙ DerivedCategory.Q ⋙ E X ≅
          nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map l))

end SatakeTheory

end
