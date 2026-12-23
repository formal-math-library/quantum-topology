import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.Proofs.AffineCrystalFamilies
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.Proofs.SectionsLocalisation
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.PointSections

/-!
# Crystals of complexes as a localisation, on one scheme

For a smooth separated scheme of finite type the crystals of K-flat complexes of D-modules, read
as sections over its classical points, localise the complexes at quasi-isomorphisms: on an affine
open with coordinates they agree with the comparison of sections, and sections glue.

## Main results

* `SatakeTheory.SmoothCrystalsLight.isLocalizationAt_crystalPointSections`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry MarkedPair
open DerivedGeometry.SmoothCrystals (ClassicalPoint PointModels smooth_functions)
open SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals (finiteTypePoints qcQuasiIso fromKFlat)

noncomputable section

namespace SatakeTheory.RankOne.SmoothCrystalsLight

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  SatakeTheory.RankOne.SmoothCrystalsLight.ReductionPoint

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.SmoothCrystals.functionsModule sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  (X : P.FullSubcategory)

/-- The family of a crystal at the points of the functions on an open, restricted. -/
theorem whisker_crystalPointSections_sectionFamily {C : Type (u + 1)} [Category.{u} C]
    (G : C ⥤ ReductionPoint X.obj) :
    nerveMap G ▷ _ ≫ _ ◁ crystalPointSections X ≫ MarkedPair.sectionFamily (moduleOneProj k)
        (fst (nerve (ReductionPoint X.obj)) Δ[0] ≫ nerveMap (ReductionPoint.forget X.obj) ≫
          resolvedPoints k)
        (stdSimplex.obj₀Equiv.symm 0) ≫
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
      nerveProdMap C (isKFlatDModuleComplex X.obj).FullSubcategory ≫
        nerveMap (G.prod (𝟭 _)) ≫ crystalFamily X := by
  rw [crystalPointSections_sectionFamily X, ← reassoc_of% (nerveProdMap_natural G (𝟭 _))]
  rfl

/-- **The crystals of complexes localise to sections over the classical points.** -/
theorem isLocalizationAt_crystalPointSections (hX : smoothSeparatedFiniteType k X.obj) :
    IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
      (crystalPointSections X) := by
  refine isLocalizationAt_sections_of_etaleCharts hX (crystalPointSections X)
    (isInvertibleEdge_crystalPointSections X)
    (fun hW K hK z N η hη => isCartesianEdge_crystalPointSections X hW K hK hη) fun {W} hW => ?_
  have := smooth_functions (k := k) hW
  let F := (finiteTypePoints k Γ(X.obj.left, W)).ι.prod (openSectionsComplex hW)
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveProdMap _ _)
    (areNaturallyEquivalentOver_crystalFamily_openSections (X := X) hW)
  have e : nerveMap (finiteTypePoints k Γ(X.obj.left, W)).ι ▷ _ ≫
      _ ◁ nerveMap (openSectionsComplex hW) ≫ PointModels.pointPairs =
        nerveProdMap _ _ ≫ nerveMap F :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  rw [whisker_crystalPointSections_sectionFamily X, reassoc_of% e]
  exact h'

end SatakeTheory.RankOne.SmoothCrystalsLight

end
