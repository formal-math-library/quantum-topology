import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.Proofs.FibreFamilyComparison
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Forgetful.FamilyIso
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.AffineTupleComparison
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.OpenSectionsKFlat

/-!
# Crystals on an affine open as the resolved comparison

Over the algebras and the positions, the family of modules of the crystals at classical points of
finite type in an affine open agrees with the resolved comparison of the sections over the open.
The file rests on `SmoothCrystalsLight.Descent.AffineTupleComparison`.

## Main results

* `SatakeTheory.SmoothCrystalsLight.areNaturallyEquivalentOver_crystalFamily_openSections`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory InfinityCat SSet

namespace SatakeTheory.RankOne.SmoothCrystalsLight

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals
  SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra SmoothCrystals.functionsModule

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  {X : P.FullSubcategory} {W : X.obj.left.Opens} (hW : IsAffineOpen W)

/-- **The crystals at the points of an affine open are the resolved comparison** of the sections
over it. -/
theorem areNaturallyEquivalentOver_crystalFamily_openSections :
    haveI := smooth_functions (k := k) hW
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (nerveMap (landsInPairs hW) ≫ ReductionPoint.crystalFamily X)
      (nerveMap ((finiteTypePoints k Γ(X.obj.left, W)).ι.prod (openSectionsComplex hW)) ≫
        (PointModels.standard k Γ(X.obj.left, W)).resolvedComparison) := by
  have := smooth_functions (k := k) hW
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  obtain ⟨i, hi⟩ := exists_fibreTupleIso hW
  let e := Functor.isoWhiskerRight i (ModuleTuple.toSemifreeTuples k)
  have h₁ := SemifreeTuples.areNaturallyEquivalentOver_toFamily e.hom
    (fun c => ⟨rfl, InducedCategory.hom_ext ((congrArg (semifreeResolutionFunctor k).map
      (hi c).1).trans ((semifreeResolutionFunctor k).map_id _))⟩)
    (fun c => ⟨rfl, (hi c).2⟩) fun c =>
      LocalizationExistence.isInvertibleEdge_app (SemifreeTuples.toFamily k)
        (SSet.isInvertibleEdge_nerve_mk₁ (e.hom.app c))
  have h₂ := areNaturallyEquivalentOver_fibreFamily (openPointPairs hW) fun c =>
    quasiIso_fibreAugmentation_openSections hW (c.1.obj, c.2)
  rw [ReductionPoint.crystalFamily,
    affineFamily_comp _ _ _ _ (landsInPairs_crystalTuple_proj hW)]
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_symm hq h₁) h₂

end SatakeTheory.RankOne.SmoothCrystalsLight

end
