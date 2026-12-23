import Canon.DerivedGeometry.ClassicalDeRham
import Canon.Lemmas.LanglandsTheory.Family.DGPointSections

/-!
# Pulling back families of sheaves

A family of sheaves is pulled back along a map of prestacks as the family of its sections over dg
points is, and a family of crystals along the map of de Rham prestacks.

## Main results

* `SatakeTheory.comp_underlyingPullback_ι`: families of sheaves.
* `SatakeTheory.comp_dmodPullback_ι`: families of crystals.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsTheory

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- Crystals are pulled back as sheaves on de Rham prestacks. -/
theorem dmodPullback_eq {Y Z : ClassicalPrestack k}
    (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    ClassicalPrestack.dmodPullback F =
      Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F) :=
  rfl

variable {K S : SSet.{u + 1}}

/-- The pullback of a family of sheaves is that of its sections over dg points. -/
theorem comp_underlyingPullback_ι {Y Z : Prestack k} (φ : Y ⟶ Z)
    (M : K ⟶ (Prestack.QCoh Z : SSet.{u + 1})) :
    (M ≫ Prestack.underlyingPullback φ) ≫ (Prestack.QCoh Y).ι =
      (M ≫ (Prestack.QCoh Z).ι) ≫ LanglandsSpectral.sectionsPullback (moduleFamilyProj k)
        (Prestack.dgPointsMap φ) (Prestack.dgPointsMap_algebra φ) :=
  (Category.assoc M _ _).trans ((congrArg (M ≫ ·) ((SSet.Subcomplex.lift_ι _ _).trans
    (congrArg (_ ≫ ·) (sectionsPullback_dgPointsMap φ).symm))).trans (Category.assoc _ _ _).symm)

/-- The pullback of a family of crystals is that of its sections over dg points. -/
theorem comp_dmodPullback_ι {Y Z : ClassicalPrestack k}
    (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (M : K ⟶ S)
    (i : S ⟶ (Prestack.QCoh Z.deRham : SSet.{u + 1})) :
    (M ≫ i ≫ ClassicalPrestack.dmodPullback F) ≫ (Prestack.QCoh Y.deRham).ι =
      ((M ≫ i) ≫ (Prestack.QCoh Z.deRham).ι) ≫
        LanglandsSpectral.sectionsPullback (moduleFamilyProj k)
          (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F)) (Prestack.dgPointsMap_algebra _) :=
  (congrArg (· ≫ _) (Category.assoc M i _).symm).trans (comp_underlyingPullback_ι _ _)

end SatakeTheory
