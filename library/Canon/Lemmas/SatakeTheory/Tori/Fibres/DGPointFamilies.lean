import Canon.DerivedGeometry.QCoh

/-!
# Families of dg points of a prestack

A family of dg points of a prestack is a family of points with a family of dg algebras that present
their algebras.

## Main definitions and results

* `SatakeTheory.dgPointFamily`: the family of dg points.
* `SatakeTheory.dgPointFamily_map`: it is natural in the prestack.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite DerivedGeometry

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {Y Z : Prestack k} {K M : SSet.{u + 1}} (y : K ⟶ Y.points)
  (δ : K ⟶ DGAlgebra k) (h : y ≫ Y.proj = δ ≫ toAnimated k)

/-- The dg points of a family of points with dg algebras that present their algebras. -/
def dgPointFamily : K ⟶ Prestack.dgPoints Y :=
  SSet.Subcomplex.lift (lift y δ) (by
    rintro d _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) x)

/-- The points of the family. -/
theorem dgPointFamily_points : dgPointFamily y δ h ≫ (Prestack.dgPoints Y).ι ≫ fst _ _ = y :=
  (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)

/-- The dg algebras of the family. -/
theorem dgPointFamily_algebra : dgPointFamily y δ h ≫ Prestack.dgPoints.algebra Y = δ :=
  (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

/-- Families with the same points and dg algebras are equal. -/
theorem dgPoints_hom_ext {f g : K ⟶ Prestack.dgPoints Y}
    (h₁ : f ≫ (Prestack.dgPoints Y).ι ≫ fst _ _ = g ≫ (Prestack.dgPoints Y).ι ≫ fst _ _)
    (h₂ : f ≫ Prestack.dgPoints.algebra Y = g ≫ Prestack.dgPoints.algebra Y) : f = g :=
  (cancel_mono (Prestack.dgPoints Y).ι).1 (CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)))

/-- The family under a map of prestacks. -/
theorem dgPointFamily_map (f : Y ⟶ Z)
    (h' : (y ≫ Prestack.Hom.points f) ≫ Z.proj = δ ≫ toAnimated k) :
    dgPointFamily y δ h ≫ Prestack.dgPointsMap f =
      dgPointFamily (y ≫ Prestack.Hom.points f) δ h' := by
  refine dgPoints_hom_ext ?_ ?_
  · rw [dgPointFamily_points, Category.assoc, Prestack.dgPointsMap, SSet.Subcomplex.lift_ι_assoc,
      Category.assoc, whiskerRight_fst, ← Category.assoc (SSet.Subcomplex.ι _),
      ← Category.assoc (dgPointFamily y δ h), dgPointFamily_points]
  · rw [dgPointFamily_algebra, Category.assoc, Prestack.dgPointsMap_algebra, dgPointFamily_algebra]

end SatakeTheory

end
