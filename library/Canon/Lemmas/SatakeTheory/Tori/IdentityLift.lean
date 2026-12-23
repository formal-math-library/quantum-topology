import Canon.DerivedGeometry.ClassicalStack

/-!
# Morphisms of points over an identity

A morphism of points of a prestack in groupoids whose map of algebras is an identification lies
over the identity.

## Main results

* `SatakeTheory.Tori.isHomLift_id_of_map_eq`.
-/

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory.Tori

/-- A morphism whose map of algebras is an identification lies over the identity. -/
theorem isHomLift_id_of_map_eq {k : Type u} [CommRing k] (Y : ClassicalPrestack k)
    {R : CommAlgCat.{u} k} {a b : Y.obj} (φ : a ⟶ b) (ha : Y.p.obj a = R) (hb : Y.p.obj b = R)
    (h : Y.p.map φ = eqToHom (ha.trans hb.symm)) : Y.p.IsHomLift (𝟙 R) φ :=
  IsHomLift.of_fac' Y.p _ _ ha hb (by rw [h, Category.id_comp, eqToHom_trans])

end SatakeTheory.Tori
