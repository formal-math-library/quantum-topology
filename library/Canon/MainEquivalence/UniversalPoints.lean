import Canon.DerivedGeometry.ClassicalStack
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Morphisms of prestacks with universal points

Bundles for a parabolic subgroup have bundles for its Levi subgroup, and a bundle for the Levi
subgroup often comes from a universal bundle for the parabolic subgroup, over a smooth algebra. So
do the points of some morphisms of prestacks in groupoids.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.algebraMapOver`: the algebra of a point over another one.
* `DerivedGeometry.ClassicalPrestack.HasUniversalPoints`: morphisms with universal points.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}
  (q : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)

variable {q} in
/-- The map from the algebra of a point to that of a point of the source over it. -/
def algebraMapOver {y : Y.obj} (b : StructuredArrow y q.toFunctor) :
    Y.p.obj y ⟶ X.p.obj b.right :=
  Y.p.map b.hom ≫ eqToHom (q.w_obj b.right)

/-- A morphism of prestacks in groupoids *has universal points* if the points of its source over
each point of its target are those under one of them, smooth over the given point. -/
def HasUniversalPoints : Prop :=
  ∀ y : Y.obj, ∃ b : StructuredArrow y q.toFunctor, Nonempty (Limits.IsInitial b) ∧
    (algebraMapOver b).hom.toRingHom.Smooth

end DerivedGeometry.ClassicalPrestack

end
