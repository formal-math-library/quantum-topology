import Canon.HigherFusion.FusionTwo.Classification.EndUnit

/-!
# Endomorphisms of a unit with trivial interchange

The braiding of two endomorphisms of a unit of a linear Gray category is an identity, coerced
along an equality of its ends, exactly when the interchange of the two endomorphisms, in the
opposite order, is one.

## Main results

* `ShortProofs.HigherFusion.braiding_eq_eqToHom_iff`: that equivalence.
-/

universe w u v x

open CategoryTheory Bicategory MonoidalCategory HigherFusion

namespace ShortProofs.HigherFusion

/-- An inverse is an identity coerced along an equality exactly when the map is, also after
transporting the map along functors equal to the identity. -/
private theorem inv_eq_eqToHom_iff {B : Type u} [Bicategory.{w, v} B] {o X : B} (hX : X = o)
    (R L : (o ⟶ o) ⥤ (X ⟶ X)) (hR : HEq R (𝟭 (o ⟶ o))) (hL : HEq L (𝟭 (o ⟶ o)))
    {f g : o ⟶ o} (b : f ≫ g ≅ g ≫ f) (e : R.obj f ≫ L.obj g ≅ L.obj g ≫ R.obj f)
    (hb : HEq b.hom e.hom) :
    (∃ h, b.inv = eqToHom h) ↔ ∃ h, e.hom = eqToHom h := by
  subst hX
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hL
  obtain rfl : b = e := Iso.ext (eq_of_heq hb)
  refine ⟨fun ⟨h, hi⟩ => ⟨h.symm, ?_⟩, fun ⟨h, hh⟩ => ⟨h.symm, ?_⟩⟩
  · rw [← Category.comp_id b.hom, ← eqToHom_refl _ rfl, ← eqToHom_trans h h.symm, ← hi]
    simp
  · rw [← Category.comp_id b.inv, ← eqToHom_refl _ rfl, ← eqToHom_trans h h.symm, ← hh]
    simp

variable {k : Type x} [Field k] {ι : Type} (D : LinearGrayCat.{x, u} k ι) (i : ι)

/-- The braiding of `z` and `z'` is an identity coerced along an equality exactly when the
interchange of `z'` and `z` is. -/
theorem braiding_eq_eqToHom_iff (z z' : D.EndUnit i) :
    (∃ h, (β_ z z').hom = eqToHom h) ↔ ∃ h, (D.interchange z' z).hom = eqToHom h :=
  inv_eq_eqToHom_iff ((D.grayMonoid i).tensorObj_unit_left _)
    ((D.grayMonoid i).rightTensor (D.unit i)) ((D.grayMonoid i).leftTensor (D.unit i))
    ((D.grayMonoid i).rightTensor_unit _ _) ((D.grayMonoid i).leftTensor_unit _ _)
    ((D.grayMonoid i).endUnitBraiding z' z) ((D.grayMonoid i).interchange z' z)
    ((D.grayMonoid i).endUnitBraiding_hom z' z)

end ShortProofs.HigherFusion
