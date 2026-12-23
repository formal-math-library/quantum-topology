import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Structure maps of an induced monoidal category

If the objects of a monoidal category are compared with products by isomorphisms, then the structure
maps that these isomorphisms induce are the only ones that make the comparison compatible with the
associator and the unitors.
-/

open CategoryTheory MonoidalCategory

namespace Links5

variable {D : Type*} [Category D] [MonoidalCategory D] {X Y Z V W V' W' : D}

theorem associator_eq_of (a : X ⊗ Y ≅ V) (b : Y ⊗ Z ≅ W) (c : V ⊗ Z ≅ V') (d : X ⊗ W ≅ W')
    {f : V' ⟶ W'} (h : (α_ X Y Z).hom ≫ X ◁ b.hom ≫ d.hom = a.hom ▷ Z ≫ c.hom ≫ f) :
    ((c.symm ≪≫ (a.symm ⊗ᵢ Iso.refl Z)) ≪≫ α_ X Y Z ≪≫ ((Iso.refl X ⊗ᵢ b) ≪≫ d)).hom = f := by
  simp [h]

theorem leftUnitor_eq_of (a : 𝟙_ D ≅ V) (c : V ⊗ X ≅ W) {f : W ⟶ X}
    (h : a.hom ▷ X ≫ c.hom ≫ f = (λ_ X).hom) :
    ((c.symm ≪≫ (a.symm ⊗ᵢ Iso.refl X)) ≪≫ λ_ X).hom = f := by
  simp [← h]

theorem rightUnitor_eq_of (a : 𝟙_ D ≅ V) (c : X ⊗ V ≅ W) {f : W ⟶ X}
    (h : X ◁ a.hom ≫ c.hom ≫ f = (ρ_ X).hom) :
    ((c.symm ≪≫ (Iso.refl X ⊗ᵢ a.symm)) ≪≫ ρ_ X).hom = f := by
  simp [← h]

end Links5
