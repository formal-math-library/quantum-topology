/-
Endomorphisms of the identity functor of a braided monoidal category that commute with the
tensor product up to a family of endomorphisms on one side force these to be identities.
-/
import Canon.Lemmas.PrTensor.TwistedUnit

/-!
# Comparing the identity functor with a twist of its lineators

The identity functor of a monoidal category `C` is a bimodule functor of `C` over itself in
several ways: a monoidal automorphism `τ` of the identity functor twists the left lineator
to `τ_x ▷ m`, or the right lineator to `m ◁ τ_y`. A bimodule transformation from the
identity functor with its identity lineators to a twisted one is a family `φ` with
`x ◁ φ_m = φ_(x ⊗ m) ≫ τ_x ▷ m` and `φ_m ▷ y = φ_(m ⊗ y)`, or the mirror equations. In a
braided category such a family with invertible components exists only if the twist is
trivial.

* `PrTensorLemmas.eq_id_of_whiskerLeft_eq_comp_whiskerRight`: the case of the left lineator.
* `PrTensorLemmas.eq_id_of_whiskerRight_eq_comp_whiskerLeft`: the case of the right lineator.
-/

universe v u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Let `φ` be a natural family of endomorphisms of the objects of a braided monoidal
category, with left inverses `ψ`, and `t` a family of endomorphisms. If
`x ◁ φ m = φ (x ⊗ m) ≫ t x ▷ m` and `φ m ▷ y = φ (m ⊗ y)`, then every `t x` is an
identity. -/
theorem eq_id_of_whiskerLeft_eq_comp_whiskerRight (φ ψ t : ∀ x : C, x ⟶ x)
    (hnat : ∀ {x y : C} (f : x ⟶ y), φ x ≫ f = f ≫ φ y) (hψ : ∀ x : C, ψ x ≫ φ x = 𝟙 x)
    (hl : ∀ x m : C, x ◁ φ m = φ (x ⊗ m) ≫ t x ▷ m)
    (hr : ∀ m y : C, φ m ▷ y = φ (m ⊗ y)) (x : C) : t x = 𝟙 x := by
  have h1 : φ x = (ρ_ x).inv ≫ φ (x ⊗ 𝟙_ C) ≫ (ρ_ x).hom := by
    rw [hnat (ρ_ x).hom, Iso.inv_hom_id_assoc]
  have h2 : φ x = (λ_ x).inv ≫ φ (𝟙_ C ⊗ x) ≫ (λ_ x).hom := by
    rw [hnat (λ_ x).hom, Iso.inv_hom_id_assoc]
  have h3 : φ x = φ x ≫ t x := by
    conv_lhs => rw [h2, ← hr, leftUnitor_conj_whiskerRight_eq, hl x (𝟙_ C)]
    rw [Category.assoc, rightUnitor_naturality, ← Category.assoc, ← Category.assoc,
      Category.assoc _ _ (ρ_ x).hom, ← h1]
  calc t x = (ψ x ≫ φ x) ≫ t x := by rw [hψ, Category.id_comp]
    _ = ψ x ≫ φ x := by rw [Category.assoc, ← h3]
    _ = 𝟙 x := hψ x

/-- Let `φ` be a natural family of endomorphisms of the objects of a braided monoidal
category, with left inverses `ψ`, and `t` a family of endomorphisms. If
`x ◁ φ m = φ (x ⊗ m)` and `φ m ▷ y = φ (m ⊗ y) ≫ m ◁ t y`, then every `t y` is an
identity. -/
theorem eq_id_of_whiskerRight_eq_comp_whiskerLeft (φ ψ t : ∀ x : C, x ⟶ x)
    (hnat : ∀ {x y : C} (f : x ⟶ y), φ x ≫ f = f ≫ φ y) (hψ : ∀ x : C, ψ x ≫ φ x = 𝟙 x)
    (hl : ∀ x m : C, x ◁ φ m = φ (x ⊗ m))
    (hr : ∀ m y : C, φ m ▷ y = φ (m ⊗ y) ≫ m ◁ t y) (y : C) : t y = 𝟙 y := by
  have h1 : φ y = (ρ_ y).inv ≫ φ (y ⊗ 𝟙_ C) ≫ (ρ_ y).hom := by
    rw [hnat (ρ_ y).hom, Iso.inv_hom_id_assoc]
  have h2 : φ y = (λ_ y).inv ≫ φ (𝟙_ C ⊗ y) ≫ (λ_ y).hom := by
    rw [hnat (λ_ y).hom, Iso.inv_hom_id_assoc]
  have h3 : φ y = φ y ≫ t y := by
    conv_lhs => rw [h1, ← hl, ← leftUnitor_conj_whiskerRight_eq, hr (𝟙_ C) y]
    rw [Category.assoc, leftUnitor_naturality, ← Category.assoc, ← Category.assoc,
      Category.assoc _ _ (λ_ y).hom, ← h2]
  calc t y = (ψ y ≫ φ y) ≫ t y := by rw [hψ, Category.id_comp]
    _ = ψ y ≫ φ y := by rw [Category.assoc, ← h3]
    _ = 𝟙 y := hψ y

end PrTensorLemmas
