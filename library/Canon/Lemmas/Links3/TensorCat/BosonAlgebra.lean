import Canon.Lemmas.Links3.TensorCat.BiproductTensor
import Canon.Published3.TensorCat.Boson
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The laws of the multiplication of a boson

The multiplication on `𝟙 ⊕ z` for an isomorphism `e : z ⊗ z ≅ 𝟙` has the unit `𝟙`. If the braiding
of `z` with itself is the identity, then it is associative and commutative.

## Main statements

* `Published3.bosonMul_assoc`, `Published3.assoc_of_braiding`: associativity.
* `Published3.braiding_comp_bosonMul`: commutativity.
-/

namespace Published3

open CategoryTheory MonoidalCategory Limits

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- If the braiding of `z` with itself is the identity, then every isomorphism `e : z ⊗ z ≅ 𝟙` is
associative. -/
theorem assoc_of_braiding [BraidedCategory C] {z : C} (hz : (β_ z z).hom = 𝟙 (z ⊗ z))
    (e : z ⊗ z ≅ 𝟙_ C) :
    e.hom ▷ z ≫ (λ_ z).hom = (α_ z z z).hom ≫ z ◁ e.hom ≫ (ρ_ z).hom := by
  have h1 := BraidedCategory.hexagon_forward z z z
  rw [hz, id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id] at h1
  have h2 : (β_ z (z ⊗ z)).inv = (α_ z z z).hom :=
    Iso.inv_ext ((cancel_epi (α_ z z z).hom).1 (h1.trans (Category.comp_id _).symm))
  have h3 := BraidedCategory.braiding_naturality_right z e.hom
  rw [← Iso.inv_comp_eq, h2] at h3
  rw [← h3]
  simp

variable [Preadditive C] [HasBinaryBiproducts C] [MonoidalPreadditive C]

section

variable {z : C} (e : z ⊗ z ≅ 𝟙_ C)

/-- The product of two elements of `𝟙`. -/
@[reassoc]
theorem inl_inl_bosonMul :
    (biprod.inl ⊗ₘ biprod.inl) ≫ bosonMul e = (λ_ (𝟙_ C)).hom ≫ biprod.inl := by
  simp [bosonMul, tensorHom_comp_tensorHom_assoc]

/-- The product of an element of `𝟙` and one of `z`. -/
@[reassoc]
theorem inl_inr_bosonMul :
    (biprod.inl ⊗ₘ biprod.inr) ≫ bosonMul e = (λ_ z).hom ≫ biprod.inr := by
  simp [bosonMul, tensorHom_comp_tensorHom_assoc]

/-- The product of an element of `z` and one of `𝟙`. -/
@[reassoc]
theorem inr_inl_bosonMul :
    (biprod.inr ⊗ₘ biprod.inl) ≫ bosonMul e = (ρ_ z).hom ≫ biprod.inr := by
  simp [bosonMul, tensorHom_comp_tensorHom_assoc]

/-- The product of two elements of `z`. -/
@[reassoc]
theorem inr_inr_bosonMul : (biprod.inr ⊗ₘ biprod.inr) ≫ bosonMul e = e.hom ≫ biprod.inl := by
  simp [bosonMul, tensorHom_comp_tensorHom_assoc]

/-- The multiplication is associative when `e` is. -/
theorem bosonMul_assoc (h : e.hom ▷ z ≫ (λ_ z).hom = (α_ z z z).hom ≫ z ◁ e.hom ≫ (ρ_ z).hom) :
    bosonMul e ▷ (𝟙_ C ⊞ z) ≫ bosonMul e =
      (α_ _ _ _).hom ≫ (𝟙_ C ⊞ z) ◁ bosonMul e ≫ bosonMul e := by
  have h₁ : ∀ {U V W : C} (i : U ⟶ 𝟙_ C ⊞ z) (j : V ⟶ 𝟙_ C ⊞ z) (k : W ⟶ 𝟙_ C ⊞ z),
      ((i ⊗ₘ j) ⊗ₘ k) ≫ bosonMul e ▷ (𝟙_ C ⊞ z) ≫ bosonMul e =
        (((i ⊗ₘ j) ≫ bosonMul e) ⊗ₘ k) ≫ bosonMul e := fun i j k => by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have h₂ : ∀ {U V W : C} (i : U ⟶ 𝟙_ C ⊞ z) (j : V ⟶ 𝟙_ C ⊞ z) (k : W ⟶ 𝟙_ C ⊞ z),
      ((i ⊗ₘ j) ⊗ₘ k) ≫ (α_ _ _ _).hom ≫ (𝟙_ C ⊞ z) ◁ bosonMul e ≫ bosonMul e =
        (α_ _ _ _).hom ≫ (i ⊗ₘ ((j ⊗ₘ k) ≫ bosonMul e)) ≫ bosonMul e := fun i j k => by
    rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id]
  have h₃ : ∀ {T U V : C} (a : T ⟶ U) (i : U ⟶ 𝟙_ C ⊞ z) (k : V ⟶ 𝟙_ C ⊞ z),
      ((a ≫ i) ⊗ₘ k) ≫ bosonMul e = a ▷ V ≫ (i ⊗ₘ k) ≫ bosonMul e := fun a i k => by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  have h₄ : ∀ {T U V : C} (a : T ⟶ V) (i : U ⟶ 𝟙_ C ⊞ z) (k : V ⟶ 𝟙_ C ⊞ z),
      (i ⊗ₘ (a ≫ k)) ≫ bosonMul e = U ◁ a ≫ (i ⊗ₘ k) ≫ bosonMul e := fun a i k => by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  refine tensor_tensor_biprod_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    rw [h₁, h₂] <;>
    simp only [inl_inl_bosonMul, inl_inr_bosonMul, inr_inl_bosonMul, inr_inr_bosonMul, h₃, h₄]
  iterate 7 monoidal
  rw [reassoc_of% h]

/-- The inclusion of `𝟙` is a left unit. -/
theorem inl_whiskerRight_bosonMul :
    biprod.inl ▷ (𝟙_ C ⊞ z) ≫ bosonMul e = (λ_ (𝟙_ C ⊞ z)).hom := by
  refine whiskerLeft_biprod_ext ?_ ?_
  · rw [← tensorHom_def'_assoc, inl_inl_bosonMul, leftUnitor_naturality]
  · rw [← tensorHom_def'_assoc, inl_inr_bosonMul, leftUnitor_naturality]

/-- The inclusion of `𝟙` is a right unit. -/
theorem whiskerLeft_inl_bosonMul :
    (𝟙_ C ⊞ z) ◁ biprod.inl ≫ bosonMul e = (ρ_ (𝟙_ C ⊞ z)).hom := by
  refine whiskerRight_biprod_ext ?_ ?_
  · rw [← tensorHom_def_assoc, inl_inl_bosonMul, rightUnitor_naturality, unitors_equal]
  · rw [← tensorHom_def_assoc, inr_inl_bosonMul, rightUnitor_naturality]

end

variable [BraidedCategory C]

/-- The multiplication is commutative if the braiding of `z` with itself is the identity. -/
theorem braiding_comp_bosonMul {z : C} (hz : (β_ z z).hom = 𝟙 (z ⊗ z)) (e : z ⊗ z ≅ 𝟙_ C) :
    (β_ (𝟙_ C ⊞ z) (𝟙_ C ⊞ z)).hom ≫ bosonMul e = bosonMul e := by
  refine tensor_biprod_ext ?_ ?_ ?_ ?_ <;> rw [BraidedCategory.braiding_naturality_assoc]
  · rw [inl_inl_bosonMul, ← Category.assoc, braiding_leftUnitor, unitors_equal]
  · rw [inl_inr_bosonMul, inr_inl_bosonMul]
    simp
  · rw [inl_inr_bosonMul, inr_inl_bosonMul]
    simp
  · rw [inr_inr_bosonMul, hz, Category.id_comp]

end Published3
