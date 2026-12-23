import Canon.Lemmas.MainEquivalence.LinearFunctions.VectorMultiplication

/-!
# Associativity of products of vectors and functions

A vector can be multiplied with functions one after the other, or with their product.  So one
multiplies with a function that has values in a tensor product.

## Main results

* `MainEquivalence.map_associator_comp_vectorMul`: products are associative.
* `MainEquivalence.map_comp_vectorMul_id`: functions with values in a tensor product.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {X Y Z : C} {M : D} {a : F.obj X ⟶ M} {b : F.obj Y ⟶ 𝟙_ D}
  {c : F.obj Z ⟶ 𝟙_ D}

/-- The product with the constant `1`. -/
theorem vectorMul_η : vectorMul F a (η F) = F.map (ρ_ X).hom ≫ a := by
  simp [vectorMul, tensorHom_def']

/-- **Products of vectors and functions are associative.** -/
theorem map_associator_comp_vectorMul :
    F.map (α_ X Y Z).hom ≫ vectorMul F a (functionMul F b c) = vectorMul F (vectorMul F a b) c := by
  have h₁ : a ⊗ₘ functionMul F b c = F.obj X ◁ δ F Y Z ≫ (a ⊗ₘ b ⊗ₘ c) ≫ M ◁ (λ_ _).hom := by
    rw [functionMul, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have h₂ : vectorMul F a b ⊗ₘ c = δ F X Y ▷ F.obj Z ≫ ((a ⊗ₘ b) ⊗ₘ c) ≫ (ρ_ _).hom ▷ 𝟙_ D := by
    rw [vectorMul, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [vectorMul, h₁, vectorMul, h₂]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.associativity_assoc, ← associator_naturality_assoc, triangle_assoc]

/-- Products are associative, with the inverse associator. -/
theorem map_associator_inv_comp_vectorMul :
    F.map (α_ X Y Z).inv ≫ vectorMul F (vectorMul F a b) c = vectorMul F a (functionMul F b c) := by
  rw [← map_associator_comp_vectorMul, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id,
    Category.id_comp]

/-- **Multiplication by a vector** `v` of `Y ⊗ Z`, followed by a function of `Z`. -/
theorem map_comp_vectorMul_id {X' : C} (v : 𝟙_ C ⟶ Y ⊗ Z) (r : X ⊗ Y ⟶ X') :
    F.map ((ρ_ X).inv ≫ X ◁ v ≫ (α_ X Y Z).inv ≫ r ▷ Z) ≫ vectorMul F (𝟙 _) c =
      (ρ_ _).inv ≫ F.obj X ◁ (ε F ≫ F.map v ≫ vectorMul F (𝟙 _) c) ≫ μ F X Y ≫ F.map r := by
  have h : F.map (α_ X Y Z).inv ≫ δ F (X ⊗ Y) Z = δ F X (Y ⊗ Z) ≫ F.obj X ◁ δ F Y Z ≫
      (α_ _ _ _).inv ≫ μ F X Y ▷ F.obj Z := by
    rw [Functor.OplaxMonoidal.associativity_inv_assoc]
    simp
  simp only [Functor.map_comp, Category.assoc, map_whiskerRight_comp_vectorMul, Category.comp_id]
  simp [vectorMul, tensorHom_def', reassoc_of% h, ← whisker_exchange_assoc,
    -Functor.LaxMonoidal.right_unitality]

end MainEquivalence

end
