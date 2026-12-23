import Canon.Lemmas.MainEquivalence.Reducible.ExteriorSteps

/-!
# Maps from products of exterior products

If the functor that sends an object to its exterior product with a fixed one is full, maps from a
product of exterior products to an exterior product are products of exterior products.

## Main result

* `MainEquivalence.exists_exteriorMul_eq`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

variable {C D T : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Category* D]
  [MonoidalCategory D] [Category* T] [MonoidalCategory T] (G : T ⥤ C) [G.Monoidal] (F : D ⥤ C)
  [F.Monoidal] {K₁ K₂ K₃ : T} (c : K₁ ⊗ K₂ ⟶ K₃) {X₁ X₂ X₃ : D}

/-- A product of exterior products in terms of the product of the first factors. -/
theorem exteriorMul_eq_comp (p : X₁ ⊗ X₂ ⟶ X₃) :
    exteriorMul G F c p = exteriorMul G F c (𝟙 _) ≫ _ ◁ F.map p := by
  rw [exteriorMul, exteriorMul, F.map_id, Category.comp_id, Category.assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id]

/-- **Maps from a product of exterior products** come from maps from the product of the second
factors. -/
theorem exists_exteriorMul_eq [IsIso c] [(F ⋙ tensorLeft (G.obj K₃)).Full]
    (p₀ : (G.obj K₁ ⊗ F.obj X₁) ⊗ G.obj K₂ ⊗ F.obj X₂ ⟶ G.obj K₃ ⊗ F.obj X₃) :
    ∃ p : X₁ ⊗ X₂ ⟶ X₃, exteriorMul G F c p = p₀ := by
  obtain ⟨p, hp⟩ := (F ⋙ tensorLeft (G.obj K₃)).map_surjective
    (inv (exteriorMul G F c (𝟙 (X₁ ⊗ X₂))) ≫ p₀)
  exact ⟨p, (exteriorMul_eq_comp G F c p).trans
    ((congrArg (_ ≫ ·) hp).trans (IsIso.hom_inv_id_assoc _ _))⟩

end MainEquivalence
