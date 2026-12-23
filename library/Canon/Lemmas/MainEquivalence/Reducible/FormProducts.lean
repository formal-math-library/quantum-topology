import Canon.Lemmas.MainEquivalence.Reducible.ExteriorForms

/-!
# Forms on exterior products

Let forms be given on images of exterior products, and let them be compatible with the products.
The same holds for the forms on the products of the images.

## Main results

* `MainEquivalence.exteriorMul_comp_form`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

variable {C D T W : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Category* D]
  [MonoidalCategory D] [Category* T] [MonoidalCategory T] [Category* W] [MonoidalCategory W]
  [BraidedCategory W] {J : C ⥤ W} [J.Braided] {F : D ⥤ C} [F.Monoidal] {G : T ⥤ C} [G.Monoidal]
  {q : D ⥤ W} [q.Monoidal] {r : T ⥤ W} [r.Monoidal]

/-- **Products of forms on exterior products.** -/
theorem exteriorMul_comp_form (θ : r ≅ G ⋙ J) [NatTrans.IsMonoidal θ.hom] (ω : q ≅ F ⋙ J)
    [NatTrans.IsMonoidal ω.hom] {K₁ K₂ K₃ : T} {c : K₁ ⊗ K₂ ⟶ K₃} {X₁ X₂ X₃ : D}
    {π : X₁ ⊗ X₂ ⟶ X₃} {e₁ : J.obj (G.obj K₁ ⊗ F.obj X₁) ⟶ 𝟙_ W}
    {e₂ : J.obj (G.obj K₂ ⊗ F.obj X₂) ⟶ 𝟙_ W} {e₃ : J.obj (G.obj K₃ ⊗ F.obj X₃) ⟶ 𝟙_ W}
    (h : J.map (exteriorMul G F c π) ≫ e₃ = δ J _ _ ≫ (e₁ ⊗ₘ e₂) ≫ (λ_ _).hom) :
    exteriorMul r q c π ≫ (boxIso θ.symm ω.symm K₃ X₃).inv ≫ e₃ =
      ((boxIso θ.symm ω.symm K₁ X₁).inv ≫ e₁ ⊗ₘ (boxIso θ.symm ω.symm K₂ X₂).inv ≫ e₂) ≫
        (λ_ _).hom := by
  have : NatTrans.IsMonoidal θ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal θ.inv)
  have : NatTrans.IsMonoidal ω.symm.hom := inferInstanceAs (NatTrans.IsMonoidal ω.inv)
  have h₁ := map_exteriorMul_comp_boxIso θ.symm ω.symm c π
  let b := boxIso θ.symm ω.symm K₁ X₁ ⊗ᵢ boxIso θ.symm ω.symm K₂ X₂
  have h₂ : exteriorMul r q c π ≫ (boxIso θ.symm ω.symm K₃ X₃).inv =
      b.inv ≫ μ J _ _ ≫ J.map (exteriorMul G F c π) := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, h₁, Functor.Monoidal.μ_δ_assoc]
    exact (b.inv_hom_id_assoc _).symm
  rw [reassoc_of% h₂, h, Functor.Monoidal.μ_δ_assoc]
  exact tensorHom_comp_tensorHom_assoc _ _ _ _ _

end MainEquivalence
