import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Multiplication by a vector, after monoidal functors

Let `κ : 𝟙 ⟶ B` be a vector.  Then `A ⟶ B ⊗ A ⟶ A'` is multiplication by `κ`, followed by a map `m`.
These are the lemmas that compare such maps for functions along a map and for values at a point.

## Main results

* `MainEquivalence.map_comp_whiskerRight_counit`: multiplication by `κ` on functions.
* `MainEquivalence.vector_comp_evaluation`: multiplication by the value of `κ`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

/-- Let `u : M ⟶ M ⊗ B` be multiplication by `κ` on functions.  Then it is so on their multiples. -/
theorem map_comp_whiskerRight_counit {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {M B A A' : C} {α : F.obj M ⟶ 𝟙_ D}
    {u : M ⟶ M ⊗ B} {κ : 𝟙_ D ⟶ F.obj B}
    (hu : F.map u ≫ δ F M B ≫ α ▷ _ ≫ (λ_ _).hom = α ≫ κ) (m : B ⊗ A ⟶ A') :
    F.map (u ▷ A ≫ (α_ _ _ _).hom ≫ M ◁ m) ≫ δ F M A' ≫ α ▷ _ ≫ (λ_ _).hom =
      (δ F M A ≫ α ▷ _ ≫ (λ_ _).hom) ≫ (λ_ _).inv ≫ κ ▷ _ ≫ μ F B A ≫ F.map m := by
  have h := congr(δ F M A ≫ $hu ▷ F.obj A ≫ μ F B A ≫ F.map m)
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_whiskerLeft, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    comp_whiskerRight, Iso.hom_inv_id_assoc] at h ⊢
  rw [← h, whisker_exchange_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    leftUnitor_naturality_assoc, ← associator_naturality_left_assoc, leftUnitor_tensor_hom]
  simp

variable {𝒲 𝒵 𝒴 𝒳 : Type*} [Category* 𝒲] [MonoidalCategory 𝒲] [Category* 𝒵] [MonoidalCategory 𝒵]
  [Category* 𝒴] [MonoidalCategory 𝒴] [Category* 𝒳] [MonoidalCategory 𝒳]
  {F : 𝒲 ⥤ 𝒵} {A : 𝒵 ⥤ 𝒳} {B : 𝒲 ⥤ 𝒴} {G : 𝒴 ⥤ 𝒳} [F.Monoidal] [A.Monoidal] [B.Monoidal]
  [G.Monoidal]

/-- In a square of monoidal functors, multiplication by the value of `κ` is the value of
multiplication by `κ`. -/
theorem vector_comp_evaluation (e : F ⋙ A ≅ B ⋙ G) [NatTrans.IsMonoidal e.hom] {O O' O'' : 𝒲}
    (κ : 𝟙_ _ ⟶ F.obj O) (p : O ⊗ O' ⟶ O'') :
    ((λ_ _).inv ≫ (ε A ≫ A.map κ ≫ e.hom.app O) ▷ _ ≫ μ G (B.obj O) (B.obj O') ≫
        G.map (μ B O O' ≫ B.map p)) ≫ e.inv.app O'' =
      e.inv.app O' ≫ A.map ((λ_ _).inv ≫ κ ▷ F.obj O' ≫ μ F O O' ≫ F.map p) := by
  have h₁ : μ G (B.obj O) (B.obj O') ≫ G.map (μ B O O') ≫ e.inv.app (O ⊗ O') =
      (e.inv.app O ⊗ₘ e.inv.app O') ≫ μ A (F.obj O) (F.obj O') ≫ A.map (μ F O O') := by
    have h := NatTrans.IsMonoidal.tensor (τ := e.hom) O O'
    rw [comp_μ, comp_μ, Category.assoc] at h
    have h' := congr((e.inv.app O ⊗ₘ e.inv.app O') ≫ $h ≫ e.inv.app (O ⊗ O'))
    simp only [Category.assoc, Iso.hom_inv_id_app, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id_app] at h'
    simpa using h'.symm
  have h₂ : G.map (B.map p) ≫ e.inv.app O'' = e.inv.app (O ⊗ O') ≫ A.map (F.map p) :=
    e.inv.naturality p
  have h₃ : e.hom.app O ▷ G.obj (B.obj O') ≫ e.inv.app O ▷ G.obj (B.obj O') = 𝟙 _ :=
    (comp_whiskerRight _ _ _).symm.trans
      ((congrArg (· ▷ _) (e.hom_inv_id_app O)).trans (id_whiskerRight _ _))
  have h₄ : A.map (λ_ (F.obj O')).inv ≫ δ A (𝟙_ 𝒵) (F.obj O') =
      (λ_ (A.obj (F.obj O'))).inv ≫ ε A ▷ A.obj (F.obj O') := by
    rw [← left_unitality_inv]
    simp
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Category.assoc,
    comp_whiskerRight]
  dsimp only [Functor.comp_obj]
  rw [h₂, reassoc_of% h₁, reassoc_of% h₄, tensorHom_def, Category.assoc, reassoc_of% h₃,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

end MainEquivalence
