import Canon.Lemmas.MainEquivalence.Reducible.VectorSteps

/-!
# Products of vectors, after monoidal functors

A vector with values in `O` and one with values in `O'` have a product with values in `O ⊗ O'`.  In
a square of monoidal functors the value of the product is the product of the values.  So functions
multiply as the vectors do.

## Main results

* `MainEquivalence.value_tensorHom`: values of products.
* `MainEquivalence.comp_whiskerRight_eq`: multiplication by the value of a vector.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

variable {𝒲 𝒵 𝒴 𝒳 : Type*} [Category* 𝒲] [MonoidalCategory 𝒲] [Category* 𝒵] [MonoidalCategory 𝒵]
  [Category* 𝒴] [MonoidalCategory 𝒴] [Category* 𝒳] [MonoidalCategory 𝒳]
  {F : 𝒲 ⥤ 𝒵} {A : 𝒵 ⥤ 𝒳} {B : 𝒲 ⥤ 𝒴} {G : 𝒴 ⥤ 𝒳} [F.Monoidal] [A.Monoidal] [B.Monoidal]
  [G.Monoidal] (e : F ⋙ A ≅ B ⋙ G) [NatTrans.IsMonoidal e.hom]

/-- The value of a product of vectors is the product of their values. -/
theorem value_tensorHom {O O' : 𝒲} (κ : 𝟙_ _ ⟶ F.obj O) (κ' : 𝟙_ _ ⟶ F.obj O') :
    ε A ≫ A.map ((λ_ _).inv ≫ (κ ⊗ₘ κ') ≫ μ F O O') ≫ e.hom.app _ =
      (λ_ _).inv ≫ ((ε A ≫ A.map κ ≫ e.hom.app O) ⊗ₘ (ε A ≫ A.map κ' ≫ e.hom.app O')) ≫
        μ G _ _ ≫ G.map (μ B O O') := by
  have h := NatTrans.IsMonoidal.tensor (τ := e.hom) O O'
  rw [comp_μ, comp_μ, Category.assoc] at h
  have h₁ : ε A ≫ A.map (λ_ (𝟙_ 𝒵)).inv = (λ_ _).inv ≫ (ε A ⊗ₘ ε A) ≫ μ A _ _ := by
    rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, left_unitality_inv]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, ← μ_natural_assoc, h]
  simp only [tensorHom_comp_tensorHom_assoc]

/-- **Functions and products of vectors.**  Let `u : M ⟶ M ⊗ B O` be multiplication by the value of
`κ` on functions.  It takes the value of `κ'` to that of the product of `κ` and `κ'`. -/
theorem comp_whiskerRight_eq {M : 𝒴} {α : G.obj M ⟶ 𝟙_ 𝒳}
    (hα : ∀ E N, Function.Injective fun φ : N ⟶ M ⊗ E =>
      G.map φ ≫ δ G M E ≫ α ▷ _ ≫ (λ_ _).hom) {O O' O'' : 𝒲} {κ : 𝟙_ _ ⟶ F.obj O}
    {κ' : 𝟙_ _ ⟶ F.obj O'} {κ'' : 𝟙_ _ ⟶ F.obj O''} {m : O ⊗ O' ⟶ O''}
    (hm : κ'' = ((λ_ _).inv ≫ (κ ⊗ₘ κ') ≫ μ F O O') ≫ F.map m) {u : M ⟶ M ⊗ B.obj O}
    (hu : G.map u ≫ δ G M _ ≫ α ▷ _ ≫ (λ_ _).hom = α ≫ ε A ≫ A.map κ ≫ e.hom.app O)
    {j' : 𝟙_ _ ⟶ M ⊗ B.obj O'} {j'' : 𝟙_ _ ⟶ M ⊗ B.obj O''}
    (hj' : G.map j' ≫ δ G M _ ≫ α ▷ _ ≫ (λ_ _).hom = η G ≫ ε A ≫ A.map κ' ≫ e.hom.app O')
    (hj'' : G.map j'' ≫ δ G M _ ≫ α ▷ _ ≫ (λ_ _).hom = η G ≫ ε A ≫ A.map κ'' ≫ e.hom.app O'') :
    j' ≫ u ▷ _ ≫ (α_ _ _ _).hom ≫ M ◁ (μ B O O' ≫ B.map m) = j'' := by
  refine hα _ _ ?_
  have h₁ := map_comp_whiskerRight_counit G hu (μ B O O' ≫ B.map m)
  have h₂ : A.map (F.map m) ≫ e.hom.app O'' = e.hom.app _ ≫ G.map (B.map m) := e.hom.naturality m
  have h₃ := congr($(value_tensorHom e κ κ') ≫ G.map (B.map m))
  simp only [Category.assoc] at h₃
  rw [← h₂, ← A.map_comp_assoc, ← hm] at h₃
  dsimp only
  rw [G.map_comp j', Category.assoc, h₁, hj'', h₃]
  simp only [Category.assoc]
  rw [reassoc_of% hj', tensorHom_def', Functor.map_comp, Category.assoc,
    ← leftUnitor_inv_naturality_assoc]
  simp only [Category.assoc, Functor.comp_obj]

end MainEquivalence
