import Canon.Lemmas.MainEquivalence.Reducible.ExteriorSteps

/-!
# Vectors with values in direct images of exterior products

Let `F` and `G` be monoidal functors with values in one category, and `P` a right adjoint of `F`
with the projection formula.  Vectors with values in `M ⊗ G K ⊗ F X` are vectors with values in the
multiple of the direct image `P (M ⊗ G K)` by `X`.

## Main definitions and results

* `MainEquivalence.imageVector`: these vectors.
* `MainEquivalence.imageVector_comp_imageStep`: multiplication by `u`.
* `MainEquivalence.imageVector_exteriorIso_step`: multiplication by `u` on values of exterior
  products.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal ProperPushforward

noncomputable section

namespace MainEquivalence

section Exterior

variable {C D T : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* T] (G : T ⥤ C) {F : D ⥤ C} [F.Monoidal] {P : C ⥤ D} (adj : F ⊣ P)
  [∀ Y X, IsIso (adj.projectionMapRight Y X)] {M : C}

/-- A vector with values in `M ⊗ G K ⊗ F X`, as a vector with values in a multiple of the direct
image of `M ⊗ G K`. -/
def imageVector {K : T} {X : D} (j : 𝟙_ C ⟶ M ⊗ G.obj K ⊗ F.obj X) :
    𝟙_ D ⟶ P.obj (M ⊗ G.obj K) ⊗ X :=
  adj.homEquiv _ _ (η F ≫ j) ≫ inv (productMap G adj M K X)

theorem imageVector_comp_productMap {K : T} {X : D} (j : 𝟙_ C ⟶ M ⊗ G.obj K ⊗ F.obj X) :
    imageVector G adj j ≫ productMap G adj M K X = adj.homEquiv _ _ (η F ≫ j) := by
  simp [imageVector]

variable [BraidedCategory C] [MonoidalCategory T] [G.Monoidal]

/-- **Multiplication by `u`** on these vectors. -/
theorem imageVector_comp_imageStep {χ K K' : T} {v : D} (u : M ⟶ M ⊗ G.obj χ ⊗ F.obj v)
    (c : χ ⊗ K ⟶ K') {X X' : D} (π : v ⊗ X ⟶ X') (j : 𝟙_ C ⟶ M ⊗ G.obj K ⊗ F.obj X) :
    imageVector G adj j ≫ imageStep G u c adj ▷ X ≫ (α_ _ _ _).hom ≫ _ ◁ π =
      imageVector G adj (j ≫ u ▷ _ ≫ (α_ _ _ _).hom ≫ M ◁ exteriorMul G F c π) := by
  rw [← cancel_mono (productMap G adj M K' X'), imageVector_comp_productMap, Category.assoc,
    imageStep_comp, ← Category.assoc, imageVector_comp_productMap, ← adj.homEquiv_naturality_right,
    Category.assoc]

end Exterior

variable {A C D T D' T' : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  [Category* C] [MonoidalCategory C] [BraidedCategory C] [Category* D] [MonoidalCategory D]
  [Category* T] [MonoidalCategory T] [Category* D'] [MonoidalCategory D'] [Category* T']
  [MonoidalCategory T'] {E : A ⥤ C} [E.Braided] {F : D ⥤ C} [F.Monoidal] {G : T ⥤ C} [G.Monoidal]
  {F' : D' ⥤ A} [F'.Monoidal] {G' : T' ⥤ A} [G'.Monoidal] {d : D' ⥤ D} [d.Monoidal] {t : T' ⥤ T}
  [t.Monoidal] (ω : F' ⋙ E ≅ d ⋙ F) [NatTrans.IsMonoidal ω.hom] (θ : G' ⋙ E ≅ t ⋙ G)
  [NatTrans.IsMonoidal θ.hom] {P : C ⥤ D} (adj : F ⊣ P)
  [∀ Y X, IsIso (adj.projectionMapRight Y X)] {M : C}

/-- **Multiplication by `u` on values of exterior products**, read in the direct images. -/
theorem imageVector_exteriorIso_step {K K₁ K₃ : T'} {p : K₁ ⊗ K ⟶ K₃} {X X₁ X₃ : D'}
    {π : X₁ ⊗ X ⟶ X₃} {u : M ⟶ M ⊗ E.obj (G'.obj K₁ ⊗ F'.obj X₁)}
    {j : 𝟙_ C ⟶ M ⊗ E.obj (G'.obj K ⊗ F'.obj X)} {j' : 𝟙_ C ⟶ M ⊗ E.obj (G'.obj K₃ ⊗ F'.obj X₃)}
    (h : j ≫ u ▷ _ ≫ (α_ _ _ _).hom ≫ M ◁ (μ E _ _ ≫ E.map (exteriorMul G' F' p π)) = j') :
    imageVector G adj (j ≫ M ◁ (exteriorIso ω θ K X).hom) ≫
        imageStep G (u ≫ M ◁ (exteriorIso ω θ K₁ X₁).hom) (μ t _ _ ≫ t.map p) adj ▷ _ ≫
          (α_ _ _ _).hom ≫ _ ◁ (μ d X₁ X ≫ d.map π) =
      imageVector G adj (j' ≫ M ◁ (exteriorIso ω θ K₃ X₃).hom) := by
  rw [imageVector_comp_imageStep]
  congr 1
  have h' {B₁ B₂ : C} (e₁ : E.obj (G'.obj K₁ ⊗ F'.obj X₁) ⟶ B₁)
      (e₂ : E.obj (G'.obj K ⊗ F'.obj X) ⟶ B₂) : M ◁ e₂ ≫ (u ≫ M ◁ e₁) ▷ B₂ ≫ (α_ _ _ _).hom =
        u ▷ _ ≫ (α_ _ _ _).hom ≫ M ◁ (e₁ ⊗ₘ e₂) := by
    rw [tensorHom_def', comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
    monoidal
  rw [Category.assoc, reassoc_of% h', ← MonoidalCategory.whiskerLeft_comp, ← μ_comp_exteriorIso,
    MonoidalCategory.whiskerLeft_comp, reassoc_of% h]

end MainEquivalence

end
