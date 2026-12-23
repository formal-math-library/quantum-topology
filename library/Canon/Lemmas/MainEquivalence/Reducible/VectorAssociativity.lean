import Canon.Lemmas.MainEquivalence.Reducible.ExteriorVectors

/-!
# Products of vectors, associativity and naturality

Vectors with values in the images of a monoidal functor have products, which are associative.  The
vectors with values in direct images of exterior products are natural in the second factor.

## Main results

* `MainEquivalence.vector_associativity`: products of three vectors.
* `MainEquivalence.imageVector_comp_whiskerLeft`, `exteriorIso_naturality`: naturality.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

section Vectors

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  (P : C ⥤ D) [P.Monoidal]

/-- Products of vectors are associative. -/
theorem vector_associativity {A₁ A₂ A₃ B B' E : C} {κ₁ : 𝟙_ D ⟶ P.obj A₁} {κ₂ : 𝟙_ D ⟶ P.obj A₂}
    {κ₃ : 𝟙_ D ⟶ P.obj A₃} {m₁ : A₁ ⊗ A₂ ⟶ B} {m₂ : A₂ ⊗ A₃ ⟶ B'} {m₃ : B ⊗ A₃ ⟶ E}
    {m₄ : A₁ ⊗ B' ⟶ E} (h : m₁ ▷ A₃ ≫ m₃ = (α_ _ _ _).hom ≫ A₁ ◁ m₂ ≫ m₄) :
    ((λ_ _).inv ≫ ((((λ_ _).inv ≫ (κ₁ ⊗ₘ κ₂) ≫ μ P _ _) ≫ P.map m₁) ⊗ₘ κ₃) ≫ μ P _ _) ≫ P.map m₃ =
      ((λ_ _).inv ≫ (κ₁ ⊗ₘ (((λ_ _).inv ≫ (κ₂ ⊗ₘ κ₃) ≫ μ P _ _) ≫ P.map m₂)) ≫ μ P _ _) ≫
        P.map m₄ := by
  have h₁ : μ P A₁ A₂ ▷ P.obj A₃ ≫ μ P (A₁ ⊗ A₂) A₃ ≫ P.map (m₁ ▷ A₃ ≫ m₃) =
      (α_ _ _ _).hom ≫ P.obj A₁ ◁ μ P A₂ A₃ ≫ μ P _ _ ≫ P.map (A₁ ◁ m₂ ≫ m₄) := by
    rw [h, P.map_comp, Functor.LaxMonoidal.associativity_assoc]
  have k₁ {A A' E E' : D} (f : A ⟶ A') (f' : A' ⟶ E) {B'' : D} (g : E' ⟶ B'') :
      ((f ≫ f') ⊗ₘ g) = f ▷ _ ≫ (f' ⊗ₘ g) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have k₂ {A A' E E' B'' : D} (g : E' ⟶ B'') (f : A ⟶ A') (f' : A' ⟶ E) :
      (g ⊗ₘ (f ≫ f')) = _ ◁ f ≫ (g ⊗ₘ f') := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have k₃ {A A' E E' B'' : D} (f : A ⟶ A') (f' : A' ⟶ E) (g : E' ⟶ B'') :
      ((f ≫ f') ⊗ₘ g) = (f ⊗ₘ g) ≫ f' ▷ _ := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have k₄ {A A' E E' B'' : D} (g : E' ⟶ B'') (f : A ⟶ A') (f' : A' ⟶ E) :
      (g ⊗ₘ (f ≫ f')) = (g ⊗ₘ f) ≫ _ ◁ f' := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h₃ : (λ_ (𝟙_ D)).inv ▷ 𝟙_ D ≫ (α_ _ _ _).hom = 𝟙_ D ◁ (λ_ (𝟙_ D)).inv := by monoidal
  rw [k₃, k₄]
  simp only [Category.assoc]
  rw [μ_natural_left_assoc, μ_natural_right_assoc, ← P.map_comp, ← P.map_comp, k₁, k₂, k₃, k₄]
  simp only [Category.assoc]
  rw [h₁, associator_naturality_assoc, reassoc_of% h₃]

end Vectors

section Exterior

variable {C D T : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* T] (G : T ⥤ C) {F : D ⥤ C} [F.Monoidal] {P : C ⥤ D} (adj : F ⊣ P)
  [∀ Y X, IsIso (adj.projectionMapRight Y X)] {M : C}

/-- Vectors with values in direct images are natural. -/
theorem imageVector_comp_whiskerLeft {K : T} {X Y : D} (j : 𝟙_ C ⟶ M ⊗ G.obj K ⊗ F.obj X)
    (φ : X ⟶ Y) : imageVector G adj j ≫ _ ◁ φ = imageVector G adj (j ≫ M ◁ _ ◁ F.map φ) := by
  rw [← cancel_mono (productMap G adj M K Y), imageVector_comp_productMap, Category.assoc,
    productMap, reassoc_of% ProperPushforward.projectionMapRight_naturality_right adj _ φ,
    ← P.map_comp, associator_naturality_right, P.map_comp]
  have h := imageVector_comp_productMap G adj j
  rw [productMap] at h
  rw [reassoc_of% h, ← adj.homEquiv_naturality_right, Category.assoc]

end Exterior

section Values

variable {A C D T D' T' : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  [Category* C] [MonoidalCategory C] [BraidedCategory C] [Category* D] [Category* T] [Category* D']
  [Category* T'] {E : A ⥤ C} [E.Braided]
  {F : D ⥤ C} {G : T ⥤ C} {F' : D' ⥤ A} {G' : T' ⥤ A} {d : D' ⥤ D} {t : T' ⥤ T}
  (ω : F' ⋙ E ≅ d ⋙ F) (θ : G' ⋙ E ≅ t ⋙ G)

/-- Values of exterior products are natural. -/
theorem exteriorIso_naturality (K : T') {X Y : D'} (φ : X ⟶ Y) :
    E.map (_ ◁ F'.map φ) ≫ (exteriorIso ω θ K Y).hom =
      (exteriorIso ω θ K X).hom ≫ _ ◁ F.map (d.map φ) := by
  have h : E.map (F'.map φ) ≫ ω.hom.app Y = ω.hom.app X ≫ F.map (d.map φ) := ω.hom.naturality φ
  simp only [exteriorIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom,
    Iso.app_hom, Category.assoc]
  rw [← δ_natural_right_assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, h, Category.id_comp, Category.comp_id]

end Values

section Multiples

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  (v : C ⥤ D) [v.Monoidal]

/-- Products with a fixed factor, after a monoidal functor. -/
theorem δ_comp_μ_map_whiskerRight {A B E W : C} (p : A ⊗ B ⟶ E) :
    _ ◁ δ v B W ≫ (α_ _ _ _).inv ≫ (μ v A B ≫ v.map p) ▷ _ =
      (μ v A (B ⊗ W) ≫ v.map ((α_ _ _ _).inv ≫ p ▷ W)) ≫ δ v E W := by
  rw [v.map_comp, Category.assoc, Category.assoc, ← δ_natural_left,
    Functor.Monoidal.map_associator_inv]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight]

end Multiples

end MainEquivalence

end
