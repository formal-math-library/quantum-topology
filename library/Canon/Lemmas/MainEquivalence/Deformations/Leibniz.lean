import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Maps with coefficients and tensor products

A map `M ⟶ M' ⊗ L` is a map from `M` to `M'` with coefficients in `L`.  In a braided category such
a map on one factor of a tensor product, together with a map without coefficients on the other one,
gives a map with coefficients of the tensor products.  The sum of the two maps of this kind is the
Leibniz rule.

## Main definitions and results

* `SatakeTheory.MainEquivalence.leibnizLeft`, `SatakeTheory.MainEquivalence.leibnizRight`: the maps with
  coefficients on one of the factors.
* `SatakeTheory.MainEquivalence.leibniz`: the Leibniz rule.
* `SatakeTheory.MainEquivalence.map_leibnizLeft`, `SatakeTheory.MainEquivalence.map_leibnizRight`:
  braided functors keep them.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {L M M' N N' : C}

/-- A map with coefficients on the first factor of a tensor product. -/
def leibnizLeft (x : M ⟶ M' ⊗ L) (g : N ⟶ N') : M ⊗ N ⟶ (M' ⊗ N') ⊗ L :=
  (x ⊗ₘ (g ≫ (ρ_ N').inv)) ≫ tensorμ M' L N' (𝟙_ C) ≫ (M' ⊗ N') ◁ (ρ_ L).hom

/-- A map with coefficients on the second factor of a tensor product. -/
def leibnizRight (f : M ⟶ M') (y : N ⟶ N' ⊗ L) : M ⊗ N ⟶ (M' ⊗ N') ⊗ L :=
  ((f ≫ (ρ_ M').inv) ⊗ₘ y) ≫ tensorμ M' (𝟙_ C) N' L ≫ (M' ⊗ N') ◁ (λ_ L).hom

/-- A change of coefficients. -/
theorem leibnizLeft_comp_whiskerLeft {L' : C} (x : M ⟶ M' ⊗ L) (g : N ⟶ N') (a : L ⟶ L') :
    leibnizLeft x g ≫ (M' ⊗ N') ◁ a = leibnizLeft (x ≫ M' ◁ a) g := by
  have h : tensorμ M' L N' (𝟙_ C) ≫ (M' ⊗ N') ◁ (a ▷ 𝟙_ C) =
      (M' ◁ a ⊗ₘ 𝟙 _) ≫ tensorμ M' L' N' (𝟙_ C) := by
    have h := tensorμ_natural (𝟙 M') a (𝟙 N') (𝟙 (𝟙_ C))
    simp only [id_tensorHom_id] at h
    simp only [id_tensorHom, tensorHom_id] at h ⊢
    exact h.symm
  simp only [leibnizLeft, assoc, ← MonoidalCategory.whiskerLeft_comp, ← rightUnitor_naturality]
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% h, tensorHom_comp_tensorHom_assoc, comp_id]

/-- A change of coefficients. -/
theorem leibnizRight_comp_whiskerLeft {L' : C} (f : M ⟶ M') (y : N ⟶ N' ⊗ L) (a : L ⟶ L') :
    leibnizRight f y ≫ (M' ⊗ N') ◁ a = leibnizRight f (y ≫ N' ◁ a) := by
  have h : tensorμ M' (𝟙_ C) N' L ≫ (M' ⊗ N') ◁ (𝟙_ C ◁ a) =
      (𝟙 _ ⊗ₘ N' ◁ a) ≫ tensorμ M' (𝟙_ C) N' L' := by
    have h := tensorμ_natural (𝟙 M') (𝟙 (𝟙_ C)) (𝟙 N') a
    simp only [id_tensorHom_id] at h
    simp only [id_tensorHom] at h ⊢
    exact h.symm
  simp only [leibnizRight, assoc, ← MonoidalCategory.whiskerLeft_comp, ← leftUnitor_naturality]
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% h, tensorHom_comp_tensorHom_assoc, comp_id]

variable {M'' N'' : C}

/-- Maps without coefficients after a map on the first factor. -/
theorem leibnizLeft_comp_tensorHom (x : M ⟶ M' ⊗ L) (g : N ⟶ N') (f' : M' ⟶ M'') (g' : N' ⟶ N'') :
    leibnizLeft x g ≫ (f' ⊗ₘ g') ▷ L = leibnizLeft (x ≫ f' ▷ L) (g ≫ g') := by
  have h : tensorμ M' L N' (𝟙_ C) ≫ (f' ⊗ₘ g') ▷ (L ⊗ 𝟙_ C) =
      (f' ▷ L ⊗ₘ g' ▷ 𝟙_ C) ≫ tensorμ M'' L N'' (𝟙_ C) := by
    have h := tensorμ_natural f' (𝟙 L) g' (𝟙 (𝟙_ C))
    simp only [id_tensorHom_id] at h
    simp only [tensorHom_id] at h ⊢
    exact h.symm
  simp only [leibnizLeft, assoc]
  rw [whisker_exchange, reassoc_of% h, tensorHom_comp_tensorHom_assoc, assoc,
    rightUnitor_inv_naturality]

/-- Maps without coefficients after a map on the second factor. -/
theorem leibnizRight_comp_tensorHom (f : M ⟶ M') (y : N ⟶ N' ⊗ L) (f' : M' ⟶ M'')
    (g' : N' ⟶ N'') :
    leibnizRight f y ≫ (f' ⊗ₘ g') ▷ L = leibnizRight (f ≫ f') (y ≫ g' ▷ L) := by
  have h : tensorμ M' (𝟙_ C) N' L ≫ (f' ⊗ₘ g') ▷ (𝟙_ C ⊗ L) =
      (f' ▷ 𝟙_ C ⊗ₘ g' ▷ L) ≫ tensorμ M'' (𝟙_ C) N'' L := by
    have h := tensorμ_natural f' (𝟙 (𝟙_ C)) g' (𝟙 L)
    simp only [id_tensorHom_id] at h
    simp only [tensorHom_id] at h ⊢
    exact h.symm
  simp only [leibnizRight, assoc]
  rw [whisker_exchange, reassoc_of% h, tensorHom_comp_tensorHom_assoc, assoc,
    rightUnitor_inv_naturality]

variable [Preadditive C]

/-- The **Leibniz rule** for maps with coefficients. -/
def leibniz (f : M ⟶ M') (x : M ⟶ M' ⊗ L) (g : N ⟶ N') (y : N ⟶ N' ⊗ L) :
    M ⊗ N ⟶ (M' ⊗ N') ⊗ L :=
  leibnizLeft x g + leibnizRight f y

/-- Maps without coefficients after the Leibniz rule. -/
theorem leibniz_comp_tensorHom (f : M ⟶ M') (x : M ⟶ M' ⊗ L) (g : N ⟶ N') (y : N ⟶ N' ⊗ L)
    (f' : M' ⟶ M'') (g' : N' ⟶ N'') :
    leibniz f x g y ≫ (f' ⊗ₘ g') ▷ L = leibniz (f ≫ f') (x ≫ f' ▷ L) (g ≫ g') (y ≫ g' ▷ L) := by
  rw [leibniz, Preadditive.add_comp, leibnizLeft_comp_tensorHom, leibnizRight_comp_tensorHom,
    leibniz]

end

variable {A C : Type*} [Category* A] [Category* C] [MonoidalCategory A] [MonoidalCategory C]
  [BraidedCategory A] [BraidedCategory C] (W : A ⥤ C) [W.Braided]

/-- Braided functors keep the maps with coefficients on the first factor. -/
theorem map_leibnizLeft {V V₁ M M₁ E : A} (h : V ⟶ V₁ ⊗ E) (g : M ⟶ M₁) :
    W.map (leibnizLeft h g) ≫ δ W (V₁ ⊗ M₁) E =
      δ W V M ≫ leibnizLeft (W.map h ≫ δ W V₁ E) (W.map g) ≫ μ W V₁ M₁ ▷ W.obj E := by
  have h₁ : μ W (V₁ ⊗ E) (M₁ ⊗ 𝟙_ A) ≫ W.map (tensorμ V₁ E M₁ (𝟙_ A)) =
      (δ W V₁ E ⊗ₘ δ W M₁ (𝟙_ A)) ≫ tensorμ (W.obj V₁) (W.obj E) (W.obj M₁) (W.obj (𝟙_ A)) ≫
          (μ W V₁ M₁ ⊗ₘ μ W E (𝟙_ A)) ≫ μ W _ _ := by
    rw [tensorμ_comp_μ_tensorHom_μ_comp_μ, tensorHom_comp_tensorHom_assoc,
      Functor.Monoidal.δ_μ, Functor.Monoidal.δ_μ, id_tensorHom_id, id_comp]
  have h₂ : μ W (V₁ ⊗ M₁) (E ⊗ 𝟙_ A) ≫ W.map ((V₁ ⊗ M₁) ◁ (ρ_ E).hom) ≫ δ W (V₁ ⊗ M₁) E =
      W.obj (V₁ ⊗ M₁) ◁ W.map (ρ_ E).hom := by
    rw [← δ_natural_right, Functor.Monoidal.μ_δ_assoc]
  have h₃ : W.map (ρ_ M₁).inv ≫ δ W M₁ (𝟙_ A) = (ρ_ _).inv ≫ W.obj M₁ ◁ ε W := by
    rw [Functor.Monoidal.map_rightUnitor_inv, assoc, assoc, Functor.Monoidal.μ_δ, comp_id]
  have h₄ : (𝟙 (W.obj V₁ ⊗ W.obj E) ⊗ₘ W.obj M₁ ◁ ε W) ≫
      tensorμ (W.obj V₁) (W.obj E) (W.obj M₁) (W.obj (𝟙_ A)) =
        tensorμ (W.obj V₁) (W.obj E) (W.obj M₁) (𝟙_ C) ≫ _ ◁ (W.obj E ◁ ε W) := by
    have h := tensorμ_natural (𝟙 (W.obj V₁)) (𝟙 (W.obj E)) (𝟙 (W.obj M₁)) (ε W)
    simp only [id_tensorHom_id] at h
    simp only [id_tensorHom] at h ⊢
    exact h
  have h₅ : W.obj E ◁ ε W ≫ μ W E (𝟙_ A) ≫ W.map (ρ_ E).hom = (ρ_ _).hom := by simp
  have h₆ : (W.map h ≫ δ W V₁ E ⊗ₘ W.map g ≫ (ρ_ _).inv ≫ W.obj M₁ ◁ ε W) =
      (W.map h ≫ δ W V₁ E ⊗ₘ W.map g ≫ (ρ_ _).inv) ≫ (𝟙 _ ⊗ₘ W.obj M₁ ◁ ε W) := by
    rw [tensorHom_comp_tensorHom, comp_id, assoc]
  rw [← cancel_epi (μ W V M), leibnizLeft, Functor.map_comp, Functor.map_comp, assoc, assoc,
    ← μ_natural_assoc, reassoc_of% h₁, h₂, Functor.Monoidal.μ_δ_assoc, leibnizLeft]
  simp only [Functor.map_comp, assoc, tensorHom_comp_tensorHom_assoc, h₃]
  rw [h₆, assoc, reassoc_of% h₄, tensorHom_def' (μ W V₁ M₁), assoc,
    ← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, assoc, h₅]

/-- Braided functors keep the maps with coefficients on the second factor. -/
theorem map_leibnizRight {V V₁ M M₁ E : A} (f : V ⟶ V₁) (h : M ⟶ M₁ ⊗ E) :
    W.map (leibnizRight f h) ≫ δ W (V₁ ⊗ M₁) E =
      δ W V M ≫ leibnizRight (W.map f) (W.map h ≫ δ W M₁ E) ≫ μ W V₁ M₁ ▷ W.obj E := by
  have h₁ : μ W (V₁ ⊗ 𝟙_ A) (M₁ ⊗ E) ≫ W.map (tensorμ V₁ (𝟙_ A) M₁ E) =
      (δ W V₁ (𝟙_ A) ⊗ₘ δ W M₁ E) ≫ tensorμ (W.obj V₁) (W.obj (𝟙_ A)) (W.obj M₁) (W.obj E) ≫
          (μ W V₁ M₁ ⊗ₘ μ W (𝟙_ A) E) ≫ μ W _ _ := by
    rw [tensorμ_comp_μ_tensorHom_μ_comp_μ, tensorHom_comp_tensorHom_assoc,
      Functor.Monoidal.δ_μ, Functor.Monoidal.δ_μ, id_tensorHom_id, id_comp]
  have h₂ : μ W (V₁ ⊗ M₁) (𝟙_ A ⊗ E) ≫ W.map ((V₁ ⊗ M₁) ◁ (λ_ E).hom) ≫ δ W (V₁ ⊗ M₁) E =
      W.obj (V₁ ⊗ M₁) ◁ W.map (λ_ E).hom := by
    rw [← δ_natural_right, Functor.Monoidal.μ_δ_assoc]
  have h₃ : W.map (ρ_ V₁).inv ≫ δ W V₁ (𝟙_ A) = (ρ_ _).inv ≫ W.obj V₁ ◁ ε W := by
    rw [Functor.Monoidal.map_rightUnitor_inv, assoc, assoc, Functor.Monoidal.μ_δ, comp_id]
  have h₄ : (W.obj V₁ ◁ ε W ⊗ₘ 𝟙 (W.obj M₁ ⊗ W.obj E)) ≫
      tensorμ (W.obj V₁) (W.obj (𝟙_ A)) (W.obj M₁) (W.obj E) =
        tensorμ (W.obj V₁) (𝟙_ C) (W.obj M₁) (W.obj E) ≫ _ ◁ (ε W ▷ W.obj E) := by
    have h := tensorμ_natural (𝟙 (W.obj V₁)) (ε W) (𝟙 (W.obj M₁)) (𝟙 (W.obj E))
    simp only [id_tensorHom_id] at h
    simp only [id_tensorHom, tensorHom_id] at h ⊢
    exact h
  have h₅ : ε W ▷ W.obj E ≫ μ W (𝟙_ A) E ≫ W.map (λ_ E).hom = (λ_ _).hom := by simp
  have h₆ : (W.map f ≫ (ρ_ _).inv ≫ W.obj V₁ ◁ ε W ⊗ₘ W.map h ≫ δ W M₁ E) =
      (W.map f ≫ (ρ_ _).inv ⊗ₘ W.map h ≫ δ W M₁ E) ≫ (W.obj V₁ ◁ ε W ⊗ₘ 𝟙 _) := by
    rw [tensorHom_comp_tensorHom, comp_id, assoc]
  rw [← cancel_epi (μ W V M), leibnizRight, Functor.map_comp, Functor.map_comp, assoc, assoc,
    ← μ_natural_assoc, reassoc_of% h₁, h₂, Functor.Monoidal.μ_δ_assoc, leibnizRight]
  simp only [Functor.map_comp, assoc, tensorHom_comp_tensorHom_assoc, h₃]
  rw [h₆, assoc, reassoc_of% h₄, tensorHom_def' (μ W V₁ M₁), assoc,
    ← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, assoc, h₅]

end SatakeTheory.MainEquivalence
