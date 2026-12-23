/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Crossings

/-!
# Products of products in the `G`-centre

The comparison of a product of products with the product of the factors is natural, associative
and unital.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- Composites of products of morphisms. -/
@[reassoc]
theorem prodMap_comp {U U' U'' Y Y' Y'' : C} (hY : S.grading.component 1 Y)
    (hY' : S.grading.component 1 Y') (hY'' : S.grading.component 1 Y'') (f : U ⟶ U')
    (f' : U' ⟶ U'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    prodMap S hY hY' f g ≫ prodMap S hY' hY'' f' g' = prodMap S hY hY'' (f ≫ f') (g ≫ g') := by
  refine Grading.GCentre.hom_ext ?_
  change (f ⊗ₘ g) ≫ (f' ⊗ₘ g') = (f ≫ f') ⊗ₘ (g ≫ g')
  simp

@[simp]
theorem prodMap_id {U Y : C} (hY : S.grading.component 1 Y) :
    prodMap S hY hY (𝟙 U) (𝟙 Y) = 𝟙 (prodObj S U Y hY) := by
  refine Grading.GCentre.hom_ext ?_
  change 𝟙 U ⊗ₘ 𝟙 Y = 𝟙 (U ⊗ Y)
  simp

/-- The product of two isomorphisms. -/
@[simps]
def prodMapIso {U U' Y Y' : C} (hY : S.grading.component 1 Y) (hY' : S.grading.component 1 Y')
    (e : U ≅ U') (e' : Y ≅ Y') : prodObj S U Y hY ≅ prodObj S U' Y' hY' where
  hom := prodMap S hY hY' e.hom e'.hom
  inv := prodMap S hY' hY e.inv e'.inv
  hom_inv_id := by simp [prodMap_comp]
  inv_hom_id := by simp [prodMap_comp]

/-- A middle swap is natural. -/
theorem middleNatural {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {U₁ U₂ V₁ V₂ Y₁ Y₂ Z₁ Z₂ : C} (c : Y₁ ⊗ U₂ ⟶ U₂ ⊗ Y₁) (d : Z₁ ⊗ V₂ ⟶ V₂ ⊗ Z₁)
    (f₁ : U₁ ⟶ V₁) {f₂ : U₂ ⟶ V₂} {g₁ : Y₁ ⟶ Z₁} (g₂ : Y₂ ⟶ Z₂)
    (e : (g₁ ⊗ₘ f₂) ≫ d = c ≫ (f₂ ⊗ₘ g₁)) :
    ((f₁ ⊗ₘ g₁) ⊗ₘ (f₂ ⊗ₘ g₂)) ≫ (α_ V₁ Z₁ (V₂ ⊗ Z₂)).hom ≫
        V₁ ◁ ((α_ Z₁ V₂ Z₂).inv ≫ d ▷ Z₂ ≫ (α_ V₂ Z₁ Z₂).hom) ≫ (α_ V₁ V₂ (Z₁ ⊗ Z₂)).inv =
      ((α_ U₁ Y₁ (U₂ ⊗ Y₂)).hom ≫ U₁ ◁ ((α_ Y₁ U₂ Y₂).inv ≫ c ▷ Y₂ ≫ (α_ U₂ Y₁ Y₂).hom) ≫
        (α_ U₁ U₂ (Y₁ ⊗ Y₂)).inv) ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ (g₁ ⊗ₘ g₂)) := by
  have inner : (g₁ ⊗ₘ (f₂ ⊗ₘ g₂)) ≫ (α_ Z₁ V₂ Z₂).inv ≫ d ▷ Z₂ ≫ (α_ V₂ Z₁ Z₂).hom =
      ((α_ Y₁ U₂ Y₂).inv ≫ c ▷ Y₂ ≫ (α_ U₂ Y₁ Y₂).hom) ≫ (f₂ ⊗ₘ (g₁ ⊗ₘ g₂)) := by
    rw [associator_inv_naturality_assoc, ← tensorHom_id d, tensorHom_comp_tensorHom_assoc, e,
      Category.comp_id, Category.assoc, Category.assoc, ← associator_naturality,
      ← tensorHom_id c, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  rw [associator_naturality_assoc, ← id_tensorHom V₁, tensorHom_comp_tensorHom_assoc, inner,
    Category.comp_id]
  simp only [Category.assoc]
  rw [← associator_inv_naturality, ← id_tensorHom U₁, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]
  simp only [Category.assoc]

/-- The comparison is natural. -/
@[reassoc]
theorem prodMerge_natural {U₁ U₂ V₁ V₂ Y₁ Y₂ Z₁ Z₂ : C} (hY₁ : S.grading.component 1 Y₁)
    (hY₂ : S.grading.component 1 Y₂) (hZ₁ : S.grading.component 1 Z₁)
    (hZ₂ : S.grading.component 1 Z₂) (hY : S.grading.component 1 (Y₁ ⊗ Y₂))
    (hZ : S.grading.component 1 (Z₁ ⊗ Z₂)) (f₁ : U₁ ⟶ V₁) (f₂ : U₂ ⟶ V₂) (g₁ : Y₁ ⟶ Z₁)
    (g₂ : Y₂ ⟶ Z₂) :
    (prodMap S hY₁ hZ₁ f₁ g₁ ⊗ₘ prodMap S hY₂ hZ₂ f₂ g₂) ≫
        (prodMerge S V₁ V₂ hZ₁ hZ₂ hZ).hom =
      (prodMerge S U₁ U₂ hY₁ hY₂ hY).hom ≫ prodMap S hY hZ (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) := by
  refine Grading.GCentre.hom_ext ?_
  change ((f₁ ⊗ₘ g₁) ⊗ₘ (f₂ ⊗ₘ g₂)) ≫ (prodMerge S V₁ V₂ hZ₁ hZ₂ hZ).hom.f =
    (prodMerge S U₁ U₂ hY₁ hY₂ hY).hom.f ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ (g₁ ⊗ₘ g₂))
  rw [prodMerge_hom_f, prodMerge_hom_f]
  have e : (g₁ ⊗ₘ f₂) ≫ (S.trivialBraiding Z₁ hZ₁ V₂).hom =
      (S.trivialBraiding Y₁ hY₁ U₂).hom ≫ (f₂ ⊗ₘ g₁) := by
    rw [MonoidalCategory.tensorHom_def g₁, MonoidalCategory.tensorHom_def f₂, Category.assoc,
      S.trivialBraiding_naturality_right Z₁ hZ₁ f₂,
      reassoc_of% S.trivialBraiding_naturality_left hY₁ hZ₁ g₁ U₂, whisker_exchange]
  exact middleNatural (S.trivialBraiding Y₁ hY₁ U₂).hom (S.trivialBraiding Z₁ hZ₁ V₂).hom f₁ g₂ e

/-- The middle swaps of three products associate. -/
theorem middleAssoc {C : Type u} [Category.{v} C] [MonoidalCategory C] {U₁ U₂ U₃ Y₁ Y₂ Y₃ : C}
    (c : Y₁ ⊗ U₂ ⟶ U₂ ⊗ Y₁) (d : Y₁ ⊗ U₃ ⟶ U₃ ⊗ Y₁) (e : Y₂ ⊗ U₃ ⟶ U₃ ⊗ Y₂) :
    ((α_ U₁ Y₁ (U₂ ⊗ Y₂)).hom ≫ U₁ ◁ ((α_ Y₁ U₂ Y₂).inv ≫ c ▷ Y₂ ≫ (α_ U₂ Y₁ Y₂).hom) ≫
        (α_ U₁ U₂ (Y₁ ⊗ Y₂)).inv) ▷ (U₃ ⊗ Y₃) ≫
      ((α_ (U₁ ⊗ U₂) (Y₁ ⊗ Y₂) (U₃ ⊗ Y₃)).hom ≫ (U₁ ⊗ U₂) ◁ ((α_ (Y₁ ⊗ Y₂) U₃ Y₃).inv ≫
        ((α_ Y₁ Y₂ U₃).hom ≫ Y₁ ◁ e ≫ (α_ Y₁ U₃ Y₂).inv ≫ d ▷ Y₂ ≫ (α_ U₃ Y₁ Y₂).hom) ▷ Y₃ ≫
          (α_ U₃ (Y₁ ⊗ Y₂) Y₃).hom) ≫ (α_ (U₁ ⊗ U₂) U₃ ((Y₁ ⊗ Y₂) ⊗ Y₃)).inv) ≫
        ((α_ U₁ U₂ U₃).hom ⊗ₘ (α_ Y₁ Y₂ Y₃).hom) =
    (α_ (U₁ ⊗ Y₁) (U₂ ⊗ Y₂) (U₃ ⊗ Y₃)).hom ≫
      (U₁ ⊗ Y₁) ◁ ((α_ U₂ Y₂ (U₃ ⊗ Y₃)).hom ≫ U₂ ◁ ((α_ Y₂ U₃ Y₃).inv ≫ e ▷ Y₃ ≫
        (α_ U₃ Y₂ Y₃).hom) ≫ (α_ U₂ U₃ (Y₂ ⊗ Y₃)).inv) ≫
      ((α_ U₁ Y₁ ((U₂ ⊗ U₃) ⊗ Y₂ ⊗ Y₃)).hom ≫ U₁ ◁ ((α_ Y₁ (U₂ ⊗ U₃) (Y₂ ⊗ Y₃)).inv ≫
        ((α_ Y₁ U₂ U₃).inv ≫ c ▷ U₃ ≫ (α_ U₂ Y₁ U₃).hom ≫ U₂ ◁ d ≫ (α_ U₂ U₃ Y₁).inv) ▷
          (Y₂ ⊗ Y₃) ≫ (α_ (U₂ ⊗ U₃) Y₁ (Y₂ ⊗ Y₃)).hom) ≫
            (α_ U₁ (U₂ ⊗ U₃) (Y₁ ⊗ Y₂ ⊗ Y₃)).inv) := by
  calc
    _ = 𝟙 _ ⊗≫ U₁ ◁ (c ▷ (Y₂ ⊗ U₃) ≫ (U₂ ⊗ Y₁) ◁ e) ▷ Y₃ ⊗≫
        U₁ ◁ U₂ ◁ d ▷ Y₂ ▷ Y₃ ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

/-- The comparison is associative. -/
@[reassoc]
theorem prodMerge_assoc (U₁ U₂ U₃ : C) {Y₁ Y₂ Y₃ : C} (h₁ : S.grading.component 1 Y₁)
    (h₂ : S.grading.component 1 Y₂) (h₃ : S.grading.component 1 Y₃)
    (h₁₂ : S.grading.component 1 (Y₁ ⊗ Y₂)) (h₂₃ : S.grading.component 1 (Y₂ ⊗ Y₃))
    (h : S.grading.component 1 ((Y₁ ⊗ Y₂) ⊗ Y₃)) (h' : S.grading.component 1 (Y₁ ⊗ Y₂ ⊗ Y₃)) :
    (prodMerge S U₁ U₂ h₁ h₂ h₁₂).hom ▷ prodObj S U₃ Y₃ h₃ ≫
        (prodMerge S (U₁ ⊗ U₂) U₃ h₁₂ h₃ h).hom ≫
          prodMap S h h' (α_ U₁ U₂ U₃).hom (α_ Y₁ Y₂ Y₃).hom =
      (α_ (prodObj S U₁ Y₁ h₁) (prodObj S U₂ Y₂ h₂) (prodObj S U₃ Y₃ h₃)).hom ≫
        prodObj S U₁ Y₁ h₁ ◁ (prodMerge S U₂ U₃ h₂ h₃ h₂₃).hom ≫
          (prodMerge S U₁ (U₂ ⊗ U₃) h₁ h₂₃ h').hom := by
  refine Grading.GCentre.hom_ext ?_
  change (prodMerge S U₁ U₂ h₁ h₂ h₁₂).hom.f ▷ (U₃ ⊗ Y₃) ≫
      (prodMerge S (U₁ ⊗ U₂) U₃ h₁₂ h₃ h).hom.f ≫ ((α_ U₁ U₂ U₃).hom ⊗ₘ (α_ Y₁ Y₂ Y₃).hom) =
    (α_ (U₁ ⊗ Y₁) (U₂ ⊗ Y₂) (U₃ ⊗ Y₃)).hom ≫
      (U₁ ⊗ Y₁) ◁ (prodMerge S U₂ U₃ h₂ h₃ h₂₃).hom.f ≫
        (prodMerge S U₁ (U₂ ⊗ U₃) h₁ h₂₃ h').hom.f
  simp only [prodMerge_hom_f]
  have e1 : (S.trivialBraiding Y₁ h₁ (U₂ ⊗ U₃)).hom = (α_ Y₁ U₂ U₃).inv ≫
      (S.trivialBraiding Y₁ h₁ U₂).hom ▷ U₃ ≫ (α_ U₂ Y₁ U₃).hom ≫
        U₂ ◁ (S.trivialBraiding Y₁ h₁ U₃).hom ≫ (α_ U₂ U₃ Y₁).inv := by
    rw [← cancel_epi (α_ Y₁ U₂ U₃).hom, ← cancel_mono (α_ U₂ U₃ Y₁).hom]
    simpa using S.trivialBraiding_hexagon_forward Y₁ h₁ U₂ U₃
  have e2 : (S.trivialBraiding (Y₁ ⊗ Y₂) h₁₂ U₃).hom = (α_ Y₁ Y₂ U₃).hom ≫
      Y₁ ◁ (S.trivialBraiding Y₂ h₂ U₃).hom ≫ (α_ Y₁ U₃ Y₂).inv ≫
        (S.trivialBraiding Y₁ h₁ U₃).hom ▷ Y₂ ≫ (α_ U₃ Y₁ Y₂).hom := by
    rw [← cancel_epi (α_ Y₁ Y₂ U₃).inv, ← cancel_mono (α_ U₃ Y₁ Y₂).inv]
    simpa using S.trivialBraiding_hexagon_reverse Y₁ Y₂ h₁ h₂ h₁₂ U₃
  rw [e1, e2]
  exact middleAssoc (S.trivialBraiding Y₁ h₁ U₂).hom (S.trivialBraiding Y₁ h₁ U₃).hom
    (S.trivialBraiding Y₂ h₂ U₃).hom

/-- The unit is a left unit. -/
@[reassoc]
theorem prodUnit_merge (U : C) {Y : C} (hY : S.grading.component 1 Y)
    (h₀ : S.grading.component 1 (𝟙_ C)) (h : S.grading.component 1 (𝟙_ C ⊗ Y)) :
    (prodUnit S h₀).hom ▷ prodObj S U Y hY ≫ (prodMerge S (𝟙_ C) U h₀ hY h).hom ≫
        prodMap S h hY (λ_ U).hom (λ_ Y).hom =
      (λ_ (prodObj S U Y hY)).hom := by
  refine Grading.GCentre.hom_ext ?_
  change (prodUnit S h₀).hom.f ▷ (U ⊗ Y) ≫ (prodMerge S (𝟙_ C) U h₀ hY h).hom.f ≫
    ((λ_ U).hom ⊗ₘ (λ_ Y).hom) = (λ_ (U ⊗ Y)).hom
  simp only [prodMerge_hom_f, prodUnit_hom_f, S.trivialBraiding_unit_left U]
  monoidal

end ShortProofs.SurgeryHQFT

end
