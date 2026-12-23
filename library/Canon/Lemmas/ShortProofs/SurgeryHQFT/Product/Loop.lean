/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.MergeLaws
import Canon.Lemmas.TensorCat.GCentre.Grading

/-!
# A product beside a loop of products

A loop of two dual objects, read as products with the unit, turns a morphism of the `G`-centre
into a multiple of a composite through degree `1`.

## Main results

* `ShortProofs.SurgeryHQFT.prodUnit_merge_right`: the unit is a right unit.
* `ShortProofs.SurgeryHQFT.loop_conj`: a morphism tensored with a loop and closed.
* `ShortProofs.SurgeryHQFT.prodMerge_loopOut`, `ShortProofs.SurgeryHQFT.loopIn_prodMerge`: the
  opening and the closing of a loop beside a product.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The braiding past the unit. -/
theorem trivialBraiding_unit_right (Y : C) (hY : S.grading.component 1 Y) :
    (S.trivialBraiding Y hY (𝟙_ C)).hom = (ρ_ Y).hom ≫ (λ_ Y).inv := by
  have hu : S.action.unitIso.hom.app (𝟙_ C) = η (S.action.F 1) := by
    have hm := NatTrans.IsMonoidal.unit (τ := S.action.unitIso.hom)
    rw [← cancel_epi (ε (S.action.F 1)), hm, Functor.Monoidal.ε_η]
    rfl
  rw [BraidedGCrossed.trivialBraiding_hom, hu, S.braiding_unit_right 1 Y hY]

/-- The unit is a right unit. -/
@[reassoc]
theorem prodUnit_merge_right (U : C) {Y : C} (hY : S.grading.component 1 Y)
    (h₀ : S.grading.component 1 (𝟙_ C)) (h : S.grading.component 1 (Y ⊗ 𝟙_ C)) :
    prodObj S U Y hY ◁ (prodUnit S h₀).hom ≫ (prodMerge S U (𝟙_ C) hY h₀ h).hom ≫
        prodMap S h hY (ρ_ U).hom (ρ_ Y).hom =
      (ρ_ (prodObj S U Y hY)).hom := by
  refine Grading.GCentre.hom_ext ?_
  change (U ⊗ Y) ◁ (prodUnit S h₀).hom.f ≫ (prodMerge S U (𝟙_ C) hY h₀ h).hom.f ≫
    ((ρ_ U).hom ⊗ₘ (ρ_ Y).hom) = (ρ_ (U ⊗ Y)).hom
  simp only [prodMerge_hom_f, prodUnit_hom_f, trivialBraiding_unit_right S Y hY]
  monoidal

/-- A morphism tensored with a loop and closed is the multiple by the value of the loop. -/
theorem loop_conj {E : Type*} [Category E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [MonoidalPreadditive E] [MonoidalLinear k E] {Z Z' P Q : E} (f : Z ⟶ Z')
    (l : 𝟙_ E ⟶ P ⊗ Q) (r : P ⊗ Q ⟶ 𝟙_ E) (d : k) (h : l ≫ r = d • 𝟙 (𝟙_ E)) :
    (ρ_ Z).inv ≫ Z ◁ l ≫ (α_ Z P Q).inv ≫ (f ▷ P) ▷ Q ≫ (α_ Z' P Q).hom ≫ Z' ◁ r ≫
        (ρ_ Z').hom = d • f := by
  calc
    _ = (ρ_ Z).inv ≫ (Z ◁ l ≫ f ▷ (P ⊗ Q)) ≫ Z' ◁ r ≫ (ρ_ Z').hom := by monoidal
    _ = (ρ_ Z).inv ≫ f ▷ 𝟙_ E ≫ Z' ◁ (l ≫ r) ≫ (ρ_ Z').hom := by
      rw [whisker_exchange]; simp
    _ = _ := by
      rw [h, MonoidalLinear.whiskerLeft_smul]
      simp

section Loop

variable {U V V' Y : C} (hY : S.grading.component 1 Y) (h₀ : S.grading.component 1 (𝟙_ C))
  (h₁ : S.grading.component 1 (Y ⊗ 𝟙_ C)) (h₁₁ : S.grading.component 1 (𝟙_ C ⊗ 𝟙_ C))
  (h₂ : S.grading.component 1 ((Y ⊗ 𝟙_ C) ⊗ 𝟙_ C))

/-- The closing of a loop beside a product is a product of morphisms. -/
theorem prodMerge_loopOut (x : V ⊗ V' ⟶ 𝟙_ C) (y : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C) :
    (prodMerge S U V hY h₀ h₁).hom ▷ prodObj S V' (𝟙_ C) h₀ ≫
        (prodMerge S (U ⊗ V) V' h₁ h₀ h₂).hom ≫
          prodMap S h₂ hY ((α_ U V V').hom ≫ U ◁ x ≫ (ρ_ U).hom)
            ((α_ Y (𝟙_ C) (𝟙_ C)).hom ≫ Y ◁ y ≫ (ρ_ Y).hom) =
      (α_ (prodObj S U Y hY) (prodObj S V (𝟙_ C) h₀) (prodObj S V' (𝟙_ C) h₀)).hom ≫
        prodObj S U Y hY ◁ ((prodMerge S V V' h₀ h₀ h₁₁).hom ≫ prodMap S h₁₁ h₀ x y ≫
          (prodUnit S h₀).inv) ≫ (ρ_ (prodObj S U Y hY)).hom := by
  have h' : S.grading.component 1 (Y ⊗ 𝟙_ C ⊗ 𝟙_ C) := by
    simpa using S.grading.tensor_mem hY h₁₁
  have e1 := prodMerge_natural S hY h₁₁ hY h₀ h' h₁ (𝟙 U) x (𝟙 Y) y
  rw [prodMap_id, id_tensorHom, id_tensorHom, id_tensorHom] at e1
  rw [← prodMap_comp S h₂ h' hY, prodMerge_assoc_assoc S U V V' hY h₀ h₀ h₁ h₁₁ h₂ h',
    ← prodMap_comp S h' h₁ hY, ← reassoc_of% e1, ← prodUnit_merge_right S U hY h₀ h₁]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]

/-- The opening of a loop beside a product is a product of morphisms. -/
theorem loopIn_prodMerge (x : 𝟙_ C ⟶ V ⊗ V') (y : 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) :
    (ρ_ (prodObj S U Y hY)).inv ≫ prodObj S U Y hY ◁ ((prodUnit S h₀).hom ≫
        prodMap S h₀ h₁₁ x y ≫ (prodMerge S V V' h₀ h₀ h₁₁).inv) ≫
      (α_ (prodObj S U Y hY) (prodObj S V (𝟙_ C) h₀) (prodObj S V' (𝟙_ C) h₀)).inv ≫
        (prodMerge S U V hY h₀ h₁).hom ▷ prodObj S V' (𝟙_ C) h₀ ≫
          (prodMerge S (U ⊗ V) V' h₁ h₀ h₂).hom =
      prodMap S hY h₂ ((ρ_ U).inv ≫ U ◁ x ≫ (α_ U V V').inv)
        ((ρ_ Y).inv ≫ Y ◁ y ≫ (α_ Y (𝟙_ C) (𝟙_ C)).inv) := by
  have h' : S.grading.component 1 (Y ⊗ 𝟙_ C ⊗ 𝟙_ C) := by
    simpa using S.grading.tensor_mem hY h₁₁
  have e1 := prodMerge_natural S hY h₀ hY h₁₁ h₁ h' (𝟙 U) x (𝟙 Y) y
  rw [prodMap_id, id_tensorHom, id_tensorHom, id_tensorHom] at e1
  rw [← cancel_mono (prodMapIso S h₂ h' (α_ U V V') (α_ Y (𝟙_ C) (𝟙_ C))).hom]
  simp only [Category.assoc, prodMapIso_hom]
  rw [prodMerge_assoc S U V V' hY h₀ h₀ h₁ h₁₁ h₂ h', prodMap_comp S hY h₂ h']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  rw [e1, ← prodMap_comp S hY h₁ h', ← cancel_epi (ρ_ (prodObj S U Y hY)).hom,
    Iso.hom_inv_id_assoc]
  rw [← prodUnit_merge_right S U hY h₀ h₁]
  simp only [Category.assoc, prodMap_comp_assoc, Iso.hom_inv_id, prodMap_id, Category.id_comp]

end Loop

end ShortProofs.SurgeryHQFT

end
