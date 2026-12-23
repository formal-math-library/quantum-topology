/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.DegreeOne
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Loop
import Canon.Lemmas.TensorCat.GCentre.Setup

/-!
# Morphisms of products in every degree

A loop of degree `g⁻¹` reduces degree `g` to degree `1`: a morphism of products is a sum of
products of morphisms and every object is a retract of a sum of products.

## Main results

* `ShortProofs.SurgeryHQFT.mem_prodSpan`
* `ShortProofs.SurgeryHQFT.exists_split_prod`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {S : BraidedGCrossed k G C}

theorem prodMap_smul_left {U U' Y Y' : C} (hY : S.grading.component 1 Y)
    (hY' : S.grading.component 1 Y') (c : k) (f : U ⟶ U') (g : Y ⟶ Y') :
    prodMap S hY hY' (c • f) g = c • prodMap S hY hY' f g :=
  Grading.GCentre.hom_ext (by
    simp [MonoidalCategory.tensorHom_def]
    rfl)

omit [MonoidalLinear k C] in
theorem prodMap_sum {U U' Y Y' : C} (hY : S.grading.component 1 Y)
    (hY' : S.grading.component 1 Y') {A B : Type*} [Fintype A] [Fintype B] (f : A → (U ⟶ U'))
    (g : B → (Y ⟶ Y')) :
    prodMap S hY hY' (∑ a, f a) (∑ b, g b) = ∑ a, ∑ b, prodMap S hY hY' (f a) (g b) :=
  Grading.GCentre.hom_ext (by
    simp only [Grading.GCentre.sum_f, prodMap_f, sum_tensor, tensor_sum]
    exact Finset.sum_comm)

/-- The two halves of a loop of products compose to the value of the loop. -/
theorem loopIn_loopOut {g : G} (a : Grading.Anchor k S.grading g)
    (h₀ : S.grading.component 1 (𝟙_ C)) (h₁₁ : S.grading.component 1 (𝟙_ C ⊗ 𝟙_ C)) :
    letI := a.pair
    letI := a.pair'
    ((prodUnit S h₀).hom ≫ prodMap S h₀ h₁₁ (η_ a.V a.V') (λ_ (𝟙_ C)).inv ≫
        (prodMerge S a.V a.V' h₀ h₀ h₁₁).inv) ≫
      (prodMerge S a.V a.V' h₀ h₀ h₁₁).hom ≫ prodMap S h₁₁ h₀ (ε_ a.V' a.V) (λ_ (𝟙_ C)).hom ≫
        (prodUnit S h₀).inv = a.d • 𝟙 (𝟙_ S.grading.GCentre) := by
  let _ := a.pair
  let _ := a.pair'
  have h := a.loop
  simp only [Pivotal.rightTrace, id_whiskerRight, Category.id_comp] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, prodMap_comp_assoc, Iso.inv_hom_id, h,
    prodMap_smul_left, prodMap_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.hom_inv_id]

variable [IsAlgClosed k] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  (hS : S.IsGModular)

include hS in
/-- **Every morphism of products of one degree** is a sum of products of morphisms. -/
theorem mem_prodSpan {g : G} {U U' Y Y' : C} (hU : S.grading.component g U)
    (hU' : S.grading.component g U') (hY : S.grading.component 1 Y)
    (hY' : S.grading.component 1 Y') (f : prodObj S U Y hY ⟶ prodObj S U' Y' hY') :
    f ∈ prodSpan S hY hY' := by
  let a := hS.1.anchor g⁻¹
  let _ := a.pair
  let _ := a.pair'
  have h₀ := S.grading.unit_mem
  have h₁₁ := component_one_tensor S h₀ h₀
  have h₁ := component_one_tensor S hY h₀
  have h₂ := component_one_tensor S h₁ h₀
  have h₁' := component_one_tensor S hY' h₀
  have h₂' := component_one_tensor S h₁' h₀
  have hV : S.grading.component 1 (U ⊗ a.V) := by simpa using S.grading.tensor_mem hU a.mem
  have hV' : S.grading.component 1 (U' ⊗ a.V) := by simpa using S.grading.tensor_mem hU' a.mem
  have hin := loopIn_prodMerge S (U := U) hY h₀ h₁ h₁₁ h₂ (η_ a.V a.V') (λ_ (𝟙_ C)).inv
  have hout := prodMerge_loopOut S (U := U') hY' h₀ h₁' h₁₁ h₂' (ε_ a.V' a.V) (λ_ (𝟙_ C)).hom
  let F := (prodMerge S U a.V hY h₀ h₁).inv ≫ f ▷ prodObj S a.V (𝟙_ C) h₀ ≫
    (prodMerge S U' a.V hY' h₀ h₁').hom
  let i := (ρ_ U).inv ≫ U ◁ η_ a.V a.V' ≫ (α_ U a.V a.V').inv
  let i' := (ρ_ Y).inv ≫ Y ◁ (λ_ (𝟙_ C)).inv ≫ (α_ Y (𝟙_ C) (𝟙_ C)).inv
  let o := (α_ U' a.V a.V').hom ≫ U' ◁ ε_ a.V' a.V ≫ (ρ_ U').hom
  let o' := (α_ Y' (𝟙_ C) (𝟙_ C)).hom ≫ Y' ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ Y').hom
  have hf : prodMap S hY h₂ i i' ≫ (prodMerge S (U ⊗ a.V) a.V' h₁ h₀ h₂).inv ≫
      F ▷ prodObj S a.V' (𝟙_ C) h₀ ≫ (prodMerge S (U' ⊗ a.V) a.V' h₁' h₀ h₂').hom ≫
        prodMap S h₂' hY' o o' = a.d • f := by
    rw [← loop_conj f _ _ a.d (loopIn_loopOut a h₀ h₁₁), ← hin, ← hout]
    simp [F, o, o']
  have key : ∀ F' ∈ prodSpan S h₁ h₁', prodMap S hY h₂ i i' ≫
      (prodMerge S (U ⊗ a.V) a.V' h₁ h₀ h₂).inv ≫ F' ▷ prodObj S a.V' (𝟙_ C) h₀ ≫
        (prodMerge S (U' ⊗ a.V) a.V' h₁' h₀ h₂').hom ≫ prodMap S h₂' hY' o o' ∈
      prodSpan S hY hY' := by
    intro F' hF'
    induction hF' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨p, q⟩, rfl⟩ := hx
      have e := prodMerge_natural S h₁ h₀ h₁' h₀ h₂ h₂' p (𝟙 a.V') q (𝟙 (𝟙_ C))
      rw [prodMap_id, tensorHom_id] at e
      rw [reassoc_of% e, Iso.inv_hom_id_assoc, prodMap_comp, prodMap_comp]
      exact prodMap_mem_prodSpan S hY hY' _ _
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
        Preadditive.comp_add] using Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      simpa only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul] using
        Submodule.smul_mem _ c hx
  have := Submodule.smul_mem _ a.d⁻¹ (key F (mem_prodSpan_degree_one hS hV hV' h₁ h₁' F))
  rwa [hf, smul_smul, inv_mul_cancel₀ a.d_ne_zero, one_smul] at this

include hS in
/-- **Every object of degree `g` splits through products** of that degree. -/
theorem exists_split_prod {g : G} (Z : S.grading.GCentre) (hZ : S.grading.component g Z.1) :
    ∃ (n : ℕ) (A B : Fin n → C) (_ : ∀ i, S.grading.component g (A i))
      (hB : ∀ i, S.grading.component 1 (B i))
      (p : ∀ i, Z ⟶ prodObj S (A i) (B i) (hB i)) (q : ∀ i, prodObj S (A i) (B i) (hB i) ⟶ Z),
      ∑ i, p i ≫ q i = 𝟙 Z := by
  let a := hS.1.anchor g⁻¹
  let _ := a.pair
  let _ := a.pair'
  have h₀ := S.grading.unit_mem
  have h₁₁ := component_one_tensor S h₀ h₀
  have hP : S.grading.component 1 (Z ⊗ prodObj S a.V (𝟙_ C) h₀).1 := by
    have h := S.grading.tensor_mem hZ (prodObj_mem S a.mem h₀)
    rwa [mul_inv_cancel] at h
  obtain ⟨n, A, B, hA, hB, p, q, hpq⟩ := exists_split_prod_degree_one hS _ hP
  replace hpq : ∑ i, p i ≫ q i = 𝟙 (Z ⊗ prodObj S a.V (𝟙_ C) h₀) :=
    Grading.GCentre.hom_ext (by simpa using hpq)
  have hA' : ∀ i, S.grading.component g (A i ⊗ a.V') := fun i => by
    simpa using S.grading.tensor_mem (hA i) a.mem'
  have hB' : ∀ i, S.grading.component 1 (B i ⊗ 𝟙_ C) := fun i => component_one_tensor S (hB i) h₀
  let P := prodObj S a.V (𝟙_ C) h₀
  let Q := prodObj S a.V' (𝟙_ C) h₀
  let l : 𝟙_ S.grading.GCentre ⟶ P ⊗ Q := (prodUnit S h₀).hom ≫
    prodMap S h₀ h₁₁ (η_ a.V a.V') (λ_ (𝟙_ C)).inv ≫ (prodMerge S a.V a.V' h₀ h₀ h₁₁).inv
  let r : P ⊗ Q ⟶ 𝟙_ S.grading.GCentre := (prodMerge S a.V a.V' h₀ h₀ h₁₁).hom ≫
    prodMap S h₁₁ h₀ (ε_ a.V' a.V) (λ_ (𝟙_ C)).hom ≫ (prodUnit S h₀).inv
  refine ⟨n, fun i => A i ⊗ a.V', fun i => B i ⊗ 𝟙_ C, hA', hB',
    fun i => a.d⁻¹ • ((ρ_ Z).inv ≫ Z ◁ l ≫ (α_ Z P Q).inv ≫ p i ▷ Q ≫
      (prodMerge S (A i) a.V' (hB i) h₀ (hB' i)).hom),
    fun i => (prodMerge S (A i) a.V' (hB i) h₀ (hB' i)).inv ≫ q i ▷ Q ≫ (α_ Z P Q).hom ≫
      Z ◁ r ≫ (ρ_ Z).hom, ?_⟩
  have h := loop_conj (𝟙 Z) l r a.d (loopIn_loopOut a h₀ h₁₁)
  rw [id_whiskerRight, ← hpq, sum_whiskerRight] at h
  simp only [Preadditive.sum_comp, Preadditive.comp_sum] at h
  simp only [Linear.smul_comp, Category.assoc, Iso.hom_inv_id_assoc, ← Finset.smul_sum]
  rw [← inv_smul_smul₀ a.d_ne_zero (𝟙 Z), ← h]
  simp

end ShortProofs.SurgeryHQFT

end
