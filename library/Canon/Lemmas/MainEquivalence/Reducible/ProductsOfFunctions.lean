/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Reducible.ImageValues

/-!
# Sums of products of functions under monoidal functors

Let a function with values be a sum of products of two functions.  Monoidal functors carry it to a
sum of products of the functions that correspond to these two.

## Main results

* `SatakeTheory.MainEquivalence.map_mem_closure_of_mem_closure`: one functor.
* `SatakeTheory.MainEquivalence.mem_closure_of_mem_closure`: composite functors, maps from the unit.
-/

open CategoryTheory MonoidalCategory BraidRep Functor.LaxMonoidal Functor.OplaxMonoidal
  MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {𝒟₀ 𝒟 : Type*} [Category* 𝒟₀] [MonoidalCategory 𝒟₀] [Category* 𝒟] [MonoidalCategory 𝒟]
  {𝒞₀ 𝒞 𝒲₀ 𝒲 : Type*} [Category* 𝒞₀] [MonoidalCategory 𝒞₀] [Category* 𝒞] [MonoidalCategory 𝒞]
  [Category* 𝒲₀] [MonoidalCategory 𝒲₀] [Preadditive 𝒲₀] [Category* 𝒲] [MonoidalCategory 𝒲]
  [Preadditive 𝒲] {Λ : 𝒟₀ ⥤ 𝒟} [Λ.Monoidal] {K : 𝒲₀ ⥤ 𝒲} [K.Monoidal] [K.Additive]

/-- Sums of products of functions under a square of monoidal functors. -/
theorem map_mem_closure_of_mem_closure {F₀ : 𝒟₀ ⥤ 𝒲₀} [F₀.Monoidal] {F : 𝒟 ⥤ 𝒲} [F.Monoidal]
    (Θ : F₀ ⋙ K ≅ Λ ⋙ F) [NatTrans.IsMonoidal Θ.hom] {l J U : 𝒟₀} {φ : F₀.obj l ⟶ 𝟙_ 𝒲₀}
    {ψ : F₀.obj J ⟶ 𝟙_ 𝒲₀} {χ : F₀.obj U ⟶ 𝟙_ 𝒲₀}
    (h : χ ∈ AddSubgroup.closure {f | ∃ (i e : ℕ) (κ : U ⟶ tensorPow l i ⊗ tensorPow J e),
      f = F₀.map κ ≫ δ F₀ _ _ ≫ (functionPower F₀ φ i ⊗ₘ functionPower F₀ ψ e) ≫ (λ_ _).hom})
    {J' : 𝒟} (j : Λ.obj J ≅ J') {X : 𝒟} (κ : X ⟶ Λ.obj U) :
    F.map κ ≫ Θ.inv.app U ≫ K.map χ ≫ η K ∈ AddSubgroup.closure {f | ∃ (i e : ℕ)
      (κ : X ⟶ tensorPow (Λ.obj l) i ⊗ tensorPow J' e), f = F.map κ ≫ δ F _ _ ≫
        (functionPower F (Θ.inv.app l ≫ K.map φ ≫ η K) i ⊗ₘ
          functionPower F (F.map j.inv ≫ Θ.inv.app J ≫ K.map ψ ≫ η K) e) ≫ (λ_ _).hom} := by
  let m : (F₀.obj U ⟶ 𝟙_ 𝒲₀) →+ (F.obj X ⟶ 𝟙_ 𝒲) :=
    .mk' (fun χ => F.map κ ≫ Θ.inv.app U ≫ K.map χ ≫ η K) fun f g => by
      simp [Functor.map_add]
  refine (AddSubgroup.closure_le (K := (AddSubgroup.closure _).comap m)).2 ?_ h
  rintro _ ⟨i, e, κ₀, rfl⟩
  refine AddSubgroup.subset_closure ⟨i, e, κ ≫ Λ.map κ₀ ≫ δ Λ _ _ ≫ ((tensorPowIso Λ l i).inv ⊗ₘ
    ((tensorPowIso Λ J e).inv ≫ tensorPowMap j.hom e)), ?_⟩
  rw [← map_tensorPowMap_comp_functionPower, ← map_functionPower_comp, ← map_functionPower_comp,
    ← F.map_comp_assoc, ← map_product_comp]
  have h₁ : Λ.map κ₀ ≫ δ Λ _ _ ≫ ((tensorPowIso Λ l i).inv ⊗ₘ ((tensorPowIso Λ J e).inv ≫
      tensorPowMap j.hom e)) ≫ ((tensorPowIso Λ l i).hom ⊗ₘ (tensorPowMap j.inv e ≫
        (tensorPowIso Λ J e).hom)) ≫ μ Λ _ _ = Λ.map κ₀ := by
    have : tensorPowMap j.hom e ≫ tensorPowMap j.inv e = 𝟙 _ := by
      rw [← tensorPowMap_comp, j.hom_inv_id, tensorPowMap_id]
    simp [reassoc_of% this]
  have h₂ : F.map (Λ.map κ₀) ≫ Θ.inv.app _ = Θ.inv.app U ≫ K.map (F₀.map κ₀) :=
    Θ.inv.naturality κ₀
  change F.map κ ≫ Θ.inv.app U ≫ K.map (F₀.map κ₀ ≫ _) ≫ η K = _
  rw [← F.map_comp_assoc, Category.assoc, Category.assoc, Category.assoc, h₁, F.map_comp,
    Category.assoc, reassoc_of% h₂, K.map_comp, Category.assoc]

variable {Ψ₀ : 𝒟₀ ⥤ 𝒞₀} [Ψ₀.Monoidal] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {F₀ : 𝒞₀ ⥤ 𝒲₀} [F₀.Monoidal]
  {F : 𝒞 ⥤ 𝒲} [F.Monoidal] {B : 𝒞₀ ⥤ 𝒞} [B.Monoidal] {θ : Ψ₀ ⋙ B ≅ Λ ⋙ Ψ}
  [NatTrans.IsMonoidal θ.hom] {Θ : F₀ ⋙ K ≅ B ⋙ F} [NatTrans.IsMonoidal Θ.hom]

/-- **Sums of products of functions under monoidal functors**, on maps from the unit. -/
theorem mem_closure_of_mem_closure {l₀ J₀ U₀ : 𝒟₀} {φ₀ : (Ψ₀ ⋙ F₀).obj l₀ ⟶ 𝟙_ 𝒲₀}
    {ψ₀ : (Ψ₀ ⋙ F₀).obj J₀ ⟶ 𝟙_ 𝒲₀} {χ₀ : (Ψ₀ ⋙ F₀).obj U₀ ⟶ 𝟙_ 𝒲₀}
    (h : χ₀ ∈ AddSubgroup.closure {f | ∃ (j e : ℕ) (κ : U₀ ⟶ tensorPow l₀ j ⊗ tensorPow J₀ e),
      f = (Ψ₀ ⋙ F₀).map κ ≫ δ (Ψ₀ ⋙ F₀) _ _ ≫ (functionPower (Ψ₀ ⋙ F₀) φ₀ j ⊗ₘ
        functionPower (Ψ₀ ⋙ F₀) ψ₀ e) ≫ (λ_ _).hom})
    {φ : (Ψ ⋙ F).obj (Λ.obj l₀) ⟶ 𝟙_ 𝒲}
    (hφ : Θ.hom.app _ ≫ F.map (θ.hom.app l₀) ≫ φ = K.map φ₀ ≫ η K) {J : 𝒟} (j : Λ.obj J₀ ≅ J)
    {ψ : (Ψ ⋙ F).obj J ⟶ 𝟙_ 𝒲}
    (hψ : Θ.hom.app _ ≫ F.map (θ.hom.app J₀ ≫ Ψ.map j.hom) ≫ ψ = K.map ψ₀ ≫ η K)
    {χ : (Ψ ⋙ F).obj (Λ.obj U₀) ⟶ 𝟙_ 𝒲}
    (hχ : Θ.hom.app _ ≫ F.map (θ.hom.app U₀) ≫ χ = K.map χ₀ ≫ η K) (κ : 𝟙_ 𝒟 ⟶ Λ.obj U₀) :
    ε (Ψ ⋙ F) ≫ (Ψ ⋙ F).map κ ≫ χ ∈ AddSubgroup.closure {f | ∃ (i e : ℕ)
      (κ : 𝟙_ 𝒟 ⟶ tensorPow (Λ.obj l₀) i ⊗ tensorPow J e), f = ε (Ψ ⋙ F) ≫ (Ψ ⋙ F).map κ ≫
        δ (Ψ ⋙ F) _ _ ≫ (functionPower (Ψ ⋙ F) φ i ⊗ₘ functionPower (Ψ ⋙ F) ψ e) ≫ (λ_ _).hom} := by
  let Ξ : (Ψ₀ ⋙ F₀) ⋙ K ≅ Λ ⋙ Ψ ⋙ F := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ψ₀ Θ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight θ F ≪≫ Functor.associator _ _ _
  have : NatTrans.IsMonoidal Ξ.hom := by
    dsimp only [Ξ, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  have hΞ {X : 𝒟₀} {f₀ : (Ψ₀ ⋙ F₀).obj X ⟶ 𝟙_ 𝒲₀} {f : (Ψ ⋙ F).obj (Λ.obj X) ⟶ 𝟙_ 𝒲}
      (hf : Θ.hom.app _ ≫ F.map (θ.hom.app X) ≫ f = K.map f₀ ≫ η K) :
      Ξ.inv.app X ≫ K.map f₀ ≫ η K = f := by
    rw [← hf]
    refine (cancel_epi (Ξ.hom.app X)).1 ((Ξ.hom_inv_id_app_assoc _ _).trans ?_)
    simp [Ξ]
  have hψ' : (Ψ ⋙ F).map j.inv ≫ Ξ.inv.app J₀ ≫ K.map ψ₀ ≫ η K = ψ := by
    rw [hΞ (f := F.map (Ψ.map j.hom) ≫ ψ) (by rw [← hψ]; simp)]
    simp [← Functor.map_comp_assoc]
  have h₁ := map_mem_closure_of_mem_closure Ξ h j κ
  rw [hΞ hφ, hψ', hΞ hχ] at h₁
  refine (AddSubgroup.closure_le (K := (AddSubgroup.closure _).comap
    (Preadditive.leftComp _ (ε (Ψ ⋙ F))))).2 ?_ h₁
  rintro _ ⟨i, e, κ, rfl⟩
  exact AddSubgroup.subset_closure ⟨i, e, κ, rfl⟩

end SatakeTheory.MainEquivalence
