import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Multiplicities under linear functors

A linear functor takes a decomposition of an object to one of its image, so dimensions of spaces
of maps into the image add up.
-/

noncomputable section

namespace Canon

open CategoryTheory CategoryTheory.Limits Module

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]

/-- Maps into the image of an object with a two-term decomposition. -/
theorem finrank_hom_map_of_decomposition (H : C ⥤ D) [H.Additive] [H.Linear k] {Z : D}
    {X Y₁ Y₂ : C} {p₁ : X ⟶ Y₁} {i₁ : Y₁ ⟶ X} {p₂ : X ⟶ Y₂} {i₂ : Y₂ ⟶ X}
    (hid : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 X) (h₁₁ : i₁ ≫ p₁ = 𝟙 _) (h₂₂ : i₂ ≫ p₂ = 𝟙 _)
    (h₁₂ : i₁ ≫ p₂ = 0) (h₂₁ : i₂ ≫ p₁ = 0)
    [Module.Finite k (Z ⟶ H.obj Y₁)] [Module.Finite k (Z ⟶ H.obj Y₂)] :
    finrank k (Z ⟶ H.obj X) = finrank k (Z ⟶ H.obj Y₁) + finrank k (Z ⟶ H.obj Y₂) := by
  let e : (Z ⟶ H.obj X) ≃ₗ[k] (Z ⟶ H.obj Y₁) × (Z ⟶ H.obj Y₂) :=
    { toFun := fun f => (f ≫ H.map p₁, f ≫ H.map p₂)
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp
      invFun := fun g => g.1 ≫ H.map i₁ + g.2 ≫ H.map i₂
      left_inv := fun f => by
        simp only [Category.assoc, ← H.map_comp, ← Preadditive.comp_add, ← H.map_add, hid,
          H.map_id, Category.comp_id]
      right_inv := fun g => by
        simp [← H.map_comp, h₁₁, h₂₂, h₁₂, h₂₁] }
  rw [e.finrank_eq, Module.finrank_prod]

namespace IsSplittingFamily

variable {ι : Type*} [Fintype ι] {s : ι → C}

/-- The dimension of the maps into the image of an object is computed from its multiplicities. -/
theorem finrank_hom_map (h : IsSplittingFamily k s) (H : C ⥤ D) [H.Additive] [H.Linear k]
    {Z : D} (hfin : ∀ i, Module.Finite k (Z ⟶ H.obj (s i))) (X : C) :
    finrank k (Z ⟶ H.obj X) = ∑ i, finrank k (s i ⟶ X) * finrank k (Z ⟶ H.obj (s i)) := by
  classical
  obtain ⟨π, ι', hid, hdual⟩ :=
    h.exists_total X Finset.univ fun i hi => absurd (Finset.mem_univ i) hi
  let e : (Z ⟶ H.obj X) ≃ₗ[k] ∀ p : Σ i : (Finset.univ : Finset ι), Fin (finrank k (s i ⟶ X)),
      Z ⟶ H.obj (s p.1) :=
    { toFun := fun f p => f ≫ H.map (π p)
      map_add' := fun f g => by funext p; simp
      map_smul' := fun c f => by funext p; simp
      invFun := fun g => ∑ p, g p ≫ H.map (ι' p)
      left_inv := fun f => by
        simp only [Category.assoc, ← H.map_comp, ← Preadditive.comp_sum, ← H.map_sum]
        rw [hid, H.map_id, Category.comp_id]
      right_inv := fun g => by
        funext ⟨i, c⟩
        simp only [Preadditive.sum_comp, Category.assoc, ← H.map_comp]
        rw [Finset.sum_eq_single ⟨i, c⟩]
        · simp [hdual]
        · rintro ⟨j, d⟩ _ hq
          by_cases hji : j = i
          · subst hji
            rw [hdual, if_neg fun hdc => hq (by rw [hdc]), zero_smul, H.map_zero, comp_zero]
          · rw [h.eq_zero _ _ (fun e => hji (Subtype.ext e)) (ι' ⟨j, d⟩ ≫ π ⟨i, c⟩), H.map_zero,
              comp_zero]
        · simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_coe_sort Finset.univ
    fun i => finrank k (s i ⟶ X) * finrank k (Z ⟶ H.obj (s i)))
  show (∑ _y : Fin (finrank k (s i ⟶ X)), finrank k (Z ⟶ H.obj (s i))) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end IsSplittingFamily

end Canon

end
