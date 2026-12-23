/-
Indecomposable right module categories by pairs of module functors.
-/
import Canon.Lemmas.TensorCat.LaxLineator
import Canon.TensorCat.RightModuleCategory

/-!
# Decompositions of right module categories

A right module category is defined to be indecomposable when it is so as a left module category over
`C` with the opposite tensor product.  Here the condition is put in terms of the right actions.

## Main results

* `TensorCat.isIndecomposableRightModuleCategory_iff_forall_prod`: no pair of module functors is an
  equivalence with a direct sum of two nonzero right module categories.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite
open Functor.LaxRightLinear Functor.LaxLeftLinear

namespace TensorCat

universe v₁ u₁ v₂ u₂

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction C M]

/-- **Indecomposable right module categories.**  A right module category is indecomposable exactly
when it is not zero and no two module functors `F₁`, `F₂` on it give an equivalence with the direct
sum of two right module categories, unless one of these is zero. -/
theorem isIndecomposableRightModuleCategory_iff_forall_prod :
    IsIndecomposableRightModuleCategory C M ↔ (¬ ∀ m : M, IsZero m) ∧
      ∀ (M₁ M₂ : Type u₂) [Category.{v₂} M₁] [Category.{v₂} M₂] [MonoidalRightAction C M₁]
        [MonoidalRightAction C M₂] (F₁ : M ⥤ M₁) (F₂ : M ⥤ M₂) [F₁.RightLinear C]
        [F₂.RightLinear C], (F₁.prod' F₂).IsEquivalence →
          (∀ m : M₁, IsZero m) ∨ ∀ m : M₂, IsZero m := by
  refine and_congr_right fun _ => ⟨fun h M₁ M₂ _ _ _ _ F₁ F₂ _ _ hF => ?_,
    fun h M₁ M₂ _ _ _ _ F _ _ => ?_⟩
  · let := MonoidalLeftAction.monoidalOppositeLeftAction C M
    let := MonoidalLeftAction.monoidalOppositeLeftAction C M₁
    let := MonoidalLeftAction.monoidalOppositeLeftAction C M₂
    let : (F₁.prod' F₂).LeftLinear Cᴹᵒᵖ := leftLinearOfLaxLineator _
      (fun c m => (Functor.RightLinear.μᵣIso F₁ m c.unmop).prod
        (Functor.RightLinear.μᵣIso F₂ m c.unmop))
      (fun f m => by
        ext
        · exact μᵣ_naturality_right F₁ m f.unmop
        · exact μᵣ_naturality_right F₂ m f.unmop)
      (fun c _ _ f => by
        ext
        · exact μᵣ_naturality_left F₁ f c.unmop
        · exact μᵣ_naturality_left F₂ f c.unmop)
      (fun c c' m => by
        ext
        · exact μᵣ_associativity F₁ m c'.unmop c.unmop
        · exact μᵣ_associativity F₂ m c'.unmop c.unmop)
      fun m => by
        ext
        · exact μᵣ_unitality F₁ m
        · exact μᵣ_unitality F₂ m
    exact h M₁ M₂ (F₁.prod' F₂)
  · let := MonoidalLeftAction.monoidalOppositeLeftAction C M
    let := MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction C M₁
    let := MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction C M₂
    let e (m : M) (c : C) := Functor.LeftLinear.μₗIso F (mop c) m
    let : (F ⋙ CategoryTheory.Prod.fst M₁ M₂).RightLinear C := rightLinearOfLaxLineator _
      (fun m c => (CategoryTheory.Prod.fst M₁ M₂).mapIso (e m c))
      (fun m _ _ f => congrArg Prod.fst (μₗ_naturality_left F ((mopFunctor C).map f) m))
      (fun f c => congrArg Prod.fst (μₗ_naturality_right F (mop c) f))
      (fun m c c' => congrArg Prod.fst (μₗ_associativity F (mop c') (mop c) m))
      fun m => congrArg Prod.fst (μₗ_unitality (C := Cᴹᵒᵖ) F m)
    let : (F ⋙ CategoryTheory.Prod.snd M₁ M₂).RightLinear C := rightLinearOfLaxLineator _
      (fun m c => (CategoryTheory.Prod.snd M₁ M₂).mapIso (e m c))
      (fun m _ _ f => congrArg Prod.snd (μₗ_naturality_left F ((mopFunctor C).map f) m))
      (fun f c => congrArg Prod.snd (μₗ_naturality_right F (mop c) f))
      (fun m c c' => congrArg Prod.snd (μₗ_associativity F (mop c') (mop c) m))
      fun m => congrArg Prod.snd (μₗ_unitality (C := Cᴹᵒᵖ) F m)
    exact h M₁ M₂ (F ⋙ CategoryTheory.Prod.fst M₁ M₂) (F ⋙ CategoryTheory.Prod.snd M₁ M₂) ‹_›

end TensorCat
