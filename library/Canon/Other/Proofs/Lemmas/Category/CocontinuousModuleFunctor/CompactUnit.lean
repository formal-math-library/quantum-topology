import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Compact
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Unit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Compact

/-!
# The unit of module functors preserves compact objects

For finite semisimple module categories over cocomplete multifusion categories, right actions of
compact objects are compact module functors.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.19.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon.CocontinuousModuleFunctor

universe v u u₄

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsIndMultifusionCategory k C]
  {D : Type u₄} [Category.{v} D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [IsIndMultifusionCategory k D]
  {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  (hMr : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m))
  (hMl : ∀ c : C, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M c))
  (hMd : ∀ d : D, IsCocontinuousLinear k (MonoidalRightAction.actionRight M d))

section Unit

variable [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [IsBilinearAction k C M] [LocallySmall.{v} (CocontinuousModuleFunctor k C M M)]
  (hF : ∃ h : IsAbelianCategory (ShrinkHoms (CocontinuousModuleFunctor k C M M)),
    letI := h.abelian
    IsIndFiniteSemisimple k (ShrinkHoms (CocontinuousModuleFunctor k C M M)))

include hMr hMl hMd hF in
/-- The unit functor, sending an object to its right action, preserves compact objects. -/
theorem isCompactPreserving_unitFunctor : IsCompactPreserving (unitFunctor k C D M) := fun d _ ↦ by
  obtain ⟨g, U, adj, ⟨hg, -⟩, -, -, hsplit⟩ := exists_splitGenerator hMr hMl
  exact isFinitelyPresentable_of_obj hMl hF adj hsplit _
    (isCompactPreserving_actionRight hMd d g hg)

end Unit

end Canon.CocontinuousModuleFunctor
