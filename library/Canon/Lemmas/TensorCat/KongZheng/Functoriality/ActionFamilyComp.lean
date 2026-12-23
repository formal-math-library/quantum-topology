/-
Action families restricted along morphisms of central objects.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.BimoduleFamily
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Restriction of action families

For functors `g g' : N₀ ⥤ N` commuting with a left action of `B` and a right action of `C`, the
action families `Y ⊙ₗ g n ⟶ g' n` of central objects `Y` restrict along morphisms `X ⟶ Y`.

* `TensorCat.IsActionFamily.comp`, `TensorCat.IsRightCompatible.comp`: the two conditions are
  preserved.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory BalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear BimoduleCategory

universe v u

variable {B C : Type u} [Category.{v} B] [MonoidalCategory B]
  [Category.{v} C] [MonoidalCategory C]
variable {N : Type u} [Category.{v} N] [MonoidalLeftAction B N]
  [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {N₀ : Type u} [Category.{v} N₀] [MonoidalLeftAction B N₀]
  [MonoidalRightAction C N₀] (g g' : N₀ ⥤ N) [g.LeftLinear B] [g'.LeftLinear B]
  [g.RightLinear C] [g'.RightLinear C]

omit [MonoidalRightAction C N] [BimoduleCategory B C N] [MonoidalRightAction C N₀]
  [g.RightLinear C] [g'.RightLinear C] in
/-- Restricting an action family along a morphism of central objects. -/
theorem IsActionFamily.comp {X Y : Center B} (φ : X ⟶ Y)
    {t : ∀ n, Y.1 ⊙ₗ g.obj n ⟶ g'.obj n} (ht : IsActionFamily g g' Y t) :
    IsActionFamily g g' X fun n => φ.f ⊵ₗ g.obj n ≫ t n := by
  refine ⟨fun s => ?_, fun d n => ?_⟩
  · rw [Category.assoc, ← ht.1, ← MonoidalLeftAction.action_exchange_assoc]
  · have hswap : φ.f ⊵ₗ (d ⊙ₗ g.obj n) ≫ actSwap Y d (g.obj n) =
        actSwap X d (g.obj n) ≫ d ⊴ₗ (φ.f ⊵ₗ g.obj n) := by
      have e : φ.f ⊵ₗ (d ⊙ₗ g.obj n) ≫ (αₗ Y.1 d (g.obj n)).inv =
          (αₗ X.1 d (g.obj n)).inv ≫ (φ.f ▷ d) ⊵ₗ g.obj n := by
        simp
      simp only [actSwap, Category.assoc, reassoc_of% e,
        ← MonoidalLeftAction.comp_actionHomLeft_assoc, φ.comm]
      simp
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [← reassoc_of% hswap, ht.2, MonoidalLeftAction.action_exchange_assoc]

omit [MonoidalLeftAction B N₀] [g.LeftLinear B] [g'.LeftLinear B] in
/-- Restricting a right compatible family along a morphism of central objects. -/
theorem IsRightCompatible.comp {X Y : Center B} (φ : X ⟶ Y)
    {t : ∀ n, Y.1 ⊙ₗ g.obj n ⟶ g'.obj n} (ht : IsRightCompatible (C := C) g g' Y t) :
    IsRightCompatible (C := C) g g' X fun n => φ.f ⊵ₗ g.obj n ≫ t n := by
  intro n c
  have e : φ.f ⊵ₗ (g.obj n ⊙ᵣ c) ≫ (middleAssocIso Y.1 (g.obj n) c).inv =
      (middleAssocIso X.1 (g.obj n) c).inv ≫ (φ.f ⊵ₗ g.obj n) ⊵ᵣ c := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simpa [-MonoidalLeftAction.actionHomLeft_action] using
      (middleAssocIso_hom_naturality φ.f (𝟙 (g.obj n)) (𝟙 c)).symm
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [ht n c, ← MonoidalLeftAction.action_exchange_assoc, reassoc_of% e]

end TensorCat
