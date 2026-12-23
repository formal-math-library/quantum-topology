/-
Representations of a free monoid on a large type: a cocomplete linear category with a
cocontinuous tensor product that is not locally presentable.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Representations of a large free monoid

The representations of the free monoid on the type of all small types, on vector spaces over a
field `k`, are the vector spaces with an endomorphism for each small type. They form a category
with small colimits and with a tensor product that preserves small colimits in each variable.

For every small type `S` there is a line on which the endomorphism of `S` is the identity and
all others are zero. A representation has nonzero maps to few of these lines only, as such a map,
as a linear functional, determines the line. So no small family of representations separates
morphisms, and the category is not locally presentable.

## Main results

* `PrTensorLemmas.preservesColimits_tensorLeft_action_monoid`,
  `PrTensorLemmas.preservesColimits_tensorRight_action_monoid`: the tensor product of
  representations of a monoid, of any size, preserves small colimits in each variable.
* `PrTensorLemmas.not_isLocallyPresentable_action_freeMonoid`: the category is not locally
  presentable.
-/

universe u w

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type u) [Field k]

/-- Tensoring on the left with a representation of a monoid preserves small colimits. -/
theorem preservesColimits_tensorLeft_action_monoid {G : Type w} [Monoid G]
    (X : Action (ModuleCat.{u} k) G) : PreservesColimitsOfSize.{u, u} (tensorLeft X) := by
  have h1 : PreservesColimitsOfSize.{u, u} (tensorLeft X.V) := inferInstance
  have h2 : PreservesColimitsOfSize.{u, u}
      (Action.forget (ModuleCat.{u} k) G ⋙ tensorLeft X.V) := inferInstance
  exact Action.preservesColimitsOfSize_of_preserves _ h2

/-- Tensoring on the right with a representation of a monoid preserves small colimits. -/
theorem preservesColimits_tensorRight_action_monoid {G : Type w} [Monoid G]
    (X : Action (ModuleCat.{u} k) G) : PreservesColimitsOfSize.{u, u} (tensorRight X) := by
  have := preservesColimits_tensorLeft_action_monoid k X
  exact preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

open Classical in
/-- The line on which the endomorphism of the small type `S` is the identity and that of every
other small type is zero. -/
noncomputable def typeLine (S : Type u) : Action (ModuleCat.{u} k) (FreeMonoid (Type u)) where
  V := ModuleCat.of k k
  ρ := FreeMonoid.lift fun T => if T = S then 1 else 0

/-- A map to the line of `S` is not changed by the endomorphism of `S`. -/
theorem ρ_comp_hom_typeLine {X : Action (ModuleCat.{u} k) (FreeMonoid (Type u))} {S : Type u}
    (f : X ⟶ typeLine k S) (v : X.V) :
    f.hom.hom ((X.ρ (FreeMonoid.of S)).hom v) = f.hom.hom v := by
  have h1 : (typeLine k S).ρ (FreeMonoid.of S) = 𝟙 (ModuleCat.of k k) := by
    exact (FreeMonoid.lift_eval_of _ S).trans (if_pos rfl)
  have h2 := congrArg (fun g => g.hom v) (f.comm (FreeMonoid.of S))
  rw [h1] at h2
  exact h2

/-- A map to the line of `S` vanishes on the image of the endomorphism of any other type. -/
theorem ρ_comp_hom_typeLine_of_ne {X : Action (ModuleCat.{u} k) (FreeMonoid (Type u))}
    {S T : Type u} (hT : T ≠ S) (f : X ⟶ typeLine k S) (v : X.V) :
    f.hom.hom ((X.ρ (FreeMonoid.of T)).hom v) = 0 := by
  have h1 : (typeLine k S).ρ (FreeMonoid.of T) = (0 : ModuleCat.of k k ⟶ ModuleCat.of k k) := by
    exact (FreeMonoid.lift_eval_of _ T).trans (if_neg hT)
  have h2 := congrArg (fun g => g.hom v) (f.comm (FreeMonoid.of T))
  rw [h1] at h2
  exact h2

/-- The representations of the free monoid on the type of all small types do not form a locally
presentable category. -/
theorem not_isLocallyPresentable_action_freeMonoid :
    ¬ IsLocallyPresentable.{u} (Action (ModuleCat.{u} k) (FreeMonoid (Type u))) := by
  intro h
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal
    (Action (ModuleCat.{u} k) (FreeMonoid (Type u)))
  obtain ⟨P, hP, hgen⟩ := HasCardinalFilteredGenerator.exists_small_generator
    (Action (ModuleCat.{u} k) (FreeMonoid (Type u))) κ
  have hsep := hgen.isStrongGenerator.isSeparating
  have key : ∀ S : Type u, ∃ (X : Subtype P) (f : X.1 ⟶ typeLine k S), f.hom ≠ 0 := by
    intro S
    by_contra hS
    push Not at hS
    have h1 : 𝟙 (typeLine k S) = 0 := by
      refine hsep _ _ fun X hX f => ?_
      have h2 : f = 0 := Action.Hom.ext (hS ⟨X, hX⟩ f)
      rw [h2, zero_comp, zero_comp]
    have h3 : 𝟙 (ModuleCat.of k k) = 0 := congrArg Action.Hom.hom h1
    have h4 := congrArg (fun f => f.hom (1 : k)) h3
    exact one_ne_zero (α := k) h4
  choose X f hf using key
  have hsmall : Small.{u} (Σ X : Subtype P, (X.1.V ⟶ ModuleCat.of k k)) := inferInstance
  refine not_small_type.{u, u} (small_of_injective
    (f := fun S : Type u => (⟨X S, (f S).hom⟩ : Σ X : Subtype P, (X.1.V ⟶ ModuleCat.of k k)))
    fun S S' e => ?_)
  by_contra hS
  refine hf S (ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
  have h1 := ρ_comp_hom_typeLine k (f S) v
  have h2 : ∀ {Y Y' : Subtype P} (g : Y.1.V ⟶ ModuleCat.of k k) (g' : Y'.1.V ⟶ ModuleCat.of k k),
      (⟨Y, g⟩ : Σ X : Subtype P, (X.1.V ⟶ ModuleCat.of k k)) = ⟨Y', g'⟩ →
      (∀ v, g'.hom ((Y'.1.ρ (FreeMonoid.of S)).hom v) = 0) →
      ∀ v, g.hom ((Y.1.ρ (FreeMonoid.of S)).hom v) = 0 := by
    rintro Y Y' g g' e h v
    cases e
    exact h v
  exact h1.symm.trans (h2 _ _ e (ρ_comp_hom_typeLine_of_ne k hS (f S')) v)

end PrTensorLemmas
