import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Transposes and oplax linear functors with invertible comparisons

A morphism is recovered from its transpose under an adjunction, and an oplax linear functor with
invertible comparisons is linear, for left and for right actions.
-/

open CategoryTheory MonoidalCategory

namespace Canon

open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] {N : Type*} [Category* N]
  {F : M ⥤ N} {G : N ⥤ M} (adj : F ⊣ G)

/-- A morphism is recovered from its transpose by the counit. -/
theorem map_homEquiv_counit {X : M} {Y : N} (f : F.obj X ⟶ Y) :
    F.map (adj.homEquiv X Y f) ≫ adj.counit.app Y = f := by
  simp [Adjunction.homEquiv_unit]

/-- A morphism is recovered from its transpose by the unit. -/
theorem unit_map_homEquiv_symm {X : M} {Y : N} (g : X ⟶ G.obj Y) :
    adj.unit.app X ≫ G.map ((adj.homEquiv X Y).symm g) = g := by
  simp [Adjunction.homEquiv_counit]

section Oplax

/-- An oplax left linear functor with invertible comparisons is linear. -/
@[instance_reducible]
noncomputable def leftLinearOfIsIsoδ [MonoidalLeftAction C M] [MonoidalLeftAction C N] (H : M ⥤ N)
    [H.OplaxLeftLinear C] (h : ∀ (c : C) (m : M), IsIso (δₗ H c m)) : H.LeftLinear C where
  μₗ c m := @inv _ _ _ _ (δₗ H c m) (h c m)
  μₗ_naturality_left {c c'} f m := by
    have := h c m; have := h c' m
    simp [← cancel_epi (δₗ H c m), ← δₗ_naturality_left_assoc]
  μₗ_naturality_right c {m m'} f := by
    have := h c m; have := h c m'
    simp [← cancel_epi (δₗ H c m), ← δₗ_naturality_right_assoc]
  μₗ_associativity c c' m := by
    have := h (c ⊗ c') m; have := h c' m; have := h c (c' ⊙ₗ m)
    rw [← cancel_epi (δₗ H (c ⊗ c') m), reassoc_of% δₗ_associativity H c c' m]
    simp [← MonoidalLeftAction.actionHomRight_comp_assoc]
  μₗ_unitality m := by
    have := h (𝟙_ C) m
    simp [← cancel_epi (δₗ H (𝟙_ C) m)]
  μₗ_comp_δₗ c m := by
    have := h c m
    simp
  δₗ_comp_μₗ c m := by
    have := h c m
    simp

/-- An oplax right linear functor with invertible comparisons is linear. -/
@[instance_reducible]
noncomputable def rightLinearOfIsIsoδ [MonoidalRightAction C M] [MonoidalRightAction C N]
    (H : M ⥤ N) [H.OplaxRightLinear C] (h : ∀ (m : M) (c : C), IsIso (δᵣ H m c)) :
    H.RightLinear C where
  μᵣ m c := @inv _ _ _ _ (δᵣ H m c) (h m c)
  μᵣ_naturality_right m {c c'} f := by
    have := h m c; have := h m c'
    simp [← cancel_epi (δᵣ H m c), ← δᵣ_naturality_right_assoc]
  μᵣ_naturality_left {m m'} f c := by
    have := h m c; have := h m' c
    simp [← cancel_epi (δᵣ H m c), ← δᵣ_naturality_left_assoc]
  μᵣ_associativity m c c' := by
    have := h m (c ⊗ c'); have := h m c; have := h (m ⊙ᵣ c) c'
    rw [← cancel_epi (δᵣ H m (c ⊗ c')), reassoc_of% δᵣ_associativity H m c c']
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc]
  μᵣ_unitality m := by
    have := h m (𝟙_ C)
    simp [← cancel_epi (δᵣ H m (𝟙_ C))]
  μᵣ_comp_δᵣ m c := by
    have := h m c
    simp
  δᵣ_comp_μᵣ m c := by
    have := h m c
    simp

end Oplax

end Canon
