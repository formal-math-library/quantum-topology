import Canon.Other.Proofs.Category.IndFusion
import Canon.Other.Proofs.Lemmas.Category.Action.Dual
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.IsoApp

/-!
# Lax linear functors over cocomplete multifusion categories

Over a cocomplete multifusion category, a cocontinuous lax or oplax linear functor between
cocontinuous module categories is linear: its comparison morphisms are invertible.
-/

universe w v u

namespace Canon

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsIndMultifusionCategory k C]
  {M : Type u} [Category.{v} M] {N : Type u} [Category.{v} N]
  (G : M ⥤ N) [PreservesColimitsOfSize.{v, v} G]

include k

section Left

variable [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  (hM : ∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionRight C m))
  (hN : ∀ n : N, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionRight C n))

include hM hN

/-- A cocontinuous lax left linear functor has invertible comparisons. -/
theorem isIso_μₗ_of_indFusion [G.LaxLeftLinear C] (c : C) (m : M) : IsIso (μₗ G c m) := by
  have := hM m
  have := hN (G.obj m)
  let τ : MonoidalLeftAction.actionRight C (G.obj m) ⟶
      MonoidalLeftAction.actionRight C m ⋙ G :=
    { app := fun d ↦ μₗ G d m
      naturality := fun _ _ f ↦ μₗ_naturality_left G f m }
  refine IsIndFiniteSemisimple.isIso_app k τ (fun S hS ↦ ?_) c
  obtain ⟨⟨_⟩, ⟨h⟩⟩ := IsIndMultifusionCategory.hasDuals_of_compact (k := k) S
    (IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) S hS)
  exact isIso_μₗ G S m

/-- A cocontinuous oplax left linear functor has invertible comparisons. -/
theorem isIso_δₗ_of_indFusion [G.OplaxLeftLinear C] (c : C) (m : M) : IsIso (δₗ G c m) := by
  have := hM m
  have := hN (G.obj m)
  let τ : MonoidalLeftAction.actionRight C m ⋙ G ⟶
      MonoidalLeftAction.actionRight C (G.obj m) :=
    { app := fun d ↦ δₗ G d m
      naturality := fun _ _ f ↦ δₗ_naturality_left G f m }
  refine IsIndFiniteSemisimple.isIso_app k τ (fun S hS ↦ ?_) c
  obtain ⟨⟨h⟩, ⟨_⟩⟩ := IsIndMultifusionCategory.hasDuals_of_compact (k := k) S
    (IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) S hS)
  exact isIso_δₗ G S m

end Left

section Right

variable [MonoidalRightAction C M] [MonoidalRightAction C N]
  (hM : ∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft C m))
  (hN : ∀ n : N, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft C n))

include hM hN

/-- A cocontinuous lax right linear functor has invertible comparisons. -/
theorem isIso_μᵣ_of_indFusion [G.LaxRightLinear C] (m : M) (c : C) : IsIso (μᵣ G m c) := by
  have := hM m
  have := hN (G.obj m)
  let τ : MonoidalRightAction.actionLeft C (G.obj m) ⟶
      MonoidalRightAction.actionLeft C m ⋙ G :=
    { app := fun d ↦ μᵣ G m d
      naturality := fun _ _ f ↦ μᵣ_naturality_right G m f }
  refine IsIndFiniteSemisimple.isIso_app k τ (fun S hS ↦ ?_) c
  obtain ⟨⟨h⟩, ⟨_⟩⟩ := IsIndMultifusionCategory.hasDuals_of_compact (k := k) S
    (IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) S hS)
  exact isIso_μᵣ_of_hasLeftDual G m S

/-- A cocontinuous oplax right linear functor has invertible comparisons. -/
theorem isIso_δᵣ_of_indFusion [G.OplaxRightLinear C] (m : M) (c : C) : IsIso (δᵣ G m c) := by
  have := hM m
  have := hN (G.obj m)
  let τ : MonoidalRightAction.actionLeft C m ⋙ G ⟶
      MonoidalRightAction.actionLeft C (G.obj m) :=
    { app := fun d ↦ δᵣ G m d
      naturality := fun _ _ f ↦ δᵣ_naturality_right G m f }
  refine IsIndFiniteSemisimple.isIso_app k τ (fun S hS ↦ ?_) c
  obtain ⟨⟨_⟩, ⟨h⟩⟩ := IsIndMultifusionCategory.hasDuals_of_compact (k := k) S
    (IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) S hS)
  exact isIso_δᵣ_of_hasRightDual G m S

end Right

end Canon
