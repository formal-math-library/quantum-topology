import Canon.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Exact module categories pass along equivalences of module categories

Let `F : N ⥤ M` be a functor between categories with an action of a linear monoidal category
`C`, and suppose that `F` is a module functor: it comes with natural isomorphisms
`c ⊙ₗ F.obj x ≅ F.obj (c ⊙ₗ x)`.

* `TensorCat.actionRightCompIso`: the functor `c ↦ F.obj (c ⊙ₗ x)` is isomorphic to
  `c ↦ c ⊙ₗ F.obj x`.
* `TensorCat.ActionLinear.of_faithful`: if `F` is faithful, additive and linear and the action
  on `M` is bilinear, so is the action on `N`.
* `TensorCat.IsExactModuleCategory.of_equivalence`: if `F` is moreover an equivalence and `M` is
  an exact module category over `C`, so is `N`.
-/

universe w u₂ v₂ u₃ v₁ u₁ v₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

section Action

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- For a module functor `F` and an object `x`, the functor `c ↦ F.obj (c ⊙ₗ x)` is isomorphic
to the functor `c ↦ c ⊙ₗ F.obj x`, by the structure isomorphisms of `F`. -/
def actionRightCompIso (F : N ⥤ M) [F.LeftLinear C] (x : N) :
    actionRight C x ⋙ F ≅ actionRight C (F.obj x) :=
  NatIso.ofComponents (fun c => (μₗIso F c x).symm) fun f => δₗ_naturality_left F f x

end Action

section General

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]

/-- A bilinear action passes backwards along a faithful additive linear module functor. -/
theorem ActionLinear.of_faithful (F : N ⥤ M) [F.Additive] [F.Linear k] [F.LeftLinear C]
    [F.Faithful] [ActionLinear k C M] : ActionLinear k C N where
  add_actionHomLeft f g x := by
    apply F.map_injective
    rw [← cancel_epi (μₗ F _ x), F.map_add, Preadditive.comp_add, ← μₗ_naturality_left,
      ← μₗ_naturality_left, ← μₗ_naturality_left, ActionLinear.add_actionHomLeft (k := k),
      Preadditive.add_comp]
  actionHomRight_add c x y f g := by
    apply F.map_injective
    rw [← cancel_epi (μₗ F c x), F.map_add, Preadditive.comp_add, ← μₗ_naturality_right,
      ← μₗ_naturality_right, ← μₗ_naturality_right, F.map_add,
      ActionLinear.actionHomRight_add (k := k), Preadditive.add_comp]
  smul_actionHomLeft r c c' f x := by
    apply F.map_injective
    rw [← cancel_epi (μₗ F _ x), F.map_smul, Linear.comp_smul, ← μₗ_naturality_left,
      ← μₗ_naturality_left, ActionLinear.smul_actionHomLeft, Linear.smul_comp]
  actionHomRight_smul r c x y f := by
    apply F.map_injective
    rw [← cancel_epi (μₗ F c x), F.map_smul, Linear.comp_smul, ← μₗ_naturality_right,
      ← μₗ_naturality_right, F.map_smul, ActionLinear.actionHomRight_smul, Linear.smul_comp]

/-- An exact module category structure passes along a linear equivalence of categories that
is a module functor. -/
theorem IsExactModuleCategory.of_equivalence (F : N ⥤ M) [F.Additive] [F.Linear k]
    [F.LeftLinear C] [F.IsEquivalence] [IsExactModuleCategory k C M] :
    IsExactModuleCategory k C N := by
  have : F.asEquivalence.functor.Additive := inferInstanceAs F.Additive
  have : F.asEquivalence.functor.Linear k := inferInstanceAs (F.Linear k)
  have : IsLocallyFinite k N := (isLocallyFinite_congr k F.asEquivalence).mpr inferInstance
  have : ActionLinear k C N := ActionLinear.of_faithful (k := k) F
  refine { preservesFiniteLimits_actionRight := fun x => ?_
           preservesFiniteColimits_actionRight := fun x => ?_
           projective_actionObj := fun P x hP => ?_ }
  · have : PreservesFiniteLimits (actionRight C (F.obj x)) :=
      IsModuleCategory.preservesFiniteLimits_actionRight k _
    have : PreservesFiniteLimits (actionRight C x ⋙ F) :=
      preservesFiniteLimits_of_natIso (actionRightCompIso F x).symm
    exact preservesFiniteLimits_of_reflects_of_preserves (actionRight C x) F
  · have : PreservesFiniteColimits (actionRight C (F.obj x)) :=
      IsModuleCategory.preservesFiniteColimits_actionRight k _
    have : PreservesFiniteColimits (actionRight C x ⋙ F) :=
      preservesFiniteColimits_of_natIso (actionRightCompIso F x).symm
    exact preservesFiniteColimits_of_reflects_of_preserves (actionRight C x) F
  · have : Projective (P ⊙ₗ F.obj x) := IsExactModuleCategory.projective_actionObj k P _ hP
    exact F.projective_of_map_projective (Projective.of_iso (μₗIso F P x) inferInstance)

end General

end TensorCat
