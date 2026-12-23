import Canon.Other.Proofs.Category.Frobenius.Basic
import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# Monoidal functors carry Frobenius objects to Frobenius objects

## Main results

* `Canon.IsFrobeniusObj.map`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj CategoryTheory.Obj

namespace Canon

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (X : C) [MonObj X] [ComonObj X]
  [IsFrobeniusObj X]

attribute [local instance] CategoryTheory.Functor.obj.instComonObj

/-- The image of a Frobenius object under a monoidal functor is one. -/
theorem IsFrobeniusObj.map : IsFrobeniusObj (F.obj X) := by
  constructor
  · show (F.obj X) ◁ (F.map Δ[X] ≫ Functor.OplaxMonoidal.δ F X X) ≫ (α_ _ _ _).inv ≫
      (Functor.LaxMonoidal.μ F X X ≫ F.map μ[X]) ▷ F.obj X =
        (Functor.LaxMonoidal.μ F X X ≫ F.map μ[X]) ≫ F.map Δ[X] ≫ Functor.OplaxMonoidal.δ F X X
    have h := congrArg
      (fun t ↦ Functor.LaxMonoidal.μ F X X ≫ F.map t ≫ Functor.OplaxMonoidal.δ F X X)
      (IsFrobeniusObj.comul_right_mul X)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv,
      Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id] at h
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc]
    exact h
  · show (F.map Δ[X] ≫ Functor.OplaxMonoidal.δ F X X) ▷ (F.obj X) ≫ (α_ _ _ _).hom ≫
      (F.obj X) ◁ (Functor.LaxMonoidal.μ F X X ≫ F.map μ[X]) =
        (Functor.LaxMonoidal.μ F X X ≫ F.map μ[X]) ≫ F.map Δ[X] ≫ Functor.OplaxMonoidal.δ F X X
    have h := congrArg
      (fun t ↦ Functor.LaxMonoidal.μ F X X ≫ F.map t ≫ Functor.OplaxMonoidal.δ F X X)
      (IsFrobeniusObj.comul_left_mul X)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id] at h
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc]
    exact h

end Canon
