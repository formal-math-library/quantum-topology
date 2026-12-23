import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Exact pairings under monoidal functors

A strong monoidal functor carries an exact pairing to an exact pairing, and exact pairings in two
categories give one in their product, so a product of rigid categories is rigid.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The image of an exact pairing under a strong monoidal functor. -/
@[implicit_reducible]
def mapExactPairing (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  coevaluation_evaluation' := by
    have h := congrArg F.map (coevaluation_evaluation X Y)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_rightUnitor,
      Functor.Monoidal.map_leftUnitor_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc] at h
    replace h := congrArg (μ F Y (𝟙_ C) ≫ ·) h
    replace h := congrArg (· ≫ δ F (𝟙_ C) Y) h
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id] at h
    replace h := congrArg (F.obj Y ◁ ε F ≫ ·) h
    replace h := congrArg (· ≫ η F ▷ F.obj Y) h
    simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp] at h ⊢
    refine h.trans ?_
    simp
  evaluation_coevaluation' := by
    have h := congrArg F.map (evaluation_coevaluation X Y)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_associator, Functor.Monoidal.map_leftUnitor,
      Functor.Monoidal.map_rightUnitor_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc] at h
    replace h := congrArg (μ F (𝟙_ C) X ≫ ·) h
    replace h := congrArg (· ≫ δ F X (𝟙_ C)) h
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id] at h
    replace h := congrArg (ε F ▷ F.obj X ≫ ·) h
    replace h := congrArg (· ≫ F.obj X ◁ η F) h
    simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp] at h ⊢
    refine h.trans ?_
    simp

/-- A pair of exact pairings pairs the pairs. -/
@[implicit_reducible]
def prodExactPairing (X X' : C) (Y Y' : D) [ExactPairing X X'] [ExactPairing Y Y'] :
    ExactPairing (X, Y) (X', Y') where
  coevaluation' := Prod.mkHom (η_ X X') (η_ Y Y')
  evaluation' := Prod.mkHom (ε_ X X') (ε_ Y Y')

/-- A product of rigid monoidal categories is rigid. -/
@[implicit_reducible]
def prodRigidCategory [RigidCategory C] [RigidCategory D] : RigidCategory (C × D) where
  rightDual p := { rightDual := (p.1ᘁ, p.2ᘁ), exact := prodExactPairing p.1 p.1ᘁ p.2 p.2ᘁ }
  leftDual p := { leftDual := (ᘁp.1, ᘁp.2), exact := prodExactPairing (ᘁp.1) p.1 (ᘁp.2) p.2 }

end Canon
