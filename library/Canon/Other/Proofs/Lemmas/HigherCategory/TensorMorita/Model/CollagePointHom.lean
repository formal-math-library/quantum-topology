import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageHom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageBundled
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollagePoint
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Morphisms of collages on one point

A monoidal equivalence of coded tensor categories is a morphism of their collages on `[0]` and a
monoidal transformation an icon, and every collage on `[0]` is that of its diagonal category.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial
open Functor.LaxMonoidal Functor.Monoidal

namespace Canon.Collage

universe w

variable {k : Type w} [Field k]

/-- A collage on `[0]` is the collage of its diagonal category. -/
theorem eq_point (B : CollageData k ⦋0⦌) :
    letI := B.monoidal 0
    letI := B.monoidalPreadditive 0
    letI := B.monoidalLinear 0
    haveI : ∀ X : B.Cell 0 0 le_rfl, PreservesFiniteColimits (tensorLeft X) :=
      fun X ↦ (B.rightExactLinear_left le_rfl le_rfl X).preservesFiniteColimits
    haveI : ∀ X : B.Cell 0 0 le_rfl, PreservesFiniteColimits (tensorRight X) :=
      fun X ↦ (B.rightExactLinear_right le_rfl le_rfl X).preservesFiniteColimits
    B = point (B.hom 0 0 le_rfl) := by
  refine ext_of_heq (fun i j h ↦ ?_) (fun {i j l} h h' ↦ ?_) (fun i ↦ ?_)
    (fun {i j l p} h h' h'' ↦ ?_) (fun {i j} h ↦ ?_) fun {i j} h ↦ ?_
  · fin_cases i; fin_cases j; rfl
  · fin_cases i; fin_cases j; fin_cases l; exact HEq.rfl
  · fin_cases i; exact HEq.rfl
  · fin_cases i; fin_cases j; fin_cases l; fin_cases p; exact HEq.rfl
  · fin_cases i; fin_cases j; exact HEq.rfl
  · fin_cases i; fin_cases j; exact HEq.rfl

variable {A B : FiniteCode k} [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : A.Obj, PreservesFiniteColimits (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : B.Obj, PreservesFiniteColimits (tensorRight X)]

/-- The morphism of collages of a monoidal equivalence. -/
def pointMap (F : A.Obj ⥤ B.Obj) [F.Monoidal] [F.IsEquivalence]
    (hF : IsRightExactLinear k F) : CollageHom (point A) (point B) where
  app _ _ _ := F
  rightExactLinear _ _ _ := hF
  isEquivalence _ := inferInstanceAs F.IsEquivalence
  μ _ _ X Y := μIso F X Y
  ε _ := εIso F
  μ_naturality_left _ _ _ _ f Y := μ_natural_left F f Y
  μ_naturality_right _ _ X _ _ g := μ_natural_right F X g
  μ_assoc _ _ _ X Y Z := Functor.LaxMonoidal.associativity F X Y Z
  μ_lu _ X := (Functor.LaxMonoidal.left_unitality F X).symm
  μ_ru _ X := (Functor.LaxMonoidal.right_unitality F X).symm

end Canon.Collage

end
