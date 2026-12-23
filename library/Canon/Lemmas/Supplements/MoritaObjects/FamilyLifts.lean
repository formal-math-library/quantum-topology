/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.SlicePowerMap
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Mathlib.CategoryTheory.Elements

/-!
# Lifts of a family of diagrams

Let `F` be a family of maps from the nerve of the opposite of `Δⁿ` to `B` with parameters in `X`.
Over a simplex of `X` and an object `I` of `Δⁿ` it restricts to a map from the simplex times the
nerve of the opposite of `Δⁿ_{/I}`.  The lifts of these maps along a map `q` to `B` form an `n`-uple
simplicial space for every simplex of `X`.

## Main definitions

* `Supplements.familyShapes`: the simplices times the nerves, over the parameters and `Δⁿ`.
* `Supplements.liftsOver q`: the spaces of lifts along a map.
* `Supplements.liftFamilies F q`: the lifts of the members of a family.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat InfinityCat

noncomputable section

namespace Supplements

variable (X : SSet.{u}) (n : ℕ)

/-- The simplices of the parameters times the nerves of the opposites of the categories over the
objects of `Δⁿ`. -/
def familyShapes : X.Elements × (Fin n → SimplexCategory)ᵒᵖ ⥤ (Over (X ⊗ NDelta.{u} n))ᵒᵖ where
  obj a := op (Over.mk (SSet.yonedaEquiv.symm a.1.2 ⊗ₘ NDelta.overProj a.2.unop))
  map {a b} f := Quiver.Hom.op (Over.homMk
    (U := Over.mk (SSet.yonedaEquiv.symm b.1.2 ⊗ₘ NDelta.overProj b.2.unop))
    (V := Over.mk (SSet.yonedaEquiv.symm a.1.2 ⊗ₘ NDelta.overProj a.2.unop))
    (SSet.stdSimplex.map f.1.1.unop ⊗ₘ NDelta.overMap f.2.unop) (by
      refine (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg (· ⊗ₘ NDelta.overProj b.2.unop) ?_)
      exact (SSet.yonedaEquiv_symm_naturality_left f.1.1.unop a.1.2).trans
        (congrArg SSet.yonedaEquiv.symm f.1.2)))
  map_id a := by
    refine congrArg Quiver.Hom.op (Over.OverMorphism.ext ?_)
    exact (congrArg₂ (· ⊗ₘ ·) (SSet.stdSimplex.map_id _) (NDelta.overMap_id _)).trans
      (id_tensorHom_id _ _)
  map_comp f g := by
    refine congrArg Quiver.Hom.op (Over.OverMorphism.ext ?_)
    exact (congrArg₂ (· ⊗ₘ ·) (SSet.stdSimplex.map_comp _ _) (NDelta.overMap_comp _ _)).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm

variable {X n} {B E : SSet.{u}}

/-- The spaces of lifts along a map. -/
def liftsOver (q : E ⟶ B) : (Over B)ᵒᵖ ⥤ SSet.{u} where
  obj A := mapOver A.unop.hom q
  map f := mapOver.precomp f.unop.left (Over.w f.unop) q
  map_id A := SSet.precomp_id A.unop (Over.mk q)
  map_comp f g := SSet.precomp_comp g.unop f.unop (Over.mk q)

/-- The spaces of lifts of the members of a family of diagrams along a map. -/
def liftFamilies (F : X ⊗ NDelta.{u} n ⟶ B) (q : E ⟶ B) : X.Elements ⥤ NUpleSimplicialSpace.{u} n :=
  Functor.curry.obj (familyShapes X n ⋙ (Over.map F).op ⋙ liftsOver q)

end Supplements

end
