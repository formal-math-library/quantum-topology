import Canon.Other.Proofs.Category.RightModule.Action
import Canon.Other.Proofs.Category.SeparableAlgebra
import Canon.Other.Proofs.HigherCategory.TensorMorita.Dualizable
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Separable module categories and separable tensor categories

A finite module category is separable if it is the category of modules over a separable algebra
object; a finite tensor category is separable if it is semisimple and is separable as a bimodule
category between its Deligne product with its monoidal opposite and vector spaces.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k]

/-- A left `C`-module category `M` is separable if it is equivalent, as a linear module category,
to the right modules in `C` over a separable algebra object of `C`.


-/
def IsSeparableLeftModuleCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [Linear k C] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] : Prop :=
  ∃ (A : C) (_ : MonObj A), IsSeparableAlgebraObject A ∧
    ∃ (e : M ≌ RightModule A) (_ : e.functor.LeftLinear C)
      (_ : (e.functor ⋙ RightModule.forget A).Additive),
      (e.functor ⋙ RightModule.forget A).Linear k

/-- A right `D`-module category `M` is separable if it is equivalent, as a linear module category,
to the left modules in `D` over a separable algebra object of `D`.


-/
def IsSeparableRightModuleCategory (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction D M] : Prop :=
  letI : MonoidalLeftAction Dᴹᵒᵖ M := MonoidalLeftAction.monoidalOppositeLeftAction D M
  ∃ (A : Dᴹᵒᵖ) (_ : MonObj A), IsSeparableAlgebraObject A ∧
    ∃ (e : M ≌ RightModule A) (_ : e.functor.LeftLinear Dᴹᵒᵖ)
      (_ : (e.functor ⋙ RightModule.forget A ⋙ unmopFunctor D).Additive),
      (e.functor ⋙ RightModule.forget A ⋙ unmopFunctor D).Linear k

variable {k}

/-- A finite bimodule category is separable if it is separable as a left module category and as
a right module category.


-/
def FiniteBimoduleCat.IsSeparable {C D : FiniteTensorCat.{w, v, u} k}
    (M : FiniteBimoduleCat.{w, v, u} k C.carrier D.carrier) : Prop :=
  IsSeparableLeftModuleCategory k C.carrier M.carrier ∧
    IsSeparableRightModuleCategory k D.carrier M.carrier

/-- A finite tensor category `C` is separable if it is semisimple and, seen as a bimodule category
between the Deligne product of `C` with its monoidal opposite and vector spaces, separable.


-/
def IsSeparableTensorCategory (C : FiniteTensorCat.{w, w, w + 1} k) : Prop :=
  IsSemisimpleCategory C.carrier ∧
    ∃ (P : FiniteTensorCat.{w, w, w + 1} k) (box : C.carrier × C.carrierᴹᵒᵖ ⥤ P.carrier)
      (hbox : box.Monoidal),
      IsDeligneProduct k (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor C.carrier) ⋙ box)) ∧
        ∃ M : FiniteBimoduleCat.{w, w, w + 1} k P.carrier (FiniteTensorCat.vect k).carrier,
          @IsFlipToLeft k _ C C P box hbox (FiniteTensorCat.regularBimodule k C) M ∧
            M.IsSeparable

end Canon
