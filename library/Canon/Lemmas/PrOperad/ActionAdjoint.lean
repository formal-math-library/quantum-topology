/-
The action of a monoidal category on an object of a locally presentable module category is a
left adjoint.
-/
import Canon.Lemmas.CategoryTheory.Presentable.AdjointFunctor
import Canon.PrTensor.OperadPairs
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The action on an object of a module category is a left adjoint

Let `A` be a monoidal category acting on the right on a category `M`, both locally presentable
and `k`-linear, the action being cocontinuous in each variable.  For every object `O` of `M`
the functor `a ↦ O ⊙ᵣ a` from `A` to `M` preserves small colimits, and so it is a left adjoint by
the adjoint functor theorem for locally presentable categories.  Its right adjoint is the
internal Hom out of `O`, with values in `A`.

## Main results

* `PrTensor.isLeftAdjoint_of_preservesColimits`: a functor between locally presentable
  `k`-linear categories which preserves small colimits is a left adjoint.
* `PrTensor.isLeftAdjoint_actionLeft`: the functor `a ↦ O ⊙ᵣ a` of a cocontinuous action is a
  left adjoint.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace PrTensor

variable {k : Type w} [CommRing k]

/-- A functor between locally presentable `k`-linear categories which preserves small colimits
is a left adjoint. -/
theorem isLeftAdjoint_of_preservesColimits {C D : Pr.{w, w, w+1} k}
    (F : C.carrier ⥤ D.carrier) [PreservesColimitsOfSize.{w, w} F] : F.IsLeftAdjoint :=
  have := C.isLocallyPresentable
  F.isLeftAdjoint_of_isLocallyPresentable

/-- For a right action of a monoidal category `A` on a category `M`, both locally presentable
and `k`-linear, which is cocontinuous and linear in each variable, and an object `O` of `M`, the
functor `a ↦ O ⊙ᵣ a` from `A` to `M` is a left adjoint. -/
theorem isLeftAdjoint_actionLeft (A M : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    [MonoidalRightAction A.carrier M.carrier]
    (h : IsCocontinuousMultilinear k
      (PrOp.Fam.uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
    (O : M.carrier) : (MonoidalRightAction.actionLeft A.carrier O).IsLeftAdjoint :=
  have := (PrOp.Fam.obj_of_isCocontinuousMultilinear
    (MonoidalRightAction.curriedAction A.carrier M.carrier).flip h O).2.2
  isLeftAdjoint_of_preservesColimits (C := A) (D := M) _

end PrTensor
