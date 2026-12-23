import Canon.Lemmas.StandardForms.AnySize.CounitCells
import Canon.Lemmas.StandardForms.AnySize.CounitSmall

/-!
# Counits of adjunctions on two objects are counits, in any universe

The counit of an adjunction in the full sub-(∞,2)-category on two objects is a counit in the sense
of `StandardForms.AnySize.IsCounitArrow`, without any identification of composable pairs.

## Main results

* `StandardForms.AnySize.isCounitArrow_counit`
* `StandardForms.AnySize.isCounitArrow_degenerate`: identities are adjoint to themselves.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat

namespace StandardForms.AnySize

variable (Y : NUpleSimplicialSpace.{w} 2) (hY : IsCompleteNFoldSegal Y)

/-- The counit of an adjunction is a counit for the first triangle of the adjunction: no
identification is needed. -/
theorem isCounitArrow_counit {a : ULift.{w} (Fin 2) → Y.Obj}
    {ω : (((onObjects Y a) _⦋4⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow ((onObjects Y a) _⦋1⦌)}
    (h : IsTwoDualizableObject.IsAdjunctionCellOf (onObjects Y a) ω η ε) :
    IsCounitArrow Y hY ((((onObjects.forget Y a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (triangleOf (onObjects Y a) ω 0 1 2)) (ε.map ((onObjects.forget Y a).app (op ⦋1⦌))) :=
  (isCounitArrow_iff_exists_isCounitOver hY).2 ⟨a, isCounitOver_counit Y hY h⟩

/-- The identity of the identity of an object is the counit of the adjunction of that identity with
itself. -/
theorem isCounitArrow_degenerate (o : Y.Obj) :
    IsCounitArrow Y hY (degenerateSimplex (pairLevels Y) 2 (degenerateLevelPoint Y o ⦋0⦌))
      (HoArrow.id (degenerateSimplex (pairLevels Y) 1 (degenerateLevelPoint Y o ⦋0⦌))) :=
  (isCounitArrow_iff_exists_isCounitOver hY).2 ⟨_, isCounitOver_degenerate Y o⟩

end StandardForms.AnySize
