/-
The ideals of a monoidal category on which modified traces live.
-/
import Canon.CategoryTheory.Monoidal.Spherical.TraceIdeal
import Canon.ModifiedTrace

/-!
# Ideals of monoidal categories

A class of objects closed under retracts and under products with all objects, on the right and on
the left, is a left ideal that is a right ideal.

## Main results

* `SharedLemmasB.TraceIdeals.isIdeal_iff`: the ideals that carry modified traces are the two-sided
  ideals.
-/

namespace SharedLemmasB.TraceIdeals

open CategoryTheory

universe v u

/-- A class of objects is an ideal in the sense of modified traces exactly when it is a left and a
right ideal. -/
theorem isIdeal_iff {C : Type u} [Category.{v} C] [MonoidalCategory C] {I : ObjectProperty C} :
    ModifiedTrace.IsIdeal I ↔ I.IsIdeal :=
  ⟨fun h =>
      { toIsStableUnderRetracts := h.1
        tensor_left_mem := fun {X} Y hX => (h.2 X Y hX).2
        tensor_right_mem := fun {X} Y hX => (h.2 X Y hX).1 },
    fun h => ⟨h.toIsStableUnderRetracts, fun _ Y hX =>
      ⟨h.tensor_right_mem Y hX, h.tensor_left_mem Y hX⟩⟩⟩

end SharedLemmasB.TraceIdeals
