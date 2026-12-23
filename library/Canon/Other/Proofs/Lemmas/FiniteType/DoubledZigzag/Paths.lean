import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Basic

/-!
# The circle of nested turns

Two nested caps and two nested cups on four strands form one circle.

## Main definitions

* `Canon.FiniteType.nestedTurnsPath`: that circle.
-/

noncomputable section

namespace Canon.FiniteType

open Gluing

/-- The circle of two nested caps and two nested cups on four strands. -/
def nestedTurnsPath : Fin 1 → List (Fin 4 × Bool) := fun _ =>
  [(3, true), (0, false), (2, true), (1, false)]

/-- Each strand of the nested turns is used once. -/
theorem isGluing_nestedTurnsPath : IsGluing nestedTurnsPath := by
  intro s
  fin_cases s <;> rfl

end Canon.FiniteType
