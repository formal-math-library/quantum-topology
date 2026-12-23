/-
The loop parts of a series beside the wheels element.
-/
import Canon.Jacobi.LoopPart
import Canon.Jacobi.Wheeling
import Canon.Lemmas.Jacobi.WheelGraph
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.SkeinStructure.LoopExpansion.LogLoops

/-!
# The loop parts of the wheels of the unknot

A wheel has one loop.

## Main results

* `SkeinStructure.LoopExpansion.loopComponent_wheel_succ`: a wheel has one loop.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace

variable {k : Type*} [Field k] [CharZero k]

/-- A wheel with spokes is connected and has one loop. -/
theorem loopComponent_wheel_succ (n d : ℕ) :
    loopComponent k n (wheel k (d + 1)) = if n = 1 then wheel k (d + 1) else 0 := by
  classical
  rw [wheel, loopComponent_of]
  have hc : (wheelDiagram (d + 1)).graph.Connected := wheelGraph_connected d
  have hV : Fintype.card (wheelDiagram (d + 1)).V = d + 1 := Fintype.card_fin _
  have hL : Fintype.card (wheelDiagram (d + 1)).L = d + 1 := Fintype.card_fin _
  by_cases h : n = 1
  · rw [if_pos h, if_pos ⟨hc, by omega⟩]
  · rw [if_neg h, if_neg fun hD => h (by have := hD.2; omega)]

end SkeinStructure.LoopExpansion
