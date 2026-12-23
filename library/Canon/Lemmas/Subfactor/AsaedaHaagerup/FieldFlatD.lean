/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldTable

/-!
# The flat field of the Asaeda–Haagerup connection: the equations, part D

The intertwining equations `Subfactor.AsaedaHaagerup.FlatAtPair a a'` of the field of
`Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldTable` at the pairs of adjacent vertices `a`, `a'` of
the first graph with `a` among `0, 1, 2, 3, 8, 9, 10, 13, 14`, checked by evaluation in `ℤ[√17]`.
-/

namespace Subfactor

namespace AsaedaHaagerup

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(0, 1)`. -/
theorem flatAtPair_0_1 : FlatAtPair (0 : Fin 15) (1 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(1, 0)`. -/
theorem flatAtPair_1_0 : FlatAtPair (1 : Fin 15) (0 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(1, 2)`. -/
theorem flatAtPair_1_2 : FlatAtPair (1 : Fin 15) (2 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(2, 1)`. -/
theorem flatAtPair_2_1 : FlatAtPair (2 : Fin 15) (1 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(2, 3)`. -/
theorem flatAtPair_2_3 : FlatAtPair (2 : Fin 15) (3 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(3, 2)`. -/
theorem flatAtPair_3_2 : FlatAtPair (3 : Fin 15) (2 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(3, 4)`. -/
theorem flatAtPair_3_4 : FlatAtPair (3 : Fin 15) (4 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(8, 7)`. -/
theorem flatAtPair_8_7 : FlatAtPair (8 : Fin 15) (7 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(8, 9)`. -/
theorem flatAtPair_8_9 : FlatAtPair (8 : Fin 15) (9 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(9, 8)`. -/
theorem flatAtPair_9_8 : FlatAtPair (9 : Fin 15) (8 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(9, 10)`. -/
theorem flatAtPair_9_10 : FlatAtPair (9 : Fin 15) (10 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(10, 9)`. -/
theorem flatAtPair_10_9 : FlatAtPair (10 : Fin 15) (9 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(13, 12)`. -/
theorem flatAtPair_13_12 : FlatAtPair (13 : Fin 15) (12 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(14, 12)`. -/
theorem flatAtPair_14_12 : FlatAtPair (14 : Fin 15) (12 : Fin 15) := by
  decide +kernel

end AsaedaHaagerup

end Subfactor
