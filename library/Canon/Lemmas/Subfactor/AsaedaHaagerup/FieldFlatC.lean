/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldTable

/-!
# The flat field of the Asaeda–Haagerup connection: the equations, part C

The intertwining equations `Subfactor.AsaedaHaagerup.FlatAtPair a a'` of the field of
`Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldTable` at the pairs of adjacent vertices `a`, `a'` of
the first graph with `a` among `12, 6, 7`, checked by evaluation in `ℤ[√17]`.
-/

namespace Subfactor

namespace AsaedaHaagerup

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(12, 11)`. -/
theorem flatAtPair_12_11 : FlatAtPair (12 : Fin 15) (11 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(12, 13)`. -/
theorem flatAtPair_12_13 : FlatAtPair (12 : Fin 15) (13 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(12, 14)`. -/
theorem flatAtPair_12_14 : FlatAtPair (12 : Fin 15) (14 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(6, 5)`. -/
theorem flatAtPair_6_5 : FlatAtPair (6 : Fin 15) (5 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(6, 7)`. -/
theorem flatAtPair_6_7 : FlatAtPair (6 : Fin 15) (7 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(7, 6)`. -/
theorem flatAtPair_7_6 : FlatAtPair (7 : Fin 15) (6 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(7, 8)`. -/
theorem flatAtPair_7_8 : FlatAtPair (7 : Fin 15) (8 : Fin 15) := by
  decide +kernel

end AsaedaHaagerup

end Subfactor
