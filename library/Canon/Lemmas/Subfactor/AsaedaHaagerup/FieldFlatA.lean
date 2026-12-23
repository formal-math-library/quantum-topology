/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldTable

/-!
# The flat field of the Asaeda–Haagerup connection: the equations, part A

The intertwining equations `Subfactor.AsaedaHaagerup.FlatAtPair a a'` of the field of
`Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldTable` at the pairs of adjacent vertices `a`, `a'` of
the first graph with `a` among `5`, checked by evaluation in `ℤ[√17]`.
-/

namespace Subfactor

namespace AsaedaHaagerup

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(5, 4)`. -/
theorem flatAtPair_5_4 : FlatAtPair (5 : Fin 15) (4 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(5, 6)`. -/
theorem flatAtPair_5_6 : FlatAtPair (5 : Fin 15) (6 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(5, 11)`. -/
theorem flatAtPair_5_11 : FlatAtPair (5 : Fin 15) (11 : Fin 15) := by
  decide +kernel

end AsaedaHaagerup

end Subfactor
