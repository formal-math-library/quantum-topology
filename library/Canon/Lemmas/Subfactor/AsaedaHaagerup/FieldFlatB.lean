/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldTable

/-!
# The flat field of the Asaeda–Haagerup connection: the equations, part B

The intertwining equations `Subfactor.AsaedaHaagerup.FlatAtPair a a'` of the field of
`Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldTable` at the pairs of adjacent vertices `a`, `a'` of
the first graph with `a` among `11, 4`, checked by evaluation in `ℤ[√17]`.
-/

namespace Subfactor

namespace AsaedaHaagerup

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(11, 5)`. -/
theorem flatAtPair_11_5 : FlatAtPair (11 : Fin 15) (5 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(11, 12)`. -/
theorem flatAtPair_11_12 : FlatAtPair (11 : Fin 15) (12 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(4, 3)`. -/
theorem flatAtPair_4_3 : FlatAtPair (4 : Fin 15) (3 : Fin 15) := by
  decide +kernel

/-- The flatness condition `FlatAtPair` holds at the pair of vertices `(4, 5)`. -/
theorem flatAtPair_4_5 : FlatAtPair (4 : Fin 15) (5 : Fin 15) := by
  decide +kernel

end AsaedaHaagerup

end Subfactor
