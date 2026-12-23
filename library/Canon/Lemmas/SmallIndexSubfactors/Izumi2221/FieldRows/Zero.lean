/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.FieldTable

/-!
# The intertwining equations of the `2221` field: rows 0 to 7

The equations are checked by evaluation in the form of
`SmallIndexSubfactors.Izumi2221.IntertwinesOnLists`, eight rows at a time, which bounds the memory.
-/

namespace SmallIndexSubfactors

namespace Izumi2221

/-- The equations of the rows 0 to 7. -/
theorem intertwines_rows_zero :
    (∀ i : Fin 32, 0 ≤ i.1 → i.1 < 4 → ∀ j, Intertwines i j) ∧
      ∀ i : Fin 32, 4 ≤ i.1 → i.1 < 8 → ∀ j, Intertwines i j := by
  have h : ∀ i : Fin 32, 0 ≤ i.1 → i.1 < 8 → ∀ j, IntertwinesOnLists i j := by
    decide +kernel
  exact ⟨fun i h₁ h₂ j => intertwines_of_onLists (h i h₁ (by omega) j),
    fun i h₁ h₂ j => intertwines_of_onLists (h i (by omega) h₂ j)⟩

end Izumi2221

end SmallIndexSubfactors
