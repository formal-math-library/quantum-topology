/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FiniteTypeFoundations.SymplecticJacobi
import Canon.Jacobi.Connected

/-!
# Connected diagrams with fixed legs and with coloured legs

The connected part of the space of graphs with a fixed set of legs and the connected part of the
space of symplectic Jacobi diagrams are spanned by the same connected graphs.  Colouring the legs
carries the first onto the second.
-/

namespace SharedLemmasB.ColouredConnectedDiagrams

open FiniteTypeFoundations.SymplecticJacobi

variable {H : Type} [AddCommGroup H] [Module ℚ H]

/-- Colouring the legs carries the connected part of the space of graphs to connected diagrams. -/
theorem map_connSubmodule_le {m : ℕ} (c : Fin m → H) :
    (Jacobi.connSubmodule ℚ (Fin m)).map (Space.ofSpace c) ≤ Space.connected H := by
  rw [Jacobi.connSubmodule, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨n, D, hD, rfl⟩, rfl⟩
  rw [Space.ofSpace_of]
  exact Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨m, D, c, hD, rfl⟩)

/-- **The connected symplectic Jacobi diagrams** are the connected graphs with fixed legs, in all
colours. -/
theorem connected_eq_iSup : Space.connected H =
    ⨆ (m : ℕ) (c : Fin m → H), (Jacobi.connSubmodule ℚ (Fin m)).map (Space.ofSpace c) := by
  refine le_antisymm (iSup_le fun k => Submodule.span_le.2 ?_)
    (iSup_le fun m => iSup_le fun c => map_connSubmodule_le c)
  rintro _ ⟨m, D, c, hD, rfl⟩
  exact Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem c
    ⟨_, Submodule.subset_span ⟨k, D, hD, rfl⟩, Space.ofSpace_of c k D⟩)

end SharedLemmasB.ColouredConnectedDiagrams
