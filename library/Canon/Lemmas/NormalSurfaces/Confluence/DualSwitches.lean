/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags
import Canon.Lemmas.NormalSurfaces.Pattern.EdgeSwitches

/-!
# Switches of the other side

The two sides of a state have the same switches along each edge, so the crossings have the same
numbers on both sides.

* `NormalSurfaces.State.switchIndex_crossingDualEquiv`: the number of a crossing on the other side.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N} {t : τ} {p q : Fin 4}

/-- The switches of the two sides are the same. -/
theorem isSwitch_dual_iff {j : ℕ} : Q.dual.IsSwitch t p q j ↔ Q.IsSwitch t p q j := by
  simp only [IsSwitch, mem_dual_pts, not_iff_not]

/-- The other side has the switches of the state. -/
theorem switchesBefore_dual (t : τ) (p q : Fin 4) (j : ℕ) :
    Q.dual.switchesBefore t p q j = Q.switchesBefore t p q j := by
  classical
  exact le_antisymm (Nat.count_mono_left fun i _ => isSwitch_dual_iff.1)
    (Nat.count_mono_left fun i _ => isSwitch_dual_iff.2)

/-- The number of a crossing is the same on both sides. -/
theorem switchIndex_crossingDualEquiv (φ : Q.Crossing) (p q : Fin 4) :
    (Q.crossingDualEquiv φ).switchIndex p q = φ.switchIndex p q := by
  show Q.dual.switchesBefore φ.tetrahedron p q (min (φ.far.1 q) (φ.near.1 q)) = _
  rw [switchesBefore_dual, min_comm]
  rfl

end NormalSurfaces.State
