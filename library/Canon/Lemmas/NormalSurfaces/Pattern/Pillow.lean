/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.BandMove

/-!
# States that change on one side of a face

Thicken each face into a lens: the arcs of the two tetrahedra at a face are then two pairings of
one set of crossings, and the lens carries the polygons that alternate between them.  Every arc
becomes a side of two polygons, so the flags double.  Half of a band changes the pairing on one
side of a face only, and what lies between a state and its band is a surface of this kind.

* `NormalSurfaces.FlagMove.pillowEnd`, `pillowSide`, `pillowSheet`: the doubled flags.
* `NormalSurfaces.State.halfEnd`: the ends of one state with those of another in one face.
* `NormalSurfaces.State.IsHalfSpherical`: the surface between two states is a union of spheres.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv

namespace NormalSurfaces

namespace FlagMove

variable {Φ : Type*}

/-- The ends of doubled flags: both copies change alike. -/
def pillowEnd (μ : Perm Φ) : Perm (Φ × Bool) :=
  μ.prodCongr (Equiv.refl Bool)

/-- The sides of doubled flags: one copy changes the side, the other the sheet. -/
def pillowSide (r₁ r₂ : Perm Φ) : Perm (Φ × Bool) :=
  prodCongrLeft fun b => bif b then r₂ else r₁

/-- The sheets of doubled flags: the copies are exchanged. -/
def pillowSheet : Perm (Φ × Bool) :=
  (Equiv.refl Φ).prodCongr (Function.Involutive.toPerm not Bool.not_not)

end FlagMove

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

open scoped Classical in
/-- The ends of `Q` with those of `R` in the face `f`, on this side of it only. -/
noncomputable def halfEnd (h : R.pts = Q.pts) (f : τ × Fin 4) : Perm Q.Crossing :=
  Function.Involutive.toPerm
    (fun φ => if φ.faceSlot = f then endPermOf h φ else Q.endPerm φ) fun φ => by
    by_cases hφ : φ.faceSlot = f
    · have hε : (endPermOf h φ).faceSlot = f :=
        ((crossingCongr h φ).faceSlot_endFlip).trans hφ
      simp only [if_pos hφ, if_pos hε]
      exact (crossingCongr h).injective (by
        rw [crossingCongr_endPermOf, crossingCongr_endPermOf]
        exact R.isFlagSurface.invol₀ _)
    · have hε : (Q.endPerm φ).faceSlot ≠ f := fun e => hφ (φ.faceSlot_endFlip ▸ e)
      simp only [if_neg hφ, if_neg hε]
      exact Q.isFlagSurface.invol₀ φ

/-- In the changed face the ends are those of the second state. -/
theorem halfEnd_of_eq (h : R.pts = Q.pts) {f : τ × Fin 4} {φ : Q.Crossing}
    (hφ : φ.faceSlot = f) : halfEnd h f φ = endPermOf h φ := by
  classical
  exact if_pos hφ

/-- Elsewhere the ends are those of the first state. -/
theorem halfEnd_of_ne (h : R.pts = Q.pts) {f : τ × Fin 4} {φ : Q.Crossing}
    (hφ : φ.faceSlot ≠ f) : halfEnd h f φ = Q.endPerm φ := by
  classical
  exact if_neg hφ

/-- The surface of `Q` changed to `R` on one side of the face `f` is a union of spheres. -/
def IsHalfSpherical (Q R : State g N) (f : τ × Fin 4) : Prop :=
  ∃ h : R.pts = Q.pts, FlagMove.IsSpherical (FlagMove.pillowEnd (halfEnd h f))
    (FlagMove.pillowSide Q.sidePerm Q.sheetPerm) FlagMove.pillowSheet

end State

end NormalSurfaces
