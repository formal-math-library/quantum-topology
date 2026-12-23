/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Bands
import Canon.Lemmas.NormalSurfaces.Pattern.BandMove
import Canon.Lemmas.NormalSurfaces.Pattern.FlagReplace
import Canon.Lemmas.NormalSurfaces.Pattern.MoveSpherical

/-!
# Pairs of crossings after filling runs

The surface after filling runs is the surface sewn at their ends: its components and curves, read
on the crossings that survive.

* `NormalSurfaces.State.IsRunFamily.componentSetoid_unfill_iff`, `sameCurve_unfill_iff`: the
  components and curves after filling.

This file contains lemmas and auxiliary definitions only.
-/

open Relation StateCircles FlagSurface

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N} [Finite τ]

namespace IsRunFamily

variable {P : τ → Set (Point N)} (h : Q.IsRunFamily P) {x y : (Q.fill P h.glue).Crossing}
include h

/-- The components after filling are those of the sewn surface. -/
theorem componentSetoid_unfill_iff :
    (Q.fill P h.glue).componentSetoid x y ↔
      flagSetoid Q.endPerm h.sewPerm Q.sheetPerm (h.unfill x) (h.unfill y) :=
  h.isContraction.flag_iff x y

/-- The curves after filling are those of the sewn surface. -/
theorem sameCurve_unfill_iff :
    circleSetoid (Q.fill P h.glue).endPerm (Q.fill P h.glue).sidePerm x y ↔
      circleSetoid Q.endPerm h.sewPerm (h.unfill x) (h.unfill y) :=
  h.isContraction.circle_iff x y

omit [Finite τ] in
/-- The places at which sewing differs from changing the side. -/
theorem sidePerm_ne_sewPerm_iff_ends {φ : Q.Crossing} (hφ : φ.far ∈ P φ.tetrahedron)
    (hends : ∀ χ : Q.Crossing, χ.far ∈ P χ.tetrahedron →
      circleSetoid Q.sheetPerm Q.sidePerm φ χ ∨ circleSetoid Q.sheetPerm Q.sidePerm (h.sew φ) χ)
    (χ : Q.Crossing) : Q.sidePerm χ ≠ h.sewPerm χ ↔
      circleSetoid Q.sheetPerm Q.sidePerm φ χ ∨
        circleSetoid Q.sheetPerm Q.sidePerm (h.sewPerm φ) χ :=
  (h.sidePerm_ne_sewPerm_iff χ).trans ⟨hends χ, fun e => e.elim
    (fun e' => (h.far_mem_iff_of_circle e').1 hφ)
    fun e' => (h.far_mem_iff_of_circle e').1 ((h.sew_far_mem_iff φ).2 hφ)⟩

end IsRunFamily

end NormalSurfaces.State
