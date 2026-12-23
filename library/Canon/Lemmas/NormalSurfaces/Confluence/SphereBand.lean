/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Bands
import Canon.Lemmas.NormalSurfaces.Pattern.BandMove
import Canon.Lemmas.NormalSurfaces.Pattern.FlagBandSplit

/-!
# Good bands keep spheres

A band between crossings that lie on one curve or in different components carries a union of
spheres to a union of spheres, and so does moving an end.

* `NormalSurfaces.State.IsGoodBand.isSpherical`: good bands keep spheres.
* `NormalSurfaces.State.Similar.isSpherical`: similar states.

This file contains lemmas and auxiliary definitions only.
-/

open StateCircles FlagSurface

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- The second crossing of a band lies in the face of the first. -/
theorem IsBandBy.faceSlot_eq {φ ψ : Q.Crossing} (h : IsBandBy Q R φ ψ) :
    ψ.faceSlot = φ.faceSlot :=
  Prod.ext h.tetrahedron_eq h.face_eq

/-- A band between crossings that can be joined keeps spheres. -/
theorem IsBandBy.isSpherical [Finite τ] {φ ψ : Q.Crossing} (h : IsBandBy Q R φ ψ)
    (hj : Joinable φ ψ) (hQ : Q.IsSpherical) : R.IsSpherical :=
  h.band.isSpherical_of_facing rfl h.faceSlot_eq h.band.rel_left h.band.rel_right h.facing hQ hj

/-- **Good bands keep spheres.** -/
theorem IsGoodBand.isSpherical [Finite τ] (h : Q.IsGoodBand R) (hQ : Q.IsSpherical) :
    R.IsSpherical :=
  let ⟨_, _, hb, hj⟩ := h
  hb.isSpherical hj hQ

/-- **Passing to a similar state keeps spheres.** -/
theorem Similar.isSpherical [Finite τ] (h : Q.Similar R) (hQ : Q.IsSpherical) : R.IsSpherical := by
  rcases h with h | h | ⟨P, hP, rfl⟩
  · exact h.isSpherical hQ
  · exact R.isSpherical_dual_iff.1 (h.isSpherical (Q.isSpherical_dual_iff.2 hQ))
  · exact hP.isSpherical_iff.2 hQ

variable {φ ψ : Q.Crossing}

/-- Two crossings stand on one curve exactly when they do so in the other order of the flips. -/
theorem sameCurve_comm :
    circleSetoid Q.endPerm Q.sidePerm φ ψ ↔ circleSetoid Q.sidePerm Q.endPerm φ ψ := by
  rw [Contraction.circleSetoid_comm]

end NormalSurfaces.State
