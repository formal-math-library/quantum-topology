/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Bands
import Canon.Lemmas.NormalSurfaces.Pattern.Pillow

/-!
# Flips and reductions

A flip is a band between spherical states, read in either direction, with a union of spheres also
between its two halves.  A bigon fill fills a bigon of either side, and a reduction is a bigon
fill after at most one flip.  All three keep a state among the spherical ones.

* `NormalSurfaces.State.Flip`, `BigonFill`, `Reduction`: the relations.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- A band in either direction between two spherical states, spherical half way. -/
structure Flip (Q R : State g N) : Prop where
  /-- The first state is spherical. -/
  left : Q.IsSpherical
  /-- The second state is spherical. -/
  right : R.IsSpherical
  /-- They differ by a band whose half is spherical. -/
  exists_band : ∃ f p r,
    (IsBandAt Q R f p r ∨ IsBandAt R Q f p r) ∧ IsHalfSpherical Q R f

/-- The second state arises from the first by filling a bigon of the coloured or of the other
side. -/
def BigonFill (Q R : State g N) : Prop :=
  (∃ f p r, Q.IsBigon f p r ∧ R = Q.fillGap f.1 p r) ∨
    ∃ f p r, Q.dual.IsBigon f p r ∧ R.dual = Q.dual.fillGap f.1 p r

/-- A bigon fill after at most one flip. -/
def Reduction (Q R : State g N) : Prop :=
  ∃ Q', (Q' = Q ∨ Flip Q Q') ∧ BigonFill Q' R

/-- A flip keeps the coloured points. -/
theorem Flip.pts_eq {Q R : State g N} (h : Flip Q R) : R.pts = Q.pts :=
  let ⟨_, _, _, _, hR, _⟩ := h.exists_band
  hR

/-- A flip keeps the weight. -/
theorem Flip.weight_eq {Q R : State g N} (h : Flip Q R) : R.weight = Q.weight :=
  weight_eq_of_pts_eq h.pts_eq

/-- A bigon fill is a step. -/
theorem BigonFill.step {Q R : State g N} (h : BigonFill Q R) : Q.Step R :=
  h.imp (fun ⟨f, p, r, hb, e⟩ => ⟨f.1, p, r, hb.isShort, e⟩)
    fun ⟨f, p, r, hb, e⟩ => ⟨f.1, p, r, hb.isShort, e⟩

/-- A reduction lowers the weight. -/
theorem Reduction.weight_lt [Finite τ] {Q R : State g N} (h : Reduction Q R) :
    R.weight < Q.weight := by
  obtain ⟨Q', hQ', h⟩ := h
  have := weight_lt_of_step h.step
  rcases hQ' with rfl | hf
  · exact this
  · rwa [← hf.weight_eq]

end State

end NormalSurfaces
