/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Modulo
import Canon.Lemmas.NormalSurfaces.Confluence.MoveInvariant
import Canon.Lemmas.NormalSurfaces.Pattern.MoveSpherical
import Canon.Lemmas.NormalSurfaces.Pattern.PillowFlags

/-!
# Reductions modulo flips and moved ends

A slide is a flip or a move of ends.  Spherical states are linked below a weight when reductions
and slides lead from one to the other among spherical states of smaller weight.

* `NormalSurfaces.State.Slide`, `LinkedBelow`: the relations.
* `NormalSurfaces.State.Flip.symm`: flips have no direction.
* `NormalSurfaces.State.IsBandBy.flip`: a band between crossings that can be joined is a flip.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- A flip or a move of ends. -/
def Slide (Q R : State g N) : Prop :=
  Flip Q R ∨ ∃ (P : τ → Set (Point N)) (h : Q.IsEndMove P), R = Q.fill P h.1

/-- Reductions and slides lead from one state to the other among spherical states of weight below
`w`. -/
abbrev LinkedBelow (w : ℕ) (Q R : State g N) : Prop :=
  Confluence.Linked IsSpherical weight Reduction Slide w Q R

/-- A slide keeps the weight. -/
theorem Slide.weight_eq (h : Slide Q R) : R.weight = Q.weight := by
  rcases h with h | ⟨P, hP, rfl⟩
  · exact h.weight_eq
  · exact hP.weight_eq

/-- A flip may be read backwards. -/
theorem Flip.symm (h : Flip Q R) : Flip R Q := by
  obtain ⟨f, p, r, hb, hs⟩ := h.exists_band
  exact ⟨h.right, h.left, _, _, _, hb.symm.imp IsBandAt.partner IsBandAt.partner,
    hs.swap fun k e e' => hb.elim (fun hb => hb.rel_eq k e e') fun hb => (hb.rel_eq k e e').symm⟩

variable [Finite τ]

/-- **A band between crossings that can be joined is a flip.** -/
theorem IsBandBy.flip {φ ψ : Q.Crossing} (h : IsBandBy Q R φ ψ) (hj : Joinable φ ψ)
    (hQ : Q.IsSpherical) : Flip Q R :=
  have hψ : ψ.faceSlot = φ.faceSlot := Prod.ext h.tetrahedron_eq h.face_eq
  ⟨hQ, h.band.isSpherical_of_facing rfl hψ h.band.rel_left h.band.rel_right h.facing hQ hj,
    _, _, _, Or.inl h.band,
    h.band.isHalfSpherical rfl hψ h.band.rel_left h.band.rel_right h.facing hQ hj⟩

/-- A bigon fill keeps spheres. -/
theorem BigonFill.isSpherical (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical)
    (h : BigonFill Q R) : R.IsSpherical :=
  isSpherical_of_step hrev hQ h.step

/-- A reduction keeps spheres. -/
theorem Reduction.isSpherical (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical)
    (h : Reduction Q R) : R.IsSpherical := by
  obtain ⟨Q', hQ', h⟩ := h
  rcases hQ' with rfl | hf
  · exact h.isSpherical hrev hQ
  · exact h.isSpherical hrev hf.right

omit [Finite τ] in
/-- A slide between states below a weight links them. -/
theorem linkedBelow_of_flip {w : ℕ} (h : Flip Q R) (hw : Q.weight < w) : LinkedBelow w Q R :=
  EqvGen.rel _ _ ⟨h.left, h.right, hw, h.weight_eq ▸ hw, Or.inr (Or.inl h)⟩

end State

end NormalSurfaces
