/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Slide
import Canon.Lemmas.NormalSurfaces.Pattern.FlagBandSplit

/-!
# Bands in different faces

Two bands in different faces complete to a square: either band can be made after the other, and
they lead to one state.

* `NormalSurfaces.State.IsBandBy.transfer`: a band at a face sees only the regions there.
* `NormalSurfaces.State.IsBandBy.exists_square`: the fourth state.
* `NormalSurfaces.State.IsBandBy.joinable`: crossings that stay in different components.
-/

open StateCircles FlagSurface

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R S T : State g N} {f : τ × Fin 4}
  {p r : Point N}

/-- The regions of the other side in a face depend only on the points and the regions there. -/
theorem dual_rel_eq (hpts : R.pts = Q.pts) (hrel : R.rel f = Q.rel f) :
    R.dual.rel f = Q.dual.rel f := by
  funext x y
  simp only [dual_rel, dualRel, hpts, hrel]

/-- The regions on the two sides of a face determine each other. -/
theorem rel_partner_eq (hrel : R.rel f = Q.rel f) :
    R.rel (g.partner f) = Q.rel (g.partner f) := by
  funext x y
  have back : ∀ (S : State g N), S.rel (g.partner f) x y ↔
      S.rel f (x.map (g.vertexMap (g.partner f))) (y.map (g.vertexMap (g.partner f))) := fun S =>
    ⟨fun e => by simpa [g.partner_partner] using S.rel_map _ _ _ e, fun e => by
      simpa [g.vertexMap_partner, ← Point.map_mul] using S.rel_map _ _ _ e⟩
  exact propext ((back R).trans (hrel ▸ (back Q).symm))

/-- A band at a face is one wherever the regions of that face are those of the two states. -/
theorem IsBandAt.transfer (h : IsBandAt Q S f p r) (hR : R.rel f = Q.rel f)
    (hT : T.rel f = S.rel f) (hpts : T.pts = R.pts)
    (hoff : ∀ k, k ≠ f → k ≠ g.partner f → T.rel k = R.rel k) : IsBandAt R T f p r :=
  ⟨hR ▸ h.rel_left, hR ▸ h.rel_right, hR ▸ h.not_rel, hpts, hoff,
    fun x y => by rw [hT, hR]; exact h.rel_iff x y⟩

/-- Bands at one pair of points of faces with the same regions give the same regions. -/
theorem IsBandAt.rel_congr (h : IsBandAt Q S f p r) (h' : IsBandAt R T f p r)
    (hrel : R.rel f = Q.rel f) : T.rel f = S.rel f := by
  funext x y
  exact propext ((h'.rel_iff x y).trans (hrel ▸ (h.rel_iff x y).symm))

variable {φ ψ : Q.Crossing}

/-- A band between two crossings is one wherever the regions of their face are those of the two
states. -/
theorem IsBandBy.transfer (h : IsBandBy Q S φ ψ) (hQR : R.pts = Q.pts)
    (hR : R.rel φ.faceSlot = Q.rel φ.faceSlot) (hT : T.rel φ.faceSlot = S.rel φ.faceSlot)
    (hpts : T.pts = Q.pts)
    (hoff : ∀ k, k ≠ φ.faceSlot → k ≠ g.partner φ.faceSlot → T.rel k = R.rel k) :
    IsBandBy R T (crossingCongr hQR φ) (crossingCongr hQR ψ) :=
  ⟨h.tetrahedron_eq, h.face_eq,
    show R.dual.rel φ.faceSlot φ.far ψ.far by rw [dual_rel_eq hQR hR]; exact h.facing,
    h.band.transfer hR hT (hpts.trans hQR.symm) hoff⟩

/-- **The square of two bands.**  A state with the old regions in the face of a band has the band
as well; it changes that face as the band does, and no other. -/
theorem IsBandBy.exists_square (h : IsBandBy Q R φ ψ) (hpts : S.pts = Q.pts)
    (hS : S.rel φ.faceSlot = Q.rel φ.faceSlot) :
    ∃ T, IsBandBy S T (crossingCongr hpts φ) (crossingCongr hpts ψ) ∧
      T.rel φ.faceSlot = R.rel φ.faceSlot ∧
      T.rel (g.partner φ.faceSlot) = R.rel (g.partner φ.faceSlot) := by
  obtain ⟨T, hT⟩ := exists_isBandBy (crossingCongr hpts φ) (crossingCongr hpts ψ)
    h.tetrahedron_eq h.face_eq
    (show S.dual.rel φ.faceSlot φ.far ψ.far by rw [dual_rel_eq hpts hS]; exact h.facing)
    (show ¬ S.rel φ.faceSlot φ.near ψ.near by rw [hS]; exact h.band.not_rel)
  have := h.band.rel_congr hT.band hS
  exact ⟨T, hT, this, rel_partner_eq this⟩

/-- **Crossings that a band leaves in different components.**  A relation that contains the
components and the two crossings of a band contains the components after it. -/
theorem IsBandBy.joinable [Finite τ] (h : IsBandBy Q R φ ψ) {r : Setoid Q.Crossing}
    (hle : Q.componentSetoid ≤ r) (hr : r φ ψ) {χ ω : Q.Crossing} (hne : ¬ r χ ω) :
    Joinable (crossingCongr h.band.pts_eq χ) (crossingCongr h.band.pts_eq ω) := by
  classical
  refine Or.inr fun e => hne ?_
  obtain ⟨ψ', ρ, hmem, -, hab, -, hρ₀, hρ₂, hρ, hband⟩ :=
    h.band.exists_endPermOf_eq rfl (Prod.ext h.tetrahedron_eq h.face_eq) h.band.rel_left
      h.band.rel_right h.facing
  rw [componentSetoid_crossingCongr_iff, hband] at e
  refine FlagMove.flagSetoid_band_le_of_le Q.isFlagSurface hab hρ₀ hρ₂ hρ hle ?_ e
  rcases hmem with rfl | rfl
  · exact hr
  · exact Setoid.trans' _ hr (hle (flagSetoid_apply₀ Q.endPerm Q.sidePerm Q.sheetPerm ψ))

end NormalSurfaces.State
