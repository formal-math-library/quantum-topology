/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Shrink.FillSteps
import Canon.Lemmas.NormalSurfaces.Shrink.OctagonShrink

/-!
# An octagonal sphere shrinks by elementary steps

Each fill of a chain of short fills through spherical states is a chain of elementary steps, so
both sides of an octagonal almost normal sphere shrink to corner zones by elementary steps.

* `NormalSurfaces.exists_shrinks_of_octagonal_sphere`: the chains.
-/

open TetrahedralGluing Metric

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

/-- A chain of short fills through spherical states is a chain of elementary steps. -/
theorem State.shrinks_of_fills (hrev : g.HasNoReversedEdge)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    {N : ℕ} {Z W : State g N}
    (h : Relation.ReflTransGen (fun P P' : State g N => P.IsSpherical ∧ P.ShortFill P') Z W) :
    Z.Shrinks W := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨hs, t, p, r, hshort, rfl⟩ := hstep
    exact Relation.ReflTransGen.trans ih (hshort.shrinks_of_spheres_links hrev hN hs)

/-- **Both sides of an octagonal almost normal sphere shrink to corner zones** by elementary
steps when the normal spheres are vertex links. -/
theorem exists_shrinks_of_octagonal_sphere [ConnectedSpace g.space] (hrev : g.HasNoReversedEdge)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    {S : Set g.space} (hS : g.IsOctagonalAlmostNormalSurface S)
    (hsphere : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ (N : ℕ) (Z W W' : State g N), Z.IsConnected ∧ Z.dual.IsConnected ∧
      (∃ t p, p ∈ Z.pts t) ∧ (∃ t p, p ∉ Z.pts t) ∧
      Z.Shrinks W ∧ W.HasCornerZones ∧ Z.dual.Shrinks W' ∧ W'.HasCornerZones := by
  obtain ⟨N, Z, W, W', -, hc, hc', hp, hr, hW, hz, hW', hz'⟩ :=
    exists_fills_of_octagonal_sphere hrev hN hS hsphere
  exact ⟨N, Z, W, W', hc, hc', hp, hr, State.shrinks_of_fills hrev hN hW, hz,
    State.shrinks_of_fills hrev hN hW', hz'⟩

end NormalSurfaces
