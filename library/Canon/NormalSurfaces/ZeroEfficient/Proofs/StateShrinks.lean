/-
The state of an almost normal sphere.
-/
import Canon.Lemmas.NormalSurface.Gluing.NoReversedEdge
import Canon.Lemmas.NormalSurfaces.Shrink.ShrinkChains
import Canon.Lemmas.NormalSurfaces.Shrink.TubeShrink
import Canon.Lemmas.NormalSurfaces.Tube.Parallel
import Canon.Lemmas.NormalSurfaces.Tube.TwoVertices
import Canon.NormalSurfaces.ZeroEfficient.Proofs.VertexLinks.Sphere

/-!
# An almost normal sphere gives a state whose sides shrink to corner zones

An octagonal almost normal sphere gives such a state through its coordinates.  A tubed one shows
that an edge has two different vertices at its ends, and the sphere round such an edge gives one.

## Main results

* `NormalSurfaces.exists_state_shrinks`: **the state of an almost normal sphere.**
-/

open NormalSurface TetrahedralGluing Metric

namespace NormalSurfaces

/-- **An almost normal sphere gives a state with connected sides that both shrink to corner
zones** by elementary steps, when the normal spheres of a closed manifold are vertex links. -/
theorem exists_state_shrinks {n : ℕ} {g : TetrahedralGluing (Fin n)} [ConnectedSpace g.space]
    (hM : TopManifold.IsClosedManifold 3 g.space)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    (hS : ∃ S : Set g.space, g.IsAlmostNormalSurface S ∧ ¬ g.HasParallelTube S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ (N : ℕ) (Z W W' : State g N), Z.IsConnected ∧ Z.dual.IsConnected ∧
      (∃ t p, p ∈ Z.pts t) ∧ (∃ t p, p ∉ Z.pts t) ∧
      Z.Shrinks W ∧ W.HasCornerZones ∧ Z.dual.Shrinks W' ∧ W'.HasCornerZones := by
  have hrev := g.hasNoReversedEdge_of_isClosedManifold hM
  obtain ⟨S, ⟨t₀, A, B, hA | hA, hB, hAB, hpart, hrest⟩, hnpar, hsphere⟩ := hS
  · exact exists_shrinks_of_octagonal_sphere hrev hN ⟨t₀, A, B, hA, hB, hAB, hpart, hrest⟩ hsphere
  · obtain ⟨t, a, b, -, hne⟩ :=
      exists_vertex_ne_of_tubed_sphere hrev hA (not_isParallelTubedPiece hnpar hB hAB hpart) hB hAB hpart hrest hsphere hN
    obtain ⟨N, Z, W, W', -, hc, hc', hp, hr, hW, hz, hW', hz'⟩ := exists_fills_of_vertex_ne hrev
      hN (hasEulerCharacteristic_linkCoordinates_of_isClosedManifold g hM) hne
    exact ⟨N, Z, W, W', hc, hc', hp, hr, State.shrinks_of_fills hrev hN hW, hz,
      State.shrinks_of_fills hrev hN hW', hz'⟩

end NormalSurfaces
