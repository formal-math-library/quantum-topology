/-
The 3-sphere contains an almost normal sphere: proof.
-/
import Canon.Lemmas.NormalSurfaces.Confluence.ExchangeLinked
import Canon.Lemmas.NormalSurfaces.Confluence.ForkBigon
import Canon.Lemmas.NormalSurfaces.Confluence.ForkNormal
import Canon.Lemmas.NormalSurfaces.Confluence.Spread
import Canon.Lemmas.NormalSurfaces.Confluence.TubeFork
import Canon.Lemmas.NormalSurfaces.Pattern.OctagonSphere
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereSideConclusion
import Canon.NormalSurfaces.ZeroEfficient.Proofs.TwoVertices
import Canon.NormalSurfaces.ZeroEfficient.Statements

/-!
# The 3-sphere contains an almost normal sphere: proof

## Main results

* `NormalSurfaces.exists_octagonal_sphere_of_homeomorph_sphere`
* `NormalSurfaces.exists_almostNormal_sphere_of_homeomorph_sphere_proved`
-/

open Metric TetrahedralGluing

namespace NormalSurfaces

/-- **A 3-sphere with one vertex and no normal sphere but the link contains an octagonal almost
normal sphere.** -/
theorem exists_octagonal_sphere_of_homeomorph_sphere {n : ℕ} (g : TetrahedralGluing (Fin n))
    (hM : TopManifold.IsClosedManifold 3 g.space)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    (hv : ∀ p q : Fin n × Fin 4, g.vertex p.1 p.2 = g.vertex q.1 q.2)
    (h : Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ S : Set g.space, g.IsOctagonalAlmostNormalSurface S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hrev := g.hasNoReversedEdge_of_isClosedManifold hM
  obtain ⟨N, x, a, b, hx, ha, hb, hne⟩ := exists_not_linkedBelow g hM hN hv h
  obtain ⟨t, -⟩ : ∃ t : Fin n, True := by
    obtain ⟨⟨⟨t, -⟩⟩⟩ : Nonempty g.space :=
      ((NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype).map h.some.symm
    exact ⟨t, trivial⟩
  have hone : ∀ {y a b : State g N}, y.IsSpherical → y.BigonFill a → y.BigonFill b →
      State.LinkedBelow y.weight a b := fun hy => State.linkedBelow_bigonFills hrev hy
  have hflip : ∀ {y z a b : State g N}, y.Flip z → y.BigonFill a → z.BigonFill b →
      State.LinkedBelow y.weight a b := fun hf ha hb =>
    State.linkedBelow_of_flip_bigonFill hone hrev hf ha hb
  by_cases hbig : ∃ c, x.BigonFill c
  · obtain ⟨c, hc⟩ := hbig
    exact absurd (State.linkedBelow_of_bigonFill hone hflip hx hc ha hb) hne
  obtain ⟨hn, h3, hex, ho⟩ := (State.linkedBelow_or_crossesTwice hrev hx (not_exists.1 hbig) hone
    hflip (fun hs A B => State.linkedBelow_of_isClosed_of_isOpen hrev hN
      (fun s a => hv (s, a) (t, 0)) hone (State.forall_not_step_iff.1 hs).1
      (State.forall_not_step_iff.1 hs).2 hx) ha hb).resolve_left hne
  exact State.exists_octagonal_sphere_of_crossesTwice hrev hx hn h3 hex ho

/-- **The 3-sphere contains an almost normal sphere.**

Route: the cited proof puts the edges in thin position for the distance from the vertex and
compresses a widest level sphere.  Departures: instead of a height function and thin position, a
subdivision is swept by growing sets of its vertices, each stage read as a state of coloured points
on the edges with regions in the faces (`NormalSurfaces.exists_linked_top`).  The states are
reduced by filling bigons after at most one flip; were this confluent modulo flips and moved ends,
the first and the last stage would reduce alike (`NormalSurfaces.exists_not_linkedBelow`).  Bigons
always give confluence (`NormalSurfaces.State.linkedBelow_bigonFills`,
`NormalSurfaces.State.linkedBelow_of_flip_bigonFill`), and so do parallel vertex links
(`NormalSurfaces.State.linkedBelow_of_isClosed_of_isOpen`); the state left has a curve that crosses
an edge twice and gives an octagonal sphere
(`NormalSurfaces.State.exists_octagonal_sphere_of_crossesTwice`).  With several vertices the tube
between two links is the sphere (`NormalSurfaces.exists_almostNormal_sphere_of_two_vertices`).
Orientability is not used. -/
theorem exists_almostNormal_sphere_of_homeomorph_sphere_proved {n : ℕ}
    (g : TetrahedralGluing (Fin n)) [ConnectedSpace g.space]
    (hM : TopManifold.IsClosedManifold 3 g.space)
    (_hO : Nonempty (TopManifold.Orientation 3 g.space))
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    (h : Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ S : Set g.space, g.IsAlmostNormalSurface S ∧ ¬ g.HasParallelTube S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  by_cases hv : ∀ p q : Fin n × Fin 4, g.vertex p.1 p.2 = g.vertex q.1 q.2
  · obtain ⟨S, hoct, hsphere⟩ := exists_octagonal_sphere_of_homeomorph_sphere g hM hN hv h
    have hnpar := not_hasParallelTube_of_isOctagonalAlmostNormalSurface hoct
    obtain ⟨t₀, A, B, hA, hS⟩ := hoct
    exact ⟨S, ⟨t₀, A, B, Or.inl hA, hS⟩, hnpar, hsphere⟩
  · simp only [not_forall] at hv
    obtain ⟨p, q, hpq⟩ := hv
    exact exists_almostNormal_sphere_of_two_vertices g hM hpq

end NormalSurfaces
