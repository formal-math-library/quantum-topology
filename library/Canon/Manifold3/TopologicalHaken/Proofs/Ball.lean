/-
The ball is not Haken.
-/
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Manifold3.TopologicalHaken
import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall
import Canon.Other.Proofs.Lemmas.Manifold.NotSufficientlyLarge
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.TopManifold.FlatChart

/-!
# The ball is not Haken

A π₁-injective surface in a ball is simply connected, so it is a sphere or a disc, and discs in a
ball are boundary parallel.

## Main results

* `NormalSurfaces.Haken.not_isPi1Haken_of_homeomorph_closedBall`
-/

open Set Topology Metric

namespace NormalSurfaces.Haken

open Manifold3

/-- A manifold homeomorphic to the ball is not Haken. -/
theorem not_isPi1Haken_of_homeomorph_closedBall {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : ¬ IsPi1Haken M := by
  rintro ⟨-, -, hM, -, -, S, hc, hp, h2, hsph, hinj, hpar⟩
  set T := e '' S
  have hB : TopManifold.IsTopologicalManifold 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    .ofOther (hM.toOther.of_homeomorph e)
  have hpT : TopManifold.IsProperSubmanifold 3 2 T := hp.image_homeomorph e
  have h2T : IsTwoSided T := h2.image_homeomorph e
  have hT := hpT.isTopologicalManifold hB
  have hinjT : Canon.IsPi1Injective T := hinj.image e
  have hprop := hpT.isProperlyEmbeddedSurface h2T hB
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨x, hx⟩ := hc.nonempty.image e
  have h := hinjT.component_simplyConnected hT.toOther hprop.isClosed.isCompact hx
  obtain ⟨h1, h2', h3, -⟩ := h
  rw [(hc.image e e.continuous.continuousOn).isPreconnected.connectedComponentIn hx] at h1 h2' h3
  have := h1.t2Space
  rcases (Canon.manifoldBoundary 2 T).eq_empty_or_nonempty with hb | hb
  · obtain ⟨f⟩ :=
      Canon.nonempty_homeomorph_sphere_of_simplyConnected (Canon.manifoldBoundary_eq_empty_iff.1 hb)
    exact hsph ⟨(e.image S).trans f⟩
  · obtain ⟨f⟩ := Canon.nonempty_homeomorph_closedBall_of_simplyConnected h1 hb
    obtain ⟨p, hp', h0, h1, hside⟩ := Canon.isBoundaryParallel_of_disc
      (f.trans (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp))
      (h2T.toOther hB hT)
    have hparT : IsBoundaryParallel T := by
      refine ⟨p, hp'.isEmbedding, h0, fun s => ?_, fun s hs t => ?_⟩
      · rw [hB.boundary_eq_other]
        exact h1 s
      · rw [hB.boundary_eq_other] at hs ⊢
        refine hside s ?_ t
        obtain ⟨s', hs', heq⟩ := hprop.boundary_eq.symm.subset ⟨s.2, hs⟩
        rwa [← Subtype.ext heq]
    refine hpar ⟨⟨(e.image S).trans f⟩, ?_⟩
    have h3 := hparT.image e.symm
    rwa [show e.symm '' T = S from e.toEquiv.symm_image_image S] at h3

end NormalSurfaces.Haken
