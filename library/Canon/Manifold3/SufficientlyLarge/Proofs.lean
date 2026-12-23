/-
Proof of the criterion for a 3-manifold to be sufficiently large.
-/
import Canon.Bridge.Proofs.Manifold.FirstCohomology
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Manifold3.SufficientlyLarge.Proofs.Witnesses
import Canon.Manifold3.SufficientlyLarge.Statements
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken.Proofs

/-!
# The criterion for sufficiently large 3-manifolds

Boundary without spheres gives first cohomology, and either of them gives an incompressible and
boundary-incompressible surface.
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace Manifold3

/-- The criterion for being sufficiently large.

Route: the manifold is replaced by a smooth model in the lowest universe
(`Canon.IsIrreducible.exists_halfSpaceModel`), whose boundary has no sphere component
(`Canon.IsIrreducible.isEmpty_boundaryComponent_homeomorph_sphere`); half lives, half dies gives
`H¹ ≠ 0` (`Canon.nontrivial_firstCohomology_of_boundary`). The surface is the disc of the loop
theorem (`Canon.exists_disc_of_not_isPi1Injective_boundary`), a component of a parallel copy of a
π₁-injective boundary, or for empty boundary a component of the surface dual to a class
(`Canon.isSufficientlyLarge_of_nontrivial_firstCohomology`). Departures: no dual surface is used
when there is boundary. -/
theorem isSufficientlyLarge_of_boundary_nonempty_or_cohomology_ne_zero_proved
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hM : IsIrreducible M)
    (hball : ¬ Nonempty (M ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (((𝓡∂ 3).boundary M).Nonempty →
        Nontrivial (AlgebraicTopology.singularCohomologyB ℤ M ℤ 1)) ∧
      (((𝓡∂ 3).boundary M).Nonempty ∨
          Nontrivial (AlgebraicTopology.singularCohomologyB ℤ M ℤ 1) →
        IsSufficientlyLarge M) := by
  have hMt : TopManifold.IsTopologicalManifold 3 M :=
    .ofOther Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hor : Canon.IsOrientableManifold 3 M :=
    Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨o⟩
  have hirr := hM.toOther hMt
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := hirr.exists_halfSpaceModel hor
  have := e.compactSpace
  have : ConnectedSpace X := e.surjective.connectedSpace e.continuous
  have : LocallyPathConnectedSpace M :=
    Canon.IsTopologicalManifoldWithBoundary.locallyPathConnectedSpace hMt.toOther
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hXor := hor.of_homeomorph e
  have hXirr := hirr.of_homeomorph e
  have := hXor.1.t2Space
  have hX : TopManifold.IsTopologicalManifold 3 X := .ofOther hXor.1
  have hsphere := hXirr.isEmpty_boundaryComponent_homeomorph_sphere
    ⟨fun f => hball ⟨e.trans f⟩⟩
  have hH := AlgebraicTopology.nontrivial_singularCohomologyB_one_iff_other e
  have hbd : ((𝓡∂ 3).boundary M).Nonempty ↔ (Canon.manifoldBoundary 3 X).Nonempty := by
    rw [← Canon.image_manifoldBoundary e, image_nonempty, Canon.manifoldBoundary_eq_boundary]
  refine ⟨fun hb => hH.2 (Canon.nontrivial_firstCohomology_of_boundary hXor (hbd.1 hb) hsphere),
    fun h => ?_⟩
  suffices ∃ S : Set X, IsSufficientlyLarge.IsWitness S by
    obtain ⟨S, hS⟩ := this
    exact ⟨_, hS.image_of_isOpenEmbedding e.symm.isOpenEmbedding
      (by rw [e.symm.range_coe]; exact isClosed_univ) hMt⟩
  rcases (Canon.manifoldBoundary 3 X).eq_empty_or_nonempty with hb | hb
  · have : Nontrivial (Canon.FirstCohomology X) :=
      hH.1 (h.resolve_left fun hMb => (hbd.1 hMb).ne_empty hb)
    obtain ⟨-, S, ⟨x, hx⟩, hK, h2, hinc, -⟩ :=
      Canon.isSufficientlyLarge_of_nontrivial_firstCohomology hXor hXirr hb
    have hSb : Canon.manifoldBoundary 2 S = ∅ :=
      image_eq_empty.1 (hinc.properlyEmbedded.boundary_eq.trans (by rw [hb, inter_empty]))
    exact ⟨_, isWitness_connectedComponentIn hX hK h2 hinc.properlyEmbedded.isSurface hSb
      hinc.isPi1Injective hx (hinc.not_sphere x hx) (hinc.not_projectivePlane x hx)⟩
  · by_cases hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 X)
    · exact exists_isWitness_of_pi1Injective_boundary hXor hb hsphere hinj
    · obtain ⟨φ, hφ, h2, R, hR, hRn⟩ := Canon.exists_disc_of_not_isPi1Injective_boundary hinj
      exact ⟨_, isWitness_range_of_disc hX hφ h2 R hR hRn⟩

end Manifold3
