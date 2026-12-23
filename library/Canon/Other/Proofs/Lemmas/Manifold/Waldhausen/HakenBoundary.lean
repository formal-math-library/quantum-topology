import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.PiTwo
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.NotSufficientlyLarge
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SphereBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken

/-!
# Haken manifolds with boundary

A Haken manifold is no ball, as the discs in a ball are boundary parallel, so none of its boundary
components is a sphere; a compact orientable irreducible manifold with non-empty boundary has no
second homotopy, by its smooth side model.

## Main results

* `Canon.IsHaken.isEmpty_homeomorph_closedBall`
* `Canon.IsHaken.isEmpty_connectedComponent_homeomorph_sphere`
* `Canon.IsIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff Topology.Homotopy

namespace Canon

/-- A Haken manifold is no ball. -/
theorem IsHaken.isEmpty_homeomorph_closedBall {M : Type*} [TopologicalSpace M] (hM : IsHaken M) :
    IsEmpty (M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => ?_⟩
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨-, S, hne, hc, ht, hi, hbi⟩ := hM.isSufficientlyLarge
  exact not_isSufficientlyLarge_of_simplyConnected (fun D _ hside ⟨d⟩ =>
      isBoundaryParallel_of_disc d hside)
    ⟨hM.isIrreducible.1.of_homeomorph e, e '' S, hne.image e, hc.image e.continuous, ht.image e,
      hi.image e, hbi.image e⟩

/-- The boundary components of a Haken manifold are no spheres. -/
theorem IsHaken.isEmpty_connectedComponent_homeomorph_sphere {M : Type} [TopologicalSpace M]
    (hM : IsHaken M) (a : manifoldBoundary 3 M) :
    IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := hM.compactSpace
  have := hM.connectedSpace
  obtain ⟨P, _, _, _, _, _, _, -, h, hh, -, -, -, -, e, -⟩ :=
    hM.isIrreducible.exists_sideModel hM.isOrientable ⟨a, a.2⟩
  have : CompactSpace {x | 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  have : ConnectedSpace {x | 0 ≤ h x} := e.surjective.connectedSpace e.continuous
  obtain ⟨cs, hsm, -⟩ := hh.exists_sideManifold
  let _ : ChartedSpace (EuclideanHalfSpace 3) {x | 0 ≤ h x} := cs
  have : IsManifold (𝓡∂ 3) ∞ {x | 0 ≤ h x} := hsm
  have hball : IsEmpty ({x | 0 ≤ h x} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun d => hM.isEmpty_homeomorph_closedBall.false (e.trans d)⟩
  have hea : e a ∈ manifoldBoundary 3 {x | 0 ≤ h x} := by
    rw [← image_manifoldBoundary e]
    exact mem_image_of_mem e a.2
  have hs := (hM.isIrreducible.of_homeomorph e).isEmpty_boundaryComponent_homeomorph_sphere
    hball _ hea
  let eb : manifoldBoundary 3 M ≃ₜ manifoldBoundary 3 {x | 0 ≤ h x} :=
    (e.image _).trans (Homeomorph.setCongr (image_manifoldBoundary e))
  refine ⟨fun φ => hs.false ?_⟩
  refine Homeomorph.trans ?_ φ
  refine Homeomorph.trans (Homeomorph.setCongr (connectedComponentIn_eq_image hea))
    ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans ?_)
  refine (Homeomorph.setCongr (Subset.antisymm ?_ ?_)).trans (eb.image _).symm
  · intro z hz
    refine ⟨eb.symm z, ?_, eb.apply_symm_apply z⟩
    exact (isPreconnected_connectedComponent.image _
      eb.symm.continuous.continuousOn).subset_connectedComponent
      ⟨_, mem_connectedComponent, eb.symm_apply_apply a⟩ ⟨z, hz, rfl⟩
  · exact (isPreconnected_connectedComponent.image _
      eb.continuous.continuousOn).subset_connectedComponent ⟨a, mem_connectedComponent, rfl⟩

/-- A compact orientable irreducible manifold with non-empty boundary has no second homotopy. -/
theorem IsIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty {M : Type}
    [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] (hirr : IsIrreducible M)
    (hor : IsOrientableManifold 3 M) (hbd : (manifoldBoundary 3 M).Nonempty) (x : M) :
    Subsingleton (π_ 2 M x) := by
  obtain ⟨P, _, _, _, _, _, _, -, h, hh, -, -, -, -, e, -⟩ := hirr.exists_sideModel hor hbd
  have : CompactSpace {x | 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  obtain ⟨cs, hsm, -⟩ := hh.exists_sideManifold
  let _ : ChartedSpace (EuclideanHalfSpace 3) {x | 0 ≤ h x} := cs
  have : IsManifold (𝓡∂ 3) ∞ {x | 0 ≤ h x} := hsm
  exact subsingleton_piTwo_of_homeomorph e.symm
    ((hirr.of_homeomorph e).subsingleton_piTwo (hor.of_homeomorph e) _)

end Canon

end
