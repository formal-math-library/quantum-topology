/-
Surfaces made of spheres, by their edge cocycles.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.EdgeExact
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Lemmas.Knot.Exterior.Abelianization

/-!
# A closed triangulated surface is made of spheres exactly when its cocycles are exact

## Main results

* `NormalSurfaces.Haken.hasExactCocycles_iff_spheres`.
-/

open Set Topology Geometry Metric Canon

namespace NormalSurfaces.Haken

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

/-- **Exact cocycles are spheres**: in a finite complex whose space is a closed surface every
edge cocycle mod 2 is exact exactly when every component is a sphere. -/
theorem hasExactCocycles_iff_spheres (hK : K.faces.Finite)
    (hS : IsClosedTopologicalManifold 2 K.space) :
    HasExactCocycles K ↔ ∀ x : K.space,
      Nonempty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hM := hS.isTopologicalManifoldWithBoundary
  have := hM.locallyPathConnectedSpace
  constructor
  · intro hex x
    set C := connectedComponent x
    have hCop : IsOpen C := isOpen_connectedComponent
    have hCm : IsTopologicalManifoldWithBoundary 2 C :=
      hM.of_isOpenEmbedding hCop.isOpenEmbedding_subtypeVal
    have : CompactSpace K.space := hS.compactSpace
    have : CompactSpace C := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    have : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
    have hCb : manifoldBoundary 2 C = ∅ := by
      rw [manifoldBoundary_eq_empty_iff]
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨e, he⟩ := (hS.interior_eq_univ ▸ mem_univ y.1 : y.1 ∈ manifoldInterior 2 K.space)
      have : Nonempty C := ⟨y⟩
      exact ⟨(hCop.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e, by simp [he]⟩
    -- the component as a part of the space
    let D : Set E := Subtype.val '' C
    let eC : C ≃ₜ D := IsEmbedding.subtypeVal.homeomorphImage C
    have hDK : D ⊆ K.space := by rintro _ ⟨y, -, rfl⟩; exact y.2
    have hD : ∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ D).Nonempty →
        convexHull ℝ (s : Set E) ⊆ D := by
      rintro s hs ⟨_, hys, y, hy, rfl⟩ z hz
      have hsub := K.convexHull_subset_space hs
      have hpre : IsPreconnected (Subtype.val ⁻¹' convexHull ℝ (s : Set E) : Set K.space) := by
        rw [IsInducing.subtypeVal.isPreconnected_image.symm, Subtype.image_preimage_coe,
          inter_eq_right.2 hsub]
        exact (convex_convexHull ℝ _).isPreconnected
      refine ⟨⟨z, hsub hz⟩, ?_, rfl⟩
      show _ ∈ connectedComponent x
      rw [connectedComponent_eq hy]
      exact hpre.subset_connectedComponent hys hz
    have hDm : IsTopologicalManifoldWithBoundary 2 D := hCm.of_homeomorph eC
    have := hDm.locallyPathConnectedSpace
    have := hCm.locallyPathConnectedSpace
    have : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have : ConnectedSpace D := eC.surjective.connectedSpace eC.continuous
    have : CompactSpace D := eC.compactSpace
    have : PathConnectedSpace D := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have hDb : manifoldBoundary 2 D = ∅ := by rw [← image_manifoldBoundary eC, hCb, image_empty]
    obtain ⟨a⟩ := (inferInstance : Nonempty D)
    have h1 : homTwoCard D = 1 := by
      rw [homTwoCard_eq a, Nat.card_eq_one_iff_unique]
      exact ⟨subsingleton_of_forall_eq 1 fun φ => hex.hom_eq_one hK hDK hD
        (TopManifold.IsTopologicalManifold.ofOther hDm).semilocallySimplyConnected a φ, ⟨1⟩⟩
    obtain ⟨f⟩ := nonempty_homeomorph_sphere_of_homTwoCard_eq_one hDm hDb h1
    exact ⟨eC.trans f⟩
  · intro h
    refine hasExactCocycles_of_simplyConnected hK fun x => ?_
    obtain ⟨f⟩ := h x
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      simplyConnectedSpace_sphere (by simp)
    exact f.toHomotopyEquiv.simplyConnectedSpace_iff.2 this

end NormalSurfaces.Haken
