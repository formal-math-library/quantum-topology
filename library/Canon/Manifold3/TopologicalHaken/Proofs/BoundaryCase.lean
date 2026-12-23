/-
Haken manifolds with boundary or first cohomology.
-/
import Canon.Manifold3.SufficientlyLarge.Proofs
import Canon.Manifold3.TopologicalHaken
import Canon.Manifold3.TopologicalHaken.Proofs.Orientable

/-!
# Boundary or first cohomology makes a manifold Haken

A surface that witnesses sufficient largeness is injective on fundamental groups, by the loop
theorem, so it witnesses Haken in the form by fundamental groups. A compact orientable irreducible
3-manifold other than the ball therefore is Haken when it has boundary or first cohomology.

## Main results

* `NormalSurfaces.Haken.isWitness_of_sufficientlyLarge`
* `NormalSurfaces.Haken.isPi1Haken_of_boundary_or_cohomology`
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken

open Manifold3

/-- A witness of sufficient largeness is a witness of the form by fundamental groups. -/
theorem isWitness_of_sufficientlyLarge {M : Type*} [TopologicalSpace M] {S : Set M}
    (h : IsSufficientlyLarge.IsWitness S) : IsPi1Haken.IsWitness S := by
  obtain ⟨-, hc, hp, h2, hi, -⟩ := h
  obtain ⟨-, hsph, -, hdisc, -⟩ := (isIncompressible_iff_of_isConnected hc).1 hi
  exact ⟨hc, hp, h2, hsph, (hi.toOther h2 hc).isPi1Injective,
    fun hd => hdisc ⟨hd.1, hd.2.isIsotopicIntoBoundary hi.2.2.1⟩⟩

/-- A compact orientable irreducible 3-manifold, no ball, with boundary or first cohomology is
Haken. -/
theorem isPi1Haken_of_boundary_or_cohomology {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (ho : Nonempty (TopManifold.Orientation 3 M)) (hirr : IsIrreducible M)
    (hball : ¬ Nonempty (M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (h : (TopManifold.boundary 3 M).Nonempty ∨
      Nontrivial (AlgebraicTopology.singularCohomologyB ℤ M ℤ 1)) :
    IsPi1Haken M := by
  obtain ⟨o⟩ := ho
  have := hM.t2Space
  have := Canon.IsTopologicalManifoldWithBoundary.locallyPathConnectedSpace hM.toOther
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hor := isOrientableManifold_of_orientation hM o
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := (hirr.toOther hM).exists_halfSpaceModel hor
  have := e.compactSpace
  have : ConnectedSpace X := e.surjective.connectedSpace e.continuous
  have hXor := hor.of_homeomorph e
  have hX : TopManifold.IsTopologicalManifold 3 X := .ofOther hXor.1
  have := hX.t2Space
  have hXirr := (hirr.toOther hM).of_homeomorph e
  have hsphere := hXirr.isEmpty_boundaryComponent_homeomorph_sphere
    ⟨fun f => hball ⟨e.trans f⟩⟩
  have hbd : (Canon.manifoldBoundary 3 X).Nonempty ↔ (TopManifold.boundary 3 M).Nonempty := by
    rw [hM.boundary_eq_other, ← Canon.image_manifoldBoundary e, image_nonempty]
  suffices ∃ S : Set X, IsSufficientlyLarge.IsWitness S by
    obtain ⟨S, hS⟩ := this
    exact ⟨inferInstance, inferInstance, hM, ⟨o⟩, hirr, _, isWitness_of_sufficientlyLarge
      (hS.image_of_isOpenEmbedding e.symm.isOpenEmbedding
        (by rw [e.symm.range_coe]; exact isClosed_univ) hM)⟩
  rcases (Canon.manifoldBoundary 3 X).eq_empty_or_nonempty with hb | hb
  · have : Nontrivial (Canon.FirstCohomology X) :=
      (AlgebraicTopology.nontrivial_singularCohomologyB_one_iff_other e).1
        (h.resolve_left fun hMb => (hbd.2 hMb).ne_empty hb)
    obtain ⟨-, S, ⟨x, hx⟩, hK, h2, hinc, -⟩ :=
      Canon.isSufficientlyLarge_of_nontrivial_firstCohomology hXor hXirr hb
    have hSb : Canon.manifoldBoundary 2 S = ∅ :=
      image_eq_empty.1 (hinc.properlyEmbedded.boundary_eq.trans (by rw [hb, inter_empty]))
    exact ⟨_, isWitness_connectedComponentIn hX hK h2 hinc.properlyEmbedded.isSurface hSb
      hinc.isPi1Injective hx (hinc.not_sphere x hx) (hinc.not_projectivePlane x hx)⟩
  · by_cases hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 X)
    · exact exists_isWitness_of_pi1Injective_boundary hXor hb hsphere hinj
    · obtain ⟨φ, hφ, hd2, R, hR, hRn⟩ :=
        Canon.exists_disc_of_not_isPi1Injective_boundary hinj
      exact ⟨_, isWitness_range_of_disc hX hφ hd2 R hR hRn⟩

end NormalSurfaces.Haken
