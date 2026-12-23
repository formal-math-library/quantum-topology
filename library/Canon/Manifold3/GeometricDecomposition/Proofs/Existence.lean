/-
Geometric families of tori exist.
-/
import Canon.Bridge.Proofs.Manifold3.ColourCover.CompleteInterior
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Lemmas.Manifold3.ColourCover.Proofs.Hyperbolic
import Canon.Manifold3.GeometricDecomposition.Proofs.BandPieces
import Canon.Manifold3.GeometricDecomposition.Proofs.ChamberExistence
import Canon.Manifold3.GeometricDecomposition.Proofs.Closed
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# Existence of geometric families of tori

A geometrically atoroidal manifold is Seifert fibred or hyperbolic: with toral boundary by the
torus theorem and hyperbolisation, or as a solid torus, without boundary by geometrisation and
elliptisation, and otherwise by the interior theorem for a boundary component that is not a torus.
Every manifold has bands about tori with such pieces, so it has a geometric family, of finite
volume when the boundary is toral.

## Main results

* `Manifold3.GeometricDecompositionExistence.seifertFibration_or_completeStructure`
* `Manifold3.GeometricDecompositionExistence.exists_isGeometricFamily`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold3.GeometricDecompositionExistence

open NormalSurfaces.TorusUniqueness (IsGeomAtoroidal isPi1Injective_manifoldBoundary_or_solidTorus)
open GeometricDecompositionReduction (IsGeometricFamily HasToralBoundary HasFiniteVolumeOff)
open GeometricDecompositionTransfer (seifertFibration_or_completeStructure_of_closed
  nonempty_torus_component_piece exists_isGeometricFamily_of_pieces)

variable {P : Type} [TopologicalSpace P] [CompactSpace P] [ConnectedSpace P]

/-- **Atoroidal manifolds with toral or empty boundary** are Seifert fibred or hyperbolic of
finite volume. -/
theorem seifertFibration_or_completeStructure_of_toral (hor : Canon.IsOrientableManifold 3 P)
    (hirr : Canon.IsIrreducible P)
    (hbd : ∀ z ∈ Canon.manifoldBoundary 3 P,
      Nonempty (↥(connectedComponentIn (Canon.manifoldBoundary 3 P) z) ≃ₜ Circle × Circle))
    (hg : IsGeomAtoroidal P) :
    Nonempty (SeifertFibration P) ∨
      ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, H.volume < ⊤ := by
  have hPt := TopManifold.IsTopologicalManifold.ofOther hor.1
  have ht2 : T2Space P := hPt.t2Space
  have hsc : SecondCountableTopology P := hPt.secondCountableTopology
  obtain ⟨cs, hsm⟩ := exists_smoothStructure_halfSpace hPt
  have hone : IsManifold (𝓡∂ 3) 1 P := IsManifold.of_le (n := ∞) (by simp)
  rcases (Canon.manifoldBoundary 3 P).eq_empty_or_nonempty with hb | hb
  · exact seifertFibration_or_completeStructure_of_closed
      (Bridge.isOrientableB_halfSpace_of_isOrientableManifold hor) hirr.toManifold3
      (by rw [TopManifold.boundary_eq_other_of_chartedSpace, hb]) hg
  rcases isPi1Injective_manifoldBoundary_or_solidTorus hirr hbd with hinj | ⟨⟨e⟩⟩
  · exact seifert_or_finiteVolume_of_isGeomAtoroidal
      ⟨inferInstance, inferInstance, hor, hirr, hb, hbd, hinj⟩ hg
  · exact .inl ⟨nonempty_seifertFibration_solidTorus.some.map
      ((Homeomorph.prodComm _ _).trans e.symm)⟩

/-- **Atoroidal manifolds are geometric.**  A geometrically atoroidal compact connected orientable
irreducible manifold is Seifert fibred or has a complete hyperbolic structure on its interior. -/
theorem seifertFibration_or_completeStructure (hor : Canon.IsOrientableManifold 3 P)
    (hirr : Canon.IsIrreducible P) (hg : IsGeomAtoroidal P) :
    Nonempty (SeifertFibration P) ∨
      Nonempty (Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ) := by
  by_cases htor : ∀ z ∈ Canon.manifoldBoundary 3 P,
      Nonempty (↥(connectedComponentIn (Canon.manifoldBoundary 3 P) z) ≃ₜ Circle × Circle)
  · exact (seifertFibration_or_completeStructure_of_toral hor hirr htor hg).imp_right
      fun ⟨H, _⟩ => ⟨H⟩
  · push Not at htor
    obtain ⟨z, hz, hzT⟩ := htor
    rw [← TopManifold.boundary_eq_other_of_other hor.1] at hz hzT
    exact .inr (exists_completeStructure_compl_boundary P hor hirr.toManifold3 ⟨z, hz, hzT⟩ hg)

/-- **Existence.**  A compact connected orientable irreducible manifold has a geometric family of
tori, with finite volumes when its boundary consists of tori. -/
theorem exists_isGeometricFamily {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    [CompactSpace X] [ConnectedSpace X] (hX : Manifold.IsOrientableB (𝓡∂ 3) X)
    (hirr : IsIrreducible X) :
    ∃ 𝒯 : Set (Set X),
      IsGeometricFamily 𝒯 ∧ (HasToralBoundary X → HasFiniteVolumeOff (⋃₀ 𝒯)) := by
  obtain ⟨S, hS⟩ := exists_topBandFamily hX hirr
  have hone : IsManifold (𝓡∂ 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hX
  have hirr' : Canon.IsIrreducible X := hirr.toOther (.ofOther hor.1)
  obtain ⟨𝒯, h𝒯, hgeo⟩ := exists_isGeometricFamily_of_pieces S
    (fun v => HasToralBoundary X → v < ⊤) fun y hy => by
    have hcpt : CompactSpace ↥(S.piece y) :=
      isCompact_iff_compactSpace.1 (S.isClosed_piece hy).isCompact
    have hconn : ConnectedSpace ↥(S.piece y) :=
      isConnected_iff_connectedSpace.1 ⟨⟨y, S.mem_piece hy⟩, S.isPreconnected_piece y⟩
    have horP := S.isOrientableManifold_piece hy hor
    have hirrP := S.isIrreducible_piece hy hirr'
    by_cases hT : HasToralBoundary X
    · refine (seifertFibration_or_completeStructure_of_toral horP hirrP (fun z hz =>
        nonempty_torus_component_piece S hy ⟨z, hz⟩ fun hzX => ?_) (hS y hy)).imp_right
        fun ⟨H, hH⟩ => ⟨H, fun _ => hH⟩
      have hT' := hT (z : X) (by rwa [TopManifold.boundary_eq_other_of_chartedSpace])
      rwa [TopManifold.boundary_eq_other_of_chartedSpace] at hT'
    · exact (seifertFibration_or_completeStructure horP hirrP (hS y hy)).imp_right
        fun ⟨H⟩ => ⟨H, fun h => absurd h hT⟩
  refine ⟨𝒯, h𝒯, fun hT x hx hF => ?_⟩
  obtain ⟨H, hH⟩ := (hgeo x hx).resolve_left (not_nonempty_iff.2 hF)
  exact ⟨H, hH hT⟩

end Manifold3.GeometricDecompositionExistence

end
