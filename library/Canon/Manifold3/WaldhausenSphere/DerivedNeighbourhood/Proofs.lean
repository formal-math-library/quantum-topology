/-
Smooth regular neighbourhoods and derived neighbourhoods: the proof.
-/
import Canon.Lemmas.Links3.Proofs.Topology.CompactIsotopy
import Canon.Lemmas.RegularNeighbourhood.DerivedNeighbourhood
import Canon.Lemmas.RegularNeighbourhood.Proofs.Uniqueness
import Canon.Lemmas.RegularNeighbourhood.SmoothNeighbourhood
import Canon.Lemmas.RegularNeighbourhood.SublevelManifold

/-!
# Smooth regular neighbourhoods and derived neighbourhoods: the proof

* `ComparisonTheorems.RegularNeighbourhood.isotopic_derivedNeighbourhood_proved`: around a compact
  polyhedron in three-space the regular neighbourhoods given by smooth functions are those given by
  triangulations, up to ambient isotopy.
-/

open Geometry Manifold3 Published3 Set
open scoped Manifold ContDiff

namespace ComparisonTheorems.RegularNeighbourhood

/-- Sets that are isotopic with compact support are so by a homeomorphism that is isotopic to the
identity with compact support. -/
private theorem exists_isCompactlyIsotopicToOne {X : Type*} [TopologicalSpace X] {A B : Set X} :
    Surface.IsotopicWithCompactSupport A B → ∃ h, IsCompactlyIsotopicToOne univ h ∧ h '' A = B :=
  fun ⟨F, hF, h0, ⟨K, hK, hfix⟩, h⟩ => ⟨F 1, Links.CompactIsotopy.isMovedWithin_iff.1
    ⟨F, K, hK, subset_univ K, hF, h0, rfl, hfix⟩, h⟩

/-- **Smooth regular neighbourhoods are derived neighbourhoods.**

Route: a derived neighbourhood exists by `exists_isDerivedNeighbourhood` and collapses onto the
polyhedron by `IsDerivedNeighbourhood.polyhedronCollapses`.  It is isotopic to a smooth sublevel
neighbourhood by `IsDerivedNeighbourhood.exists_smooth`: all choices of the centres give isotopic
sets (`IsFullNeighbourhood.isotopic_derived`), and so do all compact neighbourhoods that are
star-shaped along the join lines (`IsFullNeighbourhood.isotopic_of_starShaped`), among them the
sublevel sets of a smooth function (`exists_isSmoothRegularNeighbourhood`).  Two smooth sublevel
neighbourhoods are isotopic by `isotopic_of_isSmoothRegularNeighbourhood`: they shrink along the
gradient flows until one lies in the other, and the region between them is a product by
`isProductRegion_of_bijective`.

Departure: the uniqueness of derived neighbourhoods, in the source a theorem of piecewise linear
topology, is not used; it follows from that of the smooth ones. -/
theorem isotopic_derivedNeighbourhood_proved
    (T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hT : T.faces.Finite) :
    (∃ N, IsSmoothRegularNeighbourhood T.space N) ∧
    (∀ N R, IsSmoothRegularNeighbourhood T.space N → IsDerivedNeighbourhood T.space R →
      ∃ h, IsCompactlyIsotopicToOne univ h ∧ h '' N = R) ∧
    ((∀ N, IsSmoothRegularNeighbourhood T.space N →
        ∃ h, IsCompactlyIsotopicToOne univ h ∧ IsDerivedNeighbourhood T.space (h '' N)) ∧
      ∀ R, IsDerivedNeighbourhood T.space R →
        ∃ h, IsCompactlyIsotopicToOne univ h ∧ IsSmoothRegularNeighbourhood T.space (h '' R)) ∧
    (∀ N N', IsSmoothRegularNeighbourhood T.space N → IsSmoothRegularNeighbourhood T.space N' →
      ∃ h, IsCompactlyIsotopicToOne univ h ∧ h '' N = N') ∧
    ∀ N, IsSmoothRegularNeighbourhood T.space N →
      CompactSpace N ∧
        (∃ _ : ChartedSpace (EuclideanHalfSpace 3) N, IsManifold (𝓡∂ 3) ∞ N) ∧
        ∀ h, IsCompactlyIsotopicToOne univ h → IsDerivedNeighbourhood T.space (h '' N) →
          SimplicialComplex.PolyhedronCollapses (h '' N) T.space := by
  have key : ∀ N R, IsSmoothRegularNeighbourhood T.space N → IsDerivedNeighbourhood T.space R →
      ∃ h, IsCompactlyIsotopicToOne univ h ∧ h '' N = R := fun N R hN hR => by
    obtain ⟨N', hN', h⟩ := hR.exists_smooth
    exact exists_isCompactlyIsotopicToOne ((isotopic_of_isSmoothRegularNeighbourhood hN hN').trans h)
  obtain ⟨R, hR⟩ := exists_isDerivedNeighbourhood ⟨T, hT, rfl⟩
  refine ⟨hR.exists_smooth.imp fun _ => And.left, key, ⟨fun N hN => ?_, fun R' hR' => ?_⟩,
    fun N N' hN hN' => exists_isCompactlyIsotopicToOne
      (isotopic_of_isSmoothRegularNeighbourhood hN hN'),
    fun N hN => ⟨isCompact_iff_compactSpace.1 hN.2.1, exists_isManifold hN,
      fun _ _ h => h.polyhedronCollapses⟩⟩
  · obtain ⟨h, hh, hNR⟩ := key N R hN hR
    exact ⟨h, hh, hNR ▸ hR⟩
  · obtain ⟨N, hN, h⟩ := hR'.exists_smooth
    obtain ⟨h, hh, hRN⟩ := exists_isCompactlyIsotopicToOne h.symm
    exact ⟨h, hh, hRN ▸ hN⟩

end ComparisonTheorems.RegularNeighbourhood
