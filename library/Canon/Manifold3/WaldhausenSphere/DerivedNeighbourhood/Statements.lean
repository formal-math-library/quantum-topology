/-
Smooth regular neighbourhoods and derived neighbourhoods: the statement.
-/
import Canon.Manifold3.WaldhausenSphere
import Canon.Manifold3.WaldhausenSphere.DerivedNeighbourhood
import Canon.Published3.Topology.CompactIsotopy
import Canon.Topology.PiecewiseLinear.Collapse

/-!
# Smooth regular neighbourhoods and derived neighbourhoods: the statement

* `ComparisonTheorems.RegularNeighbourhood.isotopic_derivedNeighbourhood`: around a compact polyhedron in
  three-space the regular neighbourhoods given by smooth functions are those given by
  triangulations, up to ambient isotopy.
-/

open Geometry Manifold3 Published3 Set
open scoped Manifold ContDiff

namespace ComparisonTheorems.RegularNeighbourhood

/-- **Smooth regular neighbourhoods are derived neighbourhoods.**  Let `X` be a compact polyhedron
in `ℝ³`, the polyhedron of the finite simplicial complex `T`.

1. There are smooth sublevel neighbourhoods of `X`.
2. Every smooth sublevel neighbourhood `N` of `X` is carried onto every derived neighbourhood `R` of
   `X` by an ambient isotopy with compact support.

Consequently every smooth sublevel neighbourhood is ambient isotopic to a derived one, and every
derived neighbourhood to a smooth one.  Any two smooth sublevel neighbourhoods are ambient isotopic.
Each of them is a compact smooth 3-manifold with boundary, and after an isotopy onto a derived
neighbourhood it collapses onto `X`.

Catalogue: qt-thm-w-std-bridge-1-38-is-smooth-regular-neighbourhood
First proved or stated (we believe): This library. -/
theorem isotopic_derivedNeighbourhood (T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (hT : T.faces.Finite) :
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
          SimplicialComplex.PolyhedronCollapses (h '' N) T.space :=
  sorry

end ComparisonTheorems.RegularNeighbourhood
