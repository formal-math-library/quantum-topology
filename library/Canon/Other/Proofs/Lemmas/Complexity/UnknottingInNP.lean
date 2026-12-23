import Canon.Other.Proofs.Complexity.UnknotRecognition
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Key
import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Pattern
import Canon.Other.Proofs.Lemmas.Complexity.UnknottingVerifier
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Existence
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Represents
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.UnknottedCode
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Cochain
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.PatternUnknot
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.SpanningPattern

/-!
# Unknotting by vertex discs of lattice polygons

A vertex disc of the grid exterior of a lattice polygon shows that the polygon is unknotted, a
spanning pattern in the exterior gives such a disc, and the lattice polygon of a valid layout has
the type of the knot of its code. An unknotted lattice polygon has a spanning pattern, so the
unknotting problem is in NP.

## Main results

* `Canon.IsLatticePolygon.isUnknot_of_isVertexDisc`
* `Canon.IsLatticePolygon.exists_isVertexDisc`
* `Canon.Complexity.unknottingLanguage_mem_NP`
-/

-- the instances on nested products of the vertices need a longer search
set_option synthInstance.maxSize 500

namespace Canon

open LatticePolygon GridExterior GridPoint TetraComplex Complexity

/-- A lattice polygon has meridians. -/
theorem IsLatticePolygon.meridians_nonempty {L : List (ℤ × ℤ × ℤ)} (h : IsLatticePolygon L) :
    (meridians L).Nonempty :=
  Finset.image_nonempty.2 (Finset.nonempty_range_iff.2 h.length_pos.ne')

/-- A lattice polygon whose exterior has a vertex disc is unknotted. -/
theorem IsLatticePolygon.isUnknot_of_isVertexDisc {L : List (ℤ × ℤ × ℤ)} (h : IsLatticePolygon L)
    {v : Finset GridPoint → Finset GridPoint → ℕ}
    (hv : NormalDisc.IsVertexDisc (exterior L) (meridians L) v) {K : Knot}
    (hK : K.type = Polygon.type _ h.isEmbedded_polygon) : K.1.IsUnknot :=
  have hs := hv.isSpanning_ofVector h.isPseudoManifold_exterior h.hasEqualParity_meridians
    h.meridians_nonempty
  h.isUnknot_of_isSpanning (isReduced_ofVector h.isPseudoManifold_exterior hv.admissible)
    hs.2 hs.1 hK

/-- The exterior of a lattice polygon with a spanning pattern has a vertex disc. -/
theorem IsLatticePolygon.exists_isVertexDisc {L : List (ℤ × ℤ × ℤ)} (h : IsLatticePolygon L)
    (hP : ∃ P : (exterior L).Pattern, P.IsSpanning (meridians L)) :
    ∃ v, NormalDisc.IsVertexDisc (exterior L) (meridians L) v := by
  obtain ⟨ε, hε⟩ := GridPoint.exists_isOrientation (exteriorCells L)
  obtain ⟨v, hv, hvec, hspan, hc⟩ := exists_vertex_isSpanning h.isPseudoManifold_exterior hε
    (GridPoint.isExact_kuhnComplex _) h.hasEqualParity_meridians h.meridians_nonempty hP
  exact ⟨v, NormalDisc.isVertexDisc_of_isSpanning h.isPseudoManifold_exterior
    h.hasEqualParity_meridians h.meridians_nonempty hv hvec hspan hc⟩

namespace Complexity

open UnorientedDiagram

/-- The unknotting problem is in NP. -/
theorem unknottingLanguage_mem_NP : unknottingLanguage ∈ NP := by
  refine mem_NP_of_layoutDiscs (fun D hD => ?_)
    (fun D _ hk h0 => isUnknotted_of_numCrossings_eq_zero hk h0)
    (fun D hD => hD.exists_isValid_layout)
    (fun D P hk hn hP => hP.isLatticePolygon_latticePolygon hk hn)
    fun D P _ hk hn hP => ?_
  · obtain ⟨hk, L, hL, -⟩ := hD
    exact ⟨hL.isPlanar, hk⟩
  · have h := hP.isLatticePolygon_latticePolygon hk hn
    obtain ⟨K, hK, -, hiff⟩ := hP.exists_knot_type_eq hk hn h.isEmbedded_polygon
    exact ⟨fun hu => h.exists_isVertexDisc (h.exists_isSpanning hK (hiff.1 hu)),
      fun ⟨v, hv⟩ => hiff.2 (h.isUnknot_of_isVertexDisc hv hK)⟩

end Complexity

end Canon
