/-
The polyhedron of a simplicial complex as a set of functions on its vertices.
-/
import Canon.Lemmas.GarsideBaxter.Polyhedron.Basic
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Polyhedra as sets of weight functions

A proof on Artin groups takes the polyhedron of a simplicial complex as a set of functions on the
vertices.  These are the coordinate functions of the points of the standard realisation, and the
inclusion of the polyhedron of a subcomplex is that of its standard realisation.

## Main results

* `Published3.Links.PolyhedronCarrier.carrier_eq_image`: the polyhedron.
* `Published3.Links.PolyhedronCarrier.inclusion_eq`: the inclusion of a subcomplex.
-/

open GarsideBaxter.Polyhedron

namespace Published3.Links.PolyhedronCarrier

variable {V : Type*} [DecidableEq V] {K L : PreAbstractSimplicialComplex V}

/-- **The polyhedron** consists of the coordinate functions of the points of the standard
realisation. -/
theorem carrier_eq_image (K : PreAbstractSimplicialComplex V) :
    carrier K = (fun (z : V →₀ ℝ) (v : V) => z v) '' K.realization.space := by
  ext z
  rw [mem_carrier]
  constructor
  · rintro ⟨σ, hσ, h⟩
    refine ⟨Finsupp.onFinset σ z fun v hv => by_contra fun hσ => hv (h.2.1 v hσ), ?_, rfl⟩
    exact (Geometry.SimplicialComplex.mem_space_onFinsupp K _).2 ⟨σ, hσ, h.1, h.2.2, h.2.1⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨σ, hσ, h⟩ := (Geometry.SimplicialComplex.mem_space_onFinsupp K _).1 hy
    exact ⟨σ, hσ, h.1, h.2.2, h.2.1⟩

/-- The points of the standard realisation as points of the polyhedron. -/
def ofSpace (K : PreAbstractSimplicialComplex V) (y : K.realization.space) : carrier K :=
  ⟨fun v => y.1 v, (carrier_eq_image K).symm ▸ ⟨y.1, y.2, rfl⟩⟩

/-- Every point of the polyhedron comes from exactly one point of the standard realisation. -/
theorem bijective_ofSpace (K : PreAbstractSimplicialComplex V) :
    Function.Bijective (ofSpace K) := by
  refine ⟨fun y z h => Subtype.ext (Finsupp.ext (congrFun (congrArg Subtype.val h))), fun z => ?_⟩
  obtain ⟨y, hy, h⟩ := (carrier_eq_image K).subset z.2
  exact ⟨⟨y, hy⟩, Subtype.ext h⟩

/-- A larger complex has a larger standard realisation. -/
theorem space_mono (h : K ≤ L) : K.realization.space ⊆ L.realization.space := fun y hy => by
  obtain ⟨σ, hσ, hy⟩ := (Geometry.SimplicialComplex.mem_space_onFinsupp K _).1 hy
  exact (Geometry.SimplicialComplex.mem_space_onFinsupp L _).2 ⟨σ, h hσ, hy⟩

/-- **The inclusion of a subcomplex** is the inclusion of the standard realisations. -/
theorem inclusion_eq (h : K ≤ L) (y : K.realization.space) :
    inclusion h (ofSpace K y) = ofSpace L (Set.inclusion (space_mono h) y) :=
  rfl

end Published3.Links.PolyhedronCarrier
