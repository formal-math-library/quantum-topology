import Canon.Lemmas.Quantum.HamiltonianSchema
import Canon.Lemmas.Triangulation.SphereFan
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Complexes that triangulate closed surfaces, and complexes that do not

The boundary of the tetrahedron triangulates the sphere, and the disjoint union of two
triangulated closed surfaces is one. A complex whose realisation is a single point triangulates
no closed surface: a plane has no isolated point.
-/

namespace Quantum

/-- The boundary of the tetrahedron triangulates a closed surface, the sphere. -/
theorem isSurfaceComplex_simplexBoundary :
    IsSurfaceComplex (AbstractSimplicialComplex.simplexBoundaryB 2) :=
  isSurfaceComplex_complex (TriangulationB.ofHomeomorph
    (AbstractSimplicialComplex.simplexBoundaryB 2) SphereFan.base.homeo)

/-- A complex with a nonempty realisation that is a single point triangulates no closed
surface: the image of a chart would be an open point of the plane. -/
theorem not_isSurfaceComplex_of_subsingleton {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    [Subsingleton K.stdRealization] [Nonempty K.stdRealization] : ¬IsSurfaceComplex K := by
  rintro ⟨hK⟩
  let x : K.stdRealization := Classical.arbitrary _
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have himg : e.target = {e x} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨e.map_source (mem_chart_source _ x), fun y hy => ?_⟩
    rw [← e.right_inv hy, Subsingleton.elim (e.symm y) x]
  have hopen : IsOpen ({e x} : Set (EuclideanSpace ℝ (Fin 2))) := himg ▸ e.open_target
  exact not_isOpen_singleton (e x) hopen

end Quantum
