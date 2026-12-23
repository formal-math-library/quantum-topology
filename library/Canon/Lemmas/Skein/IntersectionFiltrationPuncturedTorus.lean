/-
The filtration of the skein algebra of the once-punctured torus associated to the edges of its
ideal triangulation: the class of the curve `Circle × {-1}`.
-/
import Canon.Skein.IntersectionFiltration
import Canon.Lemmas.Skein.PuncturedTorusWeight
import Canon.Lemmas.Surface.IdealTriangulationEdges
import Canon.Lemmas.Surface.PuncturedTorusArcs
import Canon.Lemmas.Surface.PuncturedTorusTriangulation

/-!
# A curve of the once-punctured torus in the filtration of its ideal triangulation

The curve `Circle × {-1}` of the once-punctured torus has the intersection numbers `0`, `1`, `1`
with the three edges of the ideal triangulation `Surface.IdealTriangulation.puncturedTorus`.  Its
class lies in the term `F_2` of the filtration of the skein algebra associated to the three
edges and, when `A + A⁻¹ = 1` and `2 ≠ 0`, not in the term `F_1`.  This file contains lemmas
only.
-/

open scoped Manifold ContDiff

open Set Surface

namespace Skein

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- The class of the curve `Circle × {-1}` of the once-punctured torus lies in the term `F_2` of
the filtration associated to the three edges of the ideal triangulation. -/
theorem curveClass_neg_meridian_mem_intersectionFiltration_two :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∈
      intersectionFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 := by
  refine Submodule.subset_span ⟨_, ⟨isMulticurve_puncturedTorus_neg_meridian, ?_⟩, rfl⟩
  rw [IdealTriangulation.sum_image_edgeSet, Fin.sum_univ_three,
    IdealTriangulation.puncturedTorus_edgeSet_zero, IdealTriangulation.puncturedTorus_edgeSet_one,
    IdealTriangulation.puncturedTorus_edgeSet_two,
    geometricIntersection_puncturedTorus_neg_meridian_meridian_arc,
    geometricIntersection_puncturedTorus_neg_meridian_longitude_arc,
    geometricIntersection_puncturedTorus_neg_meridian_diagonal_arc]
  rfl

open Classical in
/-- When `A + A⁻¹ = 1` and `2 ≠ 0`, the class of the curve `Circle × {-1}` of the once-punctured
torus does not lie in the term `F_1` of the filtration associated to the three edges of the
ideal triangulation. -/
theorem curveClass_neg_meridian_notMem_intersectionFiltration_one
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} ∉
      intersectionFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 1 := by
  intro h
  refine PuncturedTorusWeight.curveClass_neg_meridian_notMem_span_of_weight_le_one o A hA h2
    (Submodule.span_mono (image_mono ?_) h)
  rintro S ⟨hS, hle⟩
  refine ⟨hS, ?_⟩
  rw [IdealTriangulation.sum_image_edgeSet, Fin.sum_univ_three,
    IdealTriangulation.puncturedTorus_edgeSet_zero, IdealTriangulation.puncturedTorus_edgeSet_one,
    IdealTriangulation.puncturedTorus_edgeSet_two] at hle
  exact_mod_cast hle

end Skein
