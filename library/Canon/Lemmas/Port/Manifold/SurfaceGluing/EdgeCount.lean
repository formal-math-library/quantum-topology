import Canon.Lemmas.Port.Notions.Manifold.Surface.IdealArc
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue
import Canon.Lemmas.Port.Manifold.DiscTriangulation.Face
import Canon.Lemmas.Port.Notions.Manifold.Surface.IdealTriangulation

/-!
# The edges of a surface cut along one arc

The open faces of a triangulation are interior, so when a surface is cut along an edge exactly two
edges of the pieces lie over that edge and one over each other edge.
-/

noncomputable section

open Set
open scoped Manifold

namespace Port

variable {S : MarkedSurface}

/-- Open faces lie in the interior of the surface. -/
lemma IdealTriangulation.face_mem_interior (T : IdealTriangulation S) (f : Fin T.numFaces)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangleInterior) :
    T.face f z ∈ S.interior := by
  obtain ⟨g, -, -, hg⟩ := T.face_positive f z hz
  set L := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.face f) z
  set v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) := fun i =>
    (![L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1)] :
      Fin 2 → EuclideanSpace ℝ (Fin 2)) (Fin.cast finrank_euclideanSpace_fin i)
  have hli : LinearIndependent ℝ v := by
    by_contra h
    exact hg.ne' (g.map_linearDependent _ h)
  have hL : Function.Surjective L.toLinearMap := by
    refine LinearMap.range_eq_top.1 (eq_top_iff.2 ((hli.span_eq_top_of_card_eq_finrank'
      (Fintype.card_fin _)).symm.le.trans (Submodule.span_le.2 ?_)))
    rintro _ ⟨i, rfl⟩
    show (![_, _] : Fin 2 → EuclideanSpace ℝ (Fin 2)) (Fin.cast finrank_euclideanSpace_fin i) ∈ _
    generalize Fin.cast finrank_euclideanSpace_fin i = j
    fin_cases j <;> exact ⟨_, rfl⟩
  exact (((T.face_contMDiffOn f).contMDiffAt
    (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hz)).mdifferentiableAt
      (by simp)).isInteriorPoint_of_surjective_mfderiv hL BoundarylessManifold.isInteriorPoint

end Port

end
