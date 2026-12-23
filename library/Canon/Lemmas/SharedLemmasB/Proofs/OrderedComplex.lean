import Canon.Bridge.Proofs.StateSum.SingularManifold
import Canon.Topology.PiecewiseLinear.SimplicialManifold

/-!
# Simplicial complexes with ordered simplices

An `OrderedSimplicialComplex` on an index set may leave some indices unused, a
`Canon.OrderedSimplicialComplex` has every index as a vertex. With this condition the two notions
agree. The ordered complex of a triangulation corresponds to the one in which the vertices of each
simplex are ordered by their numbers.
-/

namespace SharedLemmasB

variable {V : Type*} [DecidableEq V]

/-- The ordered simplicial complexes in which every index is a vertex are the other ordered
simplicial complexes: the faces and the order of each face are the same. -/
def orderedComplexEquiv :
    {K : OrderedSimplicialComplex V // ∀ v, {v} ∈ K.faces} ≃ Canon.OrderedSimplicialComplex V where
  toFun K :=
    { toPreAbstractSimplicialComplex := K.1.toPreAbstractSimplicialComplex
      singleton_mem := K.2
      rel := K.1.lt
      mem_of_rel h := by
        obtain ⟨s, hs, hv, hw⟩ := K.1.exists_mem_of_lt h
        exact (K.1.isRelLowerSet_faces hs).2
          (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)
      rel_irrefl := K.1.irrefl
      rel_trans := K.1.trans _
      rel_or_rel := K.1.total _ }
  invFun K :=
    { val :=
        { toPreAbstractSimplicialComplex := K.toPreAbstractSimplicialComplex
          lt := K.rel
          exists_mem_of_lt h := ⟨_, K.mem_of_rel h, Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          irrefl := K.rel_irrefl
          trans _ := K.rel_trans
          total _ := K.rel_or_rel }
      property := K.singleton_mem }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The ordered complex of a triangulation has the simplices of the triangulation, and two vertices
of a common simplex are ordered by their numbers. -/
theorem orderedComplexEquiv_symm_toOtherOrdered {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) :
    (orderedComplexEquiv.symm T.toOtherOrdered).1.faces = T.faces ∧
      ∀ v w, (orderedComplexEquiv.symm T.toOtherOrdered).1.lt v w ↔
        v < w ∧ ∃ s ∈ T.faces, v ∈ s ∧ w ∈ s := by
  refine ⟨rfl, fun v w => and_congr_right fun _ => ⟨fun h => ⟨_, h, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, fun ⟨s, hs, hv, hw⟩ => ?_⟩⟩
  exact (T.complex.isRelLowerSet_faces hs).2
    (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)

end SharedLemmasB
