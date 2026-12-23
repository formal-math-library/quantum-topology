import Canon.Published3.SimplicialComplex.OneSkeleton

/-!
# Lemmas on the one-skeleton of a simplicial complex
-/

namespace Published3.SimplicialComplex

variable {V : Type*} {K : PreAbstractSimplicialComplex V}

/-- The points of a simplex are vertices of the complex. -/
theorem mem_vertices {s : Finset V} (hs : s ∈ K.faces) {v : V} (hv : v ∈ s) : v ∈ K.vertices :=
  (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)

/-- Two vertices are adjacent in the one-skeleton when they are the vertices of a one-dimensional
simplex. -/
theorem oneSkeleton_adj_iff [DecidableEq V] (v w : K.vertices) :
    (oneSkeleton K).Adj v w ↔ v ≠ w ∧ {v.1, w.1} ∈ K.faces := by
  refine and_congr_right fun _ => ⟨fun ⟨s, hs, hv, hw⟩ => ?_, fun h => ⟨_, h, by simp⟩⟩
  exact (K.isRelLowerSet_faces hs).2 (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw))
    (Finset.insert_nonempty _ _)

end Published3.SimplicialComplex
