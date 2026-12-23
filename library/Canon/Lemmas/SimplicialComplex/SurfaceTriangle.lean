/-
Triangles of a closed combinatorial surface: every vertex of a combinatorial `2`-manifold lies in
a face with three vertices, because its link, a combinatorial circle, is not a finite set of
points. Hence reversing an orientation of a combinatorial `2`-manifold with a vertex changes it.
-/
import Canon.Lemmas.SimplicialComplex.ImageOrientation
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Lemmas.SimplicialComplex.Points

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The polyhedron of the boundary of the standard `2`-simplex is infinite: it contains an
edge. -/
theorem infinite_space_stdSimplexBoundary_two : (stdSimplexBoundary 2).space.Infinite := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine infinite_space_of_mem_faces_of_ne
    (s := ({0, 1} : Finset (Fin 3)).image fun i => Finsupp.single i (1 : ℝ))
    (p := Finsupp.single 0 1) (q := Finsupp.single 1 1) ?_ ?_ ?_ ?_
  · exact (image_single_mem_faces_onFinsupp _ _).2 ⟨by decide, by decide⟩
  · exact Finset.mem_image.2 ⟨0, by decide, rfl⟩
  · exact Finset.mem_image.2 ⟨1, by decide, rfl⟩
  · exact fun h => h01 (single_one_injective h)

/-- Every vertex of a combinatorial `2`-manifold is the first vertex of a face with three
vertices: its link is a combinatorial circle, which has an edge. -/
theorem IsCombinatorialManifold.exists_isOrderedFace_two [DecidableEq E]
    {K : SimplicialComplex ℝ E} (hK : K.IsCombinatorialManifold 2) {v : E}
    (hv : v ∈ K.vertices) : ∃ f : Fin 3 → E, K.IsOrderedFace f ∧ f 0 = v := by
  obtain ⟨e⟩ : (K.link {v}).IsCombinatorialSphere 1 := hK.2 v hv
  have hinf : (K.link {v}).space.Infinite := fun hfin =>
    infinite_space_stdSimplexBoundary_two (Set.finite_coe_iff.1
      (@Finite.of_equiv _ _ (Set.finite_coe_iff.2 hfin) e.toEquiv))
  have hfin : (K.link {v}).faces.Finite := hK.1.subset fun t ht => ht.1
  obtain ⟨t, ht, p, hp, q, hq, hpq⟩ := (infinite_space_iff_exists_mem_faces_ne hfin).1 hinf
  have hvt : v ∉ t := Finset.disjoint_singleton_left.1 ht.2.1
  have hvp : v ≠ p := fun h => hvt (h ▸ hp)
  have hvq : v ≠ q := fun h => hvt (h ▸ hq)
  refine ⟨![v, p, q], ⟨?_, ?_⟩, rfl⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · refine K.down_closed ht.2.2 ?_ ⟨v, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    fin_cases i
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self v)
    · exact Finset.mem_union_right _ hp
    · exact Finset.mem_union_right _ hq

/-- Reversing an orientation of a combinatorial `2`-manifold that has a vertex changes it. -/
theorem IsCombinatorialManifold.reverse_ne [DecidableEq E] {K : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialManifold 2) {v : E} (hv : v ∈ K.vertices) (ω : K.Orientation 2) :
    ω.reverse ≠ ω := by
  obtain ⟨f, hf, -⟩ := hK.exists_isOrderedFace_two hv
  exact ω.reverse_ne hf

end Geometry.SimplicialComplex
