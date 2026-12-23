/-
The link of a vertex of a simplicial complex.
-/
import Canon.SimplicialComplex.SingularManifold
import Canon.Lemmas.GarsideBaxter.Polyhedron.DeleteVertex

/-!
# The link of a vertex

A complex is pushed off a vertex `v` through the link of `v`, the faces that avoid `v` and span a
face together with it.  This is the link of the simplex `{v}`, also when `v` is no vertex of the
complex: then both have no faces.

## Main results

* `Published3.Links.VertexLink.linkAt_eq_link`: the two links are equal.
* `Published3.Links.VertexLink.faces_link_eq_empty`: the link of a point that is no vertex.
-/

namespace Published3.Links.VertexLink

open GarsideBaxter.Polyhedron

variable {V : Type*} [DecidableEq V] (L : PreAbstractSimplicialComplex V) (v : V)

/-- The faces that avoid `v` and span a face with it are the link of the simplex `{v}`. -/
theorem linkAt_eq_link : linkAt L v = L.link {v} := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  change s.Nonempty ∧ v ∉ s ∧ insert v s ∈ L.faces ↔
    s.Nonempty ∧ Disjoint s {v} ∧ s ∪ {v} ∈ L.faces
  rw [Finset.disjoint_singleton_right, Finset.union_comm, ← Finset.insert_eq]

/-- The link of a point that is no vertex of the complex has no faces. -/
theorem faces_link_eq_empty (hv : v ∉ L.vertices) : (L.link {v}).faces = ∅ := by
  rw [← linkAt_eq_link]
  exact Set.eq_empty_of_forall_notMem fun s hs => hv ((L.isRelLowerSet_faces hs.2.2).2
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self v s)) (Finset.singleton_nonempty v))

end Published3.Links.VertexLink
