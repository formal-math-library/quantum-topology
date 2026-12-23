/-
The cylinder over the 2-sphere has an ordered triangulation with a tetrahedron.
-/
import Canon.Lemmas.Triangulation.PrismTriangulation
import Canon.Lemmas.Triangulation.SimplicialComplexLink
import Canon.Topology.ThreeManifold.TuraevViro.StateSumTQFT

/-!
# An ordered triangulation of the cylinder over the 2-sphere

The prism over the boundary of a tetrahedron triangulates `S² × [0, 1]`.  Its vertices can be
ordered, and the bottom copies of three vertices with the top copy of the last one span a
tetrahedron.

## Main results

* `OrderedTriangulation.exists_simplex_of_mem_faces`: the vertices of a face in increasing order.
* `OrderedTriangulation.exists_simplex_sphere_prod_unitInterval`: the triangulation.
-/

open TriangulationB

namespace OrderedTriangulation

/-- A face with `k + 1` vertices is a `k`-simplex when its vertices are listed in increasing
order. -/
theorem exists_simplex_of_mem_faces {M : Type*} [TopologicalSpace M] (T : OrderedTriangulation M)
    {k : ℕ} {s : Finset (EuclideanSpace ℝ (Fin T.N))} (hs : s ∈ T.complex.faces)
    (hk : s.card = k + 1) : ∃ σ : T.Simplex k, (Finset.univ.image σ.1).map T.vertex = s := by
  classical
  let r : Finset (Fin T.card) := Finset.univ.filter fun i => T.vertex i ∈ s
  have hr : r.map T.vertex = s := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, r]
    refine ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ?_⟩
    have hv : x ∈ T.complex.vertices := T.complex.mem_vertices.2
      (T.complex.down_closed hs (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x))
    let := T.vertexOrder
    let e := monoEquivOfFin T.complex.vertices (k := T.card) rfl
    have he : T.vertex (e.symm ⟨x, hv⟩) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hv⟩)
    exact ⟨_, by rwa [he], he⟩
  have hc : r.card = k + 1 := by rw [← hk, ← hr, Finset.card_map]
  have hi : Finset.univ.image (r.orderEmbOfFin hc) = r := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Finset.range_orderEmbOfFin]
  exact ⟨⟨r.orderEmbOfFin hc, (r.orderEmbOfFin hc).strictMono, by rwa [hi, hr]⟩, by rw [hi, hr]⟩

/-- The cylinder over the 2-sphere has an ordered triangulation with a tetrahedron. -/
theorem exists_simplex_sphere_prod_unitInterval :
    ∃ T : OrderedTriangulation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval),
      Nonempty (T.Simplex 3) := by
  classical
  obtain ⟨e⟩ := SimplexBall.nonempty_homeomorph_sphere 2
  let S : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TriangulationB.ofHomeomorph (AbstractSimplicialComplex.simplexBoundaryB 2)
      ((Homeomorph.setCongr (stdRealization_simplexBoundaryB 2)).trans e)
  obtain ⟨f⟩ := nonempty_homeomorph_space_euclideanComplex S.prismComplex
  let T : OrderedTriangulation
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) :=
    ⟨⟨_, euclideanComplex S.prismComplex, finite_faces_euclideanComplex _,
      f.trans S.prismTriangulation.toHomeomorph⟩, linearOrderOfSTO WellOrderingRel⟩
  let s : Finset (Fin (2 + 2 + (2 + 2))) := {0, 1, 2, 6}
  have hs : s ∈ S.prismComplex.faces :=
    ⟨⟨⟨prismProj (2 + 2) 0, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩,
      (by decide : s.image (prismProj (2 + 2)) ≠ Finset.univ)⟩,
      (by decide : ∀ a b : Fin (2 + 2), Fin.natAdd (2 + 2) a ∈ s → Fin.castAdd (2 + 2) b ∈ s →
        b ≤ a)⟩
  obtain ⟨σ, -⟩ := T.exists_simplex_of_mem_faces (k := 3) ⟨s, hs, rfl⟩
    (Finset.card_image_of_injective _ linearIndependent_euclideanSpace_single.injective)
  exact ⟨T, ⟨σ⟩⟩

end OrderedTriangulation
