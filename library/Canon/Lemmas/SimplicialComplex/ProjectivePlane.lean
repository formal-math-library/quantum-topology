/-
The six-vertex projective plane has no boundary and no orientation.
-/
import Canon.Lemmas.CWComplex.HemiIcosahedron
import Canon.Lemmas.SimplicialComplex.BoundaryMap
import Canon.Lemmas.SimplicialComplex.SphereOrientation

/-!
# The six-vertex projective plane has no orientation

The hemi-icosahedron is the triangulation of the real projective plane with six vertices and ten
triangles, given by the table `HemiIcosahedron.facet`.  This file treats it as an abstract
simplicial complex with the vertices `0 < 1 < ⋯ < 5` and its simplicial chains.

* `HemiIcosahedron.mem_complex_iff`: its simplices are the non-empty subsets of the ten
  triangles.
* `HemiIcosahedron.boundary_complex`: it has no boundary in dimension `2`, each edge being a
  face of two triangles.
* `HemiIcosahedron.eq_zero_of_d_eq_zero`: its only simplicial `2`-cycle with integer
  coefficients is `0`.
* `Geometry.SimplicialComplex.isEmpty_cycleOrientation_hemiIcosahedron`: its standard
  realisation has no orientation in dimension `2`, for any order of its vertices.
-/

open Finset AlgebraicTopology AbstractSimplicialComplex

namespace HemiIcosahedron

/-- The six-vertex triangulation of the real projective plane, as an abstract simplicial
complex on the vertices `0, …, 5`: its simplices are the non-empty subsets of the ten triangles
of the table. -/
abbrev complex : AbstractSimplicialComplex (Fin 6) :=
  AbstractSimplicialComplex.ofFacets facet exists_facet_eq

/-- The `k`-th triangle of the table, as a `2`-simplex of the complex. -/
def tri (k : Fin 10) : complex.Simplex 2 where
  vertices := univ.image (facet k)
  mem := ⟨⟨facet k 0, mem_image_of_mem _ (mem_univ 0)⟩, k, fun _ hv =>
    (mem_image.1 hv).imp fun _ h => h.2⟩
  card_eq := (card_image_of_injective univ (facet_strictMono k).injective).trans
    (card_univ.trans (Fintype.card_fin _))

/-- The vertices of the `k`-th triangle, in increasing order, are the entries of the `k`-th
row. -/
theorem tri_vertex (k : Fin 10) (j : Fin 3) : (tri k).vertex j = facet k j :=
  (congrFun (orderEmbOfFin_unique (tri k).card_eq
    (fun x => mem_image_of_mem (facet k) (mem_univ x)) (facet_strictMono k)) j).symm

/-- Every `2`-simplex of the complex is a triangle of the table. -/
theorem exists_tri_eq (s : complex.Simplex 2) : ∃ k, tri k = s := by
  obtain ⟨i, hi⟩ := s.mem.2
  refine ⟨i, Simplex.ext (Eq.symm (eq_of_subset_of_card_le (fun v hv => ?_) ?_))⟩
  · obtain ⟨j, hj⟩ := hi v hv
    exact mem_image.2 ⟨j, mem_univ j, hj⟩
  · rw [s.card_eq]
    exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])

/-- Different rows of the table give different triangles. -/
theorem tri_injective : Function.Injective tri := fun k k' h =>
  facet_injective k k' fun j => congrFun ((TriangulationB.ofFacets.image_eq_image_iff
    (facet_strictMono k) (facet_strictMono k')).1 (congrArg Simplex.vertices h)) j

/-- The edge of the `k`-th triangle opposite to its `i`-th vertex has the other two entries of
the `k`-th row as its vertices. -/
theorem deleteVertex_tri (k : Fin 10) (i : Fin 3) :
    ((tri k).deleteVertex i).vertices = univ.image (facet k ∘ i.succAbove) := by
  change (univ.image (facet k)).erase ((tri k).vertex i) = _
  rw [tri_vertex]
  exact TriangulationB.ofFacets.image_erase (facet_strictMono k).injective i

/-- Two edges of triangles of the table coincide exactly when they have the same vertices in
increasing order. -/
theorem deleteVertex_tri_eq_iff (k k₀ : Fin 10) (i i₀ : Fin 3) :
    (tri k).deleteVertex i = (tri k₀).deleteVertex i₀ ↔
      facet k ∘ i.succAbove = facet k₀ ∘ i₀.succAbove := by
  rw [Simplex.ext_iff, deleteVertex_tri, deleteVertex_tri]
  exact TriangulationB.ofFacets.image_eq_image_iff
    ((facet_strictMono k).comp (Fin.strictMono_succAbove i))
    ((facet_strictMono k₀).comp (Fin.strictMono_succAbove i₀))

/-- The coefficient of the boundary of a simplicial `2`-chain at an edge is the sum of its
coefficients on the triangles, weighted by their incidence numbers with the edge. -/
theorem simplicialBoundaryMap_apply_deleteVertex_tri (c : complex.Simplex 2 →₀ ℤ) (k₀ : Fin 10)
    (i₀ : Fin 3) :
    simplicialBoundaryMap complex ℤ 1 c ((tri k₀).deleteVertex i₀) =
      ∑ k, c (tri k) * incidence k (facet k₀ ∘ i₀.succAbove) := by
  classical
  have key : (Finsupp.lapply ((tri k₀).deleteVertex i₀)).comp (simplicialBoundaryMap complex ℤ 1) =
      ∑ k, incidence k (facet k₀ ∘ i₀.succAbove) • Finsupp.lapply (tri k) := by
    refine Finsupp.lhom_ext fun s r => ?_
    obtain ⟨k', rfl⟩ := exists_tri_eq s
    rw [LinearMap.comp_apply, Finsupp.lapply_apply, simplicialBoundaryMap,
      Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.finsetSum_apply,
      LinearMap.sum_apply,
      Finset.sum_eq_single k' (fun k _ hk => by
        rw [LinearMap.smul_apply, Finsupp.lapply_apply, Finsupp.single_eq_of_ne
          (fun h => hk (tri_injective h)), smul_zero])
        (fun h => absurd (mem_univ k') h), LinearMap.smul_apply, Finsupp.lapply_apply,
      Finsupp.single_eq_same, incidence, smul_eq_mul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    simp only [deleteVertex_tri_eq_iff, smul_eq_mul]
    split_ifs <;> ring
  have h := congrArg (fun f : (complex.Simplex 2 →₀ ℤ) →ₗ[ℤ] ℤ => f c) key
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] at h
  rw [h]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **The six-vertex projective plane has no non-zero simplicial `2`-cycle** with integer
coefficients, for the order `0 < 1 < ⋯ < 5` of its vertices. -/
theorem eq_zero_of_d_eq_zero (c : complex.Simplex 2 →₀ ℤ)
    (hc : ((complex.simplicialChainComplex ℤ).d 2 1).hom c = 0) : c = 0 := by
  have hc' : simplicialBoundaryMap complex ℤ 1 c = 0 := by
    rw [← d_hom_succ]
    exact hc
  have ha : (fun k => c (tri k)) = 0 := eq_zero_of_sum_incidence _ fun k₀ i₀ => by
    rw [← simplicialBoundaryMap_apply_deleteVertex_tri, hc', Finsupp.zero_apply]
  refine Finsupp.ext fun s => ?_
  obtain ⟨k, rfl⟩ := exists_tri_eq s
  exact congrFun ha k

/-- The sets of vertices of the ten triangles of the table. -/
theorem image_facet_eq :
    (univ.image fun k => univ.image (facet k)) =
      ({{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5},
        {1, 2, 4}, {1, 3, 4}, {1, 3, 5}, {2, 3, 5}, {2, 4, 5}} : Finset (Finset (Fin 6))) := by
  decide +kernel

/-- The simplices of the six-vertex projective plane are the non-empty subsets of the ten
triangles. -/
theorem mem_complex_iff (s : Finset (Fin 6)) :
    s ∈ complex ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5},
        {1, 2, 4}, {1, 3, 4}, {1, 3, 5}, {2, 3, 5}, {2, 4, 5}} : Finset (Finset (Fin 6))),
        s ⊆ t := by
  rw [← image_facet_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    refine ⟨_, mem_image_of_mem _ (mem_univ i), fun v hv => ?_⟩
    obtain ⟨j, hj⟩ := hi v hv
    exact mem_image.2 ⟨j, mem_univ j, hj⟩
  · rintro ⟨t, ht, hst⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 ht
    exact ⟨i, fun v hv => (mem_image.1 (hst hv)).imp fun _ h => h.2⟩

/-- Any two vertices of a triangle of the table are vertices of another triangle of the
table. -/
theorem exists_ne_facet : ∀ (i : Fin 10) (a b : Fin 6), a ≠ b → (∃ j, facet i j = a) →
    (∃ j, facet i j = b) → ∃ i', i' ≠ i ∧ (∃ j, facet i' j = a) ∧ ∃ j, facet i' j = b := by
  decide +kernel

/-- **The six-vertex projective plane has no boundary** in dimension `2`: each of its edges is
a face of two triangles. -/
theorem boundary_complex : complex.boundary 2 = ⊥ := by
  refine le_bot_iff.1 fun s hs => ?_
  obtain ⟨-, t, ht, -, htc, u, -, huniq⟩ := hs
  obtain ⟨i, hi⟩ := ht.2
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 htc
  obtain ⟨i', hne, ha', hb'⟩ := exists_ne_facet i a b hab
    (hi a (mem_insert_self a _)) (hi b (mem_insert_of_mem (mem_singleton_self b)))
  have h1 : univ.image (facet i) = u := huniq _ ⟨(tri i).mem, fun v hv => by
    obtain ⟨j, hj⟩ := hi v hv
    exact mem_image.2 ⟨j, mem_univ j, hj⟩, (tri i).card_eq⟩
  have h2 : univ.image (facet i') = u := huniq _ ⟨(tri i').mem, fun v hv => by
    rcases mem_insert.1 hv with rfl | hv
    · exact ha'.elim fun j hj => mem_image.2 ⟨j, mem_univ j, hj⟩
    · rw [mem_singleton.1 hv]
      exact hb'.elim fun j hj => mem_image.2 ⟨j, mem_univ j, hj⟩, (tri i').card_eq⟩
  exact hne (tri_injective (Simplex.ext (h2.trans h1.symm)))

end HemiIcosahedron

namespace Geometry.SimplicialComplex

/-- The standard realisation of the six-vertex projective plane has no orientation in
dimension `2`, for any order of its vertices: a coherent choice of signs on its ten triangles
would be a simplicial `2`-cycle with unit coefficients, and its only `2`-cycle is `0`. -/
theorem isEmpty_cycleOrientation_hemiIcosahedron
    [LinearOrder (onFinsupp (𝕜 := ℝ)
      HemiIcosahedron.complex.toPreAbstractSimplicialComplex).vertices] :
    IsEmpty ((onFinsupp (𝕜 := ℝ)
      HemiIcosahedron.complex.toPreAbstractSimplicialComplex).CycleOrientation 2) := by
  refine ⟨fun o => ?_⟩
  let c := onFinsuppCycleOrientationEquivOfLinearOrder HemiIcosahedron.complex 2 o
  have hc : c.1 = 0 := HemiIcosahedron.eq_zero_of_d_eq_zero c.1 c.2.2
  have hu := c.2.1 (HemiIcosahedron.tri 0)
  rw [hc] at hu
  exact not_isUnit_zero hu

/-- The standard realisation of the six-vertex projective plane has no boundary in
dimension `2`. -/
theorem boundary_abstractComplex_hemiIcosahedron :
    (onFinsupp (𝕜 := ℝ)
      HemiIcosahedron.complex.toPreAbstractSimplicialComplex).abstractComplex.boundary 2 = ⊥ :=
  boundary_eq_bot_of_equiv (onFinsuppVertexEquiv _) (mem_iff_map_onFinsuppVertexEquiv_mem _)
    HemiIcosahedron.boundary_complex

end Geometry.SimplicialComplex
