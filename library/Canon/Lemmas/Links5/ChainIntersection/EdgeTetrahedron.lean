/-
The intersection number of a 1-chain with the boundary of a 3-chain.
-/
import Canon.Lemmas.Knot.Blanchfield.CrossingIndex

/-!
# Boundaries of 3-chains

The staircase product of an edge and a tetrahedron has the boundary formula of a product.  So a
1-chain meets the boundary of a 3-chain in zero points, counted with signs, if its boundary misses
the 3-chain.

## Main definitions

* `TupleComplex.prodEdgeTetrahedron`, `AlgebraicTopology.edgeTetrahedron`: the product.

## Main results

* `AlgebraicTopology.singularChainBoundary_edgeTetrahedron`: its boundary.
* `Knot.crossingIndex_boundary_right`, `Knot.crossingIndex_boundary_left`: the intersection number
  with a boundary vanishes.
-/

open CategoryTheory Simplicial Opposite SingularSubdivision Metric

noncomputable section

namespace TupleComplex

open Finsupp

variable {V W : Type*}

/-- The product of an edge and a tetrahedron: four simplices. -/
def prodEdgeTetrahedron (v : Fin 2 → V) (w : Fin 4 → W) : Chain (V × W) 5 :=
  single ![(v 0, w 0), (v 1, w 0), (v 1, w 1), (v 1, w 2), (v 1, w 3)] 1 -
    single ![(v 0, w 0), (v 0, w 1), (v 1, w 1), (v 1, w 2), (v 1, w 3)] 1 +
    single ![(v 0, w 0), (v 0, w 1), (v 0, w 2), (v 1, w 2), (v 1, w 3)] 1 -
    single ![(v 0, w 0), (v 0, w 1), (v 0, w 2), (v 0, w 3), (v 1, w 3)] 1

/-- The boundary of the product of an edge and a tetrahedron: `∂ v × w - v × ∂ w`. -/
theorem bdry_prodEdgeTetrahedron (v : Fin 2 → V) (w : Fin 4 → W) :
    bdry (V × W) 4 (prodEdgeTetrahedron v w) =
      (single ![(v 1, w 0), (v 1, w 1), (v 1, w 2), (v 1, w 3)] 1 -
          single ![(v 0, w 0), (v 0, w 1), (v 0, w 2), (v 0, w 3)] 1) -
        (prodEdgeTriangle v ![w 1, w 2, w 3] - prodEdgeTriangle v ![w 0, w 2, w 3] +
          prodEdgeTriangle v ![w 0, w 1, w 3] - prodEdgeTriangle v ![w 0, w 1, w 2]) := by
  simp only [prodEdgeTetrahedron, prodEdgeTriangle, map_sub, map_add, bdry_single,
    Fin.sum_univ_succ, Fin.sum_univ_zero, vecCons_comp_succAbove_zero, vecCons_comp_succAbove_succ]
  simp
  abel

end TupleComplex

namespace AlgebraicTopology

open TupleComplex

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}

/-- The product of a vertex with a tetrahedron. -/
def vertexTetrahedron : singularChain X 0 →ₗ[ℤ] singularChain Y 3 →ₗ[ℤ] singularChain (X × Y) 3 :=
  chainProduct (Finsupp.single (fun i => (vertices 0 0, vertices 3 i)) 1)

/-- The product of an edge with a tetrahedron. -/
def edgeTetrahedron : singularChain X 1 →ₗ[ℤ] singularChain Y 3 →ₗ[ℤ] singularChain (X × Y) 4 :=
  chainProduct (prodEdgeTetrahedron (vertices 1) (vertices 3))

/-- A vertex times a tetrahedron is natural in the vertices. -/
theorem single_vertexTetrahedron_eq_map (a : Splx p) (w : Fin 4 → Splx q) :
    (Finsupp.single ![(a, w 0), (a, w 1), (a, w 2), (a, w 3)] 1 : Chain (Splx p × Splx q) 4) =
      TupleComplex.map (Prod.map (affine fun _ : Fin 1 => a) (affine w)) 4
        (Finsupp.single (fun j => (vertices 0 0, vertices 3 j)) 1) := by
  rw [map_single]
  congr 1
  funext j
  fin_cases j <;> simp [vertices, affine_vertex]

/-- The triangles of a tetrahedron are its faces. -/
theorem vertices_three_succAbove :
    ![vertices 3 1, vertices 3 2, vertices 3 3] = vertices 3 ∘ (0 : Fin 4).succAbove ∧
      ![vertices 3 0, vertices 3 2, vertices 3 3] = vertices 3 ∘ (1 : Fin 4).succAbove ∧
      ![vertices 3 0, vertices 3 1, vertices 3 3] = vertices 3 ∘ (2 : Fin 4).succAbove ∧
      ![vertices 3 0, vertices 3 1, vertices 3 2] = vertices 3 ∘ (3 : Fin 4).succAbove := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

/-- The boundary of a product of an edge and a tetrahedron. -/
theorem singularChainBoundary_edgeTetrahedron (α : singularChain X 1) (u : singularChain Y 3) :
    singularChainBoundary (X × Y) 4 (edgeTetrahedron α u) =
      vertexTetrahedron (singularChainBoundary X 1 α) u -
        edgeTriangle α (singularChainBoundary Y 3 u) := by
  suffices h : LinearMap.compr₂ edgeTetrahedron (singularChainBoundary (X × Y) 4) =
      vertexTetrahedron.comp (singularChainBoundary X 1) -
        LinearMap.compl₂ edgeTriangle (singularChainBoundary Y 3) from
    LinearMap.congr_fun (LinearMap.congr_fun h α) u
  refine chain_bilinear_ext fun σ τ => ?_
  have hσ : singularChainBoundary X 1 (Finsupp.single σ 1) = ∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) 1 :=
    singularChainBoundary_single_succ 0 σ 1
  have hτ : singularChainBoundary Y 3 (Finsupp.single τ 1) = ∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of Y)).δ i τ) 1 :=
    singularChainBoundary_single_succ 2 τ 1
  have hb : singularChainBoundary (X × Y) 4
      (prodReal σ τ 4 (prodEdgeTetrahedron (vertices 1) (vertices 3))) =
        prodReal σ τ 3 (bdry _ 4 (prodEdgeTetrahedron (vertices 1) (vertices 3))) :=
    singularChainBoundary_prodReal σ τ _
  simp only [LinearMap.compr₂_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, edgeTetrahedron, vertexTetrahedron, edgeTriangle]
  rw [chainProduct_single, map_smul, hb, bdry_prodEdgeTetrahedron, hσ, hτ,
    single_vertexTetrahedron_eq_map (vertices 1 1), single_vertexTetrahedron_eq_map (vertices 1 0),
    prodEdgeTriangle_eq_map _ ![_, _, _], prodEdgeTriangle_eq_map _ ![_, _, _],
    prodEdgeTriangle_eq_map _ ![_, _, _], prodEdgeTriangle_eq_map _ ![_, _, _]]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, chainProduct_single, prodReal_map_affine]
  rw [vertices_one_succAbove.1, vertices_one_succAbove.2, vertices_three_succAbove.1,
    vertices_three_succAbove.2.1, vertices_three_succAbove.2.2.1, vertices_three_succAbove.2.2.2]
  simp only [ofMap_comp_affine_succAbove, ofMap_comp_affine_vertices]
  simp
  abel

end AlgebraicTopology

open AlgebraicTopology

namespace Knot

variable {E : Type} [TopologicalSpace E] [T2Space E]
  (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hπ : IsLocallyInjective π)

/-- **Boundaries.**  A 1-chain whose boundary misses a 3-chain has intersection number zero with
the boundary of the 3-chain. -/
theorem crossingIndex_boundary_right {α : singularChain E 1} {u : singularChain E 3}
    (h : ChainsDisjoint (singularChainBoundary E 1 α) u) :
    crossingIndex π hπ α (singularChainBoundary E 3 u) = 0 := by
  set C := crossingChart π hπ
  have hmem : vertexTetrahedron (singularChainBoundary E 1 α) u ∈
      singularChainsIn (E × E) C.zeroSetᶜ 3 := by
    rw [zeroSet_crossingChart]
    exact chainProduct_mem_compl_diagonal _ h
  have hb : singularChainBoundary (E × E) 3 (vertexTetrahedron (singularChainBoundary E 1 α) u) ∈
      singularChainsIn (E × E) C.zeroSetᶜ 2 :=
    singularChainBoundary_mem_singularChainsIn (n := 3) hmem
  have h0 : singularChainBoundary (E × E) 3
      (singularChainBoundary (E × E) 4 (edgeTetrahedron α u)) = 0 :=
    Manifold.singularChainBoundary_boundary_eq_zero _
  have hsum := C.chainIndex_add hb (P' := (-1 : ℤ) • singularChainBoundary (E × E) 4
    (edgeTetrahedron α u)) (by rw [map_zsmul, h0, smul_zero]; exact Submodule.zero_mem _)
  rw [C.chainIndex_zsmul (by rw [h0]; exact Submodule.zero_mem _), C.chainIndex_boundary,
    C.chainIndex_eq_zero_of_mem hmem, singularChainBoundary_edgeTetrahedron] at hsum
  simpa [crossingIndex] using hsum

/-- The boundary of a 2-chain has intersection number zero with a 2-chain whose boundary it
misses. -/
theorem crossingIndex_boundary_left {u c : singularChain E 2}
    (h : ChainsDisjoint u (singularChainBoundary E 2 c)) :
    crossingIndex π hπ (singularChainBoundary E 2 u) c = 0 := by
  rw [crossingIndex_boundary_symm π hπ h.boundary_left]
  exact crossingIndex_eq_zero_of_disjoint π hπ h.symm

end Knot
