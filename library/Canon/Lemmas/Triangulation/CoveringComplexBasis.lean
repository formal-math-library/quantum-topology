/-
The lifted simplices are a basis of the cellular chains of the covering complex.
-/
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.Triangulation.CoveringComplexChain

/-!
# A basis of the cellular chains of the covering complex of a coloured simplicial complex

Let `K` be a simplicial complex on the vertices `0, …, m - 1`, `G` a finite group and `c` a flat
colouring of the pairs of vertices by elements of `G`.  The cellular chain complex over `ℤ[G]` of
the realisation of the covering complex `K.coveringComplex c`, for the CW structure lifted from
the triangulation of the realisation of `K` by `K` itself, is free in every degree `d`: the
classes of the lifts through `(v 0, 1)` of the `d`-simplices of `K`, with their vertices
`v 0 < ⋯ < v d` in increasing order, form a basis.

## Main results

* `AbstractSimplicialComplex.exists_basis_simplexCell`: the basis of the lifted simplices.
* `AbstractSimplicialComplex.simplexCell_vertex_ne_zero`,
  `AbstractSimplicialComplex.linearIndependent_simplexCell`: the classes of the lifted simplices
  are not zero, and they are linearly independent over `ℤ[G]`.
-/

open Set Topology AlgebraicTopology

namespace AbstractSimplicialComplex

open Topology.RelCWComplex TriangulationB

variable {m : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
  (K : AbstractSimplicialComplex (Fin m)) {c : Fin m → Fin m → G}
  (hc : ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, c i j * c j k = c i k)

/-- The vertices of a simplex of the triangulation of the realisation of `K` by `K` itself, in
increasing order, span a face of `K`. -/
theorem image_vertex_mem_faces {d : ℕ} (s : (selfTriangulation K).Simplex d) :
    Finset.univ.image (s.vertex : Fin (d + 1) → Fin m) ∈ K.faces := by
  have h : Finset.univ.image (s.vertex : Fin (d + 1) → Fin m) = s.1 :=
    Finset.image_orderEmbOfFin_univ s.1 s.2.2
  rw [h]
  exact s.2.1

/-- The lift through `(v 0, 1)` of a simplex of `K`, with its vertices in increasing order, lies
over the singular simplex of that simplex. -/
theorem coveringProj_sheetSimplex_vertex {d : ℕ} (s : (selfTriangulation K).Simplex d) (g : G)
    (x : stdSimplex ℝ (Fin (d + 1))) :
    K.coveringProj c (sheetSimplex K hc s.vertex (image_vertex_mem_faces K s) g x) =
      s.toSingular x := by
  apply Subtype.ext
  rw [coveringProj_sheetSimplex]
  rfl

/-- **The lifted simplices form a basis of the cellular chains of the covering complex.**  For a
flat colouring `c` of the simplicial complex `K` by a finite group `G`, the module of cellular
`d`-chains of the realisation of the covering complex is free over the group ring `ℤ[G]`, with a
basis indexed by the `d`-simplices of `K`: the basis vector of a simplex is the class of its lift
through `(v 0, 1)`, where `v 0 < ⋯ < v d` are its vertices. -/
theorem exists_basis_simplexCell (d : ℕ) :
    letI := (selfTriangulation K).cwComplex
    ∃ b : Module.Basis ((selfTriangulation K).Simplex d) (MonoidAlgebra ℤ G)
        ((Topology.CWComplex.coveringCellularChainComplex
          (isQuotientCoveringMap_coveringProj (K := K) hc)).X d),
      ∀ s, b s = simplexCell K hc s.vertex := by
  let _ := (selfTriangulation K).cwComplex
  have hp := isQuotientCoveringMap_coveringProj (K := K) hc
  let f : Topology.CWComplex.FundamentalFamily (K.coveringProj c) :=
    Topology.CWComplex.FundamentalFamily.mk hp.isCoveringMap
      (fun n i => ballLift (sheetSimplex K hc i.down.vertex (image_vertex_mem_faces K i.down) 1))
      (fun n i v => (coveringProj_sheetSimplex_vertex K hc i.down 1 _).trans
        (i.down.cellFun_coe v).symm)
  obtain ⟨b, hb⟩ := exists_basis_equivariantCellularComplex ℤ hp f d
  refine ⟨b.reindex Equiv.ulift, fun s => ?_⟩
  rw [Module.Basis.reindex_apply, simplexCell_of_mem K hc _ (image_vertex_mem_faces K s)]
  exact hb _

/-- The class of the lift of a simplex of `K` is not zero. -/
theorem simplexCell_vertex_ne_zero {d : ℕ} (s : (selfTriangulation K).Simplex d) :
    letI := (selfTriangulation K).cwComplex
    simplexCell K hc s.vertex ≠ 0 := by
  let _ := (selfTriangulation K).cwComplex
  obtain ⟨b, hb⟩ := exists_basis_simplexCell K hc d
  rw [← hb s]
  exact b.ne_zero s

/-- The classes of the lifts of the `d`-simplices of `K` are linearly independent over the
group ring. -/
theorem linearIndependent_simplexCell (d : ℕ) :
    letI := (selfTriangulation K).cwComplex
    LinearIndependent (MonoidAlgebra ℤ G)
      (fun s : (selfTriangulation K).Simplex d => simplexCell K hc s.vertex) := by
  let _ := (selfTriangulation K).cwComplex
  obtain ⟨b, hb⟩ := exists_basis_simplexCell K hc d
  have h : (fun s : (selfTriangulation K).Simplex d => simplexCell K hc s.vertex) = b :=
    funext fun s => (hb s).symm
  rw [h]
  exact b.linearIndependent

end AbstractSimplicialComplex
