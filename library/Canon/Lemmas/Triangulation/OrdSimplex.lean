/-
The ordered simplices of the complex of a triangulation are its simplices.
-/
import Canon.Lemmas.Triangulation.SimplexBoundaryColouring
import Canon.SimplicialComplex.Ordered

/-!
# Ordered simplices of the complex of a triangulation

The vertices of a triangulation `T` are the numbers `0, …, T.numVertices - 1`.  So the ordered
edges and the ordered tetrahedra of its complex, in the sense used for state sums, correspond to
the simplices of `T` of dimension one and three, and the vertices of corresponding simplices
agree.

* `TriangulationB.ordEdgeEquiv`: ordered edges of the complex and edges of the triangulation.
* `TriangulationB.ordTetrahedronEquiv`: ordered tetrahedra and tetrahedra.
* `TriangulationB.edge_ordTetrahedronEquiv`: the edge joining two vertices of a tetrahedron.

No declaration of this file is a notion of a source.
-/

open PreAbstractSimplicialComplex

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- Four numbers in increasing order form a set with four elements. -/
theorem card_insert_insert_pair {n : ℕ} {a b c d : Fin n} (hab : a < b) (hbc : b < c)
    (hcd : c < d) : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd.ne]
  · simp [hbc.ne, (hbc.trans hcd).ne]
  · simp [hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne]

/-- The set of the two vertices of an edge. -/
theorem Simplex.pair_vertex {T : TriangulationB X} (s : T.Simplex 1) :
    ({s.vertex 0, s.vertex 1} : Finset (Fin T.numVertices)) = s.1 := by
  have h := Finset.map_orderEmbOfFin_univ s.1 s.2.2
  have h2 : (Finset.univ : Finset (Fin (1 + 1))) = {0, 1} := rfl
  rw [h2, Finset.map_insert, Finset.map_singleton] at h
  exact h

/-- The set of the four vertices of a tetrahedron. -/
theorem Simplex.quadruple_vertex {T : TriangulationB X} (s : T.Simplex 3) :
    ({s.vertex 0, s.vertex 1, s.vertex 2, s.vertex 3} : Finset (Fin T.numVertices)) = s.1 := by
  have h := Finset.map_orderEmbOfFin_univ s.1 s.2.2
  have h2 : (Finset.univ : Finset (Fin (3 + 1))) = {0, 1, 2, 3} := rfl
  rw [h2, Finset.map_insert, Finset.map_insert, Finset.map_insert, Finset.map_singleton] at h
  exact h

/-- The ordered edges of the complex of a triangulation are its edges: the ordered edge `(x, y)`
is the edge with the vertices `x < y`. -/
def ordEdgeEquiv : T.complex.toPreAbstractSimplicialComplex.OrdEdge ≃ T.Simplex 1 where
  toFun e := ⟨{e.1.1, e.1.2}, e.2.2, Finset.card_pair e.2.1.ne⟩
  invFun s := ⟨(s.vertex 0, s.vertex 1), s.vertex.strictMono (by decide), by
    change ({s.vertex 0, s.vertex 1} : Finset (Fin T.numVertices)) ∈ T.faces
    rw [s.pair_vertex]
    exact s.2.1⟩
  left_inv e := by
    have hmono : StrictMono ![e.1.1, e.1.2] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact e.2.1 | exact absurd hij (by decide)
    let s : T.Simplex 1 := ⟨{e.1.1, e.1.2}, e.2.2, Finset.card_pair e.2.1.ne⟩
    have hmem : ∀ i, ![e.1.1, e.1.2] i ∈ s.1 := by
      intro i
      change ![e.1.1, e.1.2] i ∈ ({e.1.1, e.1.2} : Finset _)
      fin_cases i <;> simp
    exact Subtype.ext (Prod.ext (s.vertex_eq_of_strictMono _ hmono hmem 0)
      (s.vertex_eq_of_strictMono _ hmono hmem 1))
  right_inv s := Subtype.ext s.pair_vertex

/-- The ordered tetrahedra of the complex of a triangulation are its tetrahedra: the ordered
tetrahedron `(x₀, x₁, x₂, x₃)` is the tetrahedron with the vertices `x₀ < x₁ < x₂ < x₃`. -/
def ordTetrahedronEquiv :
    T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron ≃ T.Simplex 3 where
  toFun σ := ⟨{σ.1.1, σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2}, σ.2.2.2.2,
    card_insert_insert_pair σ.2.1 σ.2.2.1 σ.2.2.2.1⟩
  invFun s := ⟨(s.vertex 0, s.vertex 1, s.vertex 2, s.vertex 3),
    s.vertex.strictMono (by decide), s.vertex.strictMono (by decide),
    s.vertex.strictMono (by decide), by
      change ({s.vertex 0, s.vertex 1, s.vertex 2, s.vertex 3} : Finset (Fin T.numVertices)) ∈
        T.faces
      rw [s.quadruple_vertex]
      exact s.2.1⟩
  left_inv σ := by
    have hmono : StrictMono σ.toFun := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact σ.2.1
        | exact σ.2.2.1
        | exact σ.2.2.2.1
        | exact σ.2.1.trans σ.2.2.1
        | exact σ.2.2.1.trans σ.2.2.2.1
        | exact σ.2.1.trans (σ.2.2.1.trans σ.2.2.2.1)
        | exact absurd hij (by decide)
    let s : T.Simplex 3 := ⟨{σ.1.1, σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2}, σ.2.2.2.2,
      card_insert_insert_pair σ.2.1 σ.2.2.1 σ.2.2.2.1⟩
    have hmem : ∀ i, σ.toFun i ∈ s.1 := by
      intro i
      change σ.toFun i ∈ ({σ.1.1, σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2} : Finset _)
      fin_cases i <;> simp [OrdTetrahedron.toFun]
    exact Subtype.ext (Prod.ext (s.vertex_eq_of_strictMono _ hmono hmem 0)
      (Prod.ext (s.vertex_eq_of_strictMono _ hmono hmem 1)
        (Prod.ext (s.vertex_eq_of_strictMono _ hmono hmem 2)
          (s.vertex_eq_of_strictMono _ hmono hmem 3))))
  right_inv s := Subtype.ext s.quadruple_vertex

/-- The vertices of the tetrahedron of an ordered tetrahedron, in increasing order, are the
entries of the ordered tetrahedron. -/
theorem vertex_ordTetrahedronEquiv (σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    (i : Fin 4) : (T.ordTetrahedronEquiv σ).vertex i = σ.toFun i := by
  have h := congrArg (fun τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
    τ.toFun i) (T.ordTetrahedronEquiv.symm_apply_apply σ)
  rw [← h]
  change _ = ![(T.ordTetrahedronEquiv σ).vertex 0, (T.ordTetrahedronEquiv σ).vertex 1,
    (T.ordTetrahedronEquiv σ).vertex 2, (T.ordTetrahedronEquiv σ).vertex 3] i
  fin_cases i <;> rfl

/-- The increasing enumeration of the vertices of the tetrahedron of an ordered tetrahedron. -/
theorem coe_vertex_ordTetrahedronEquiv
    (σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    ((T.ordTetrahedronEquiv σ).vertex : Fin 4 → Fin T.numVertices) = σ.toFun :=
  funext (T.vertex_ordTetrahedronEquiv σ)

/-- The edge that joins the `i`-th and the `j`-th vertex of the tetrahedron of an ordered
tetrahedron `σ` is the edge of an ordered edge with the vertices `σ i < σ j`. -/
theorem edge_ordTetrahedronEquiv (σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    (i j : Fin 4) (h : i < j) (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (he : e.1 = (σ.toFun i, σ.toFun j)) :
    (T.ordTetrahedronEquiv σ).edge i j h = T.ordEdgeEquiv e := by
  apply Subtype.ext
  change ({(T.ordTetrahedronEquiv σ).vertex i, (T.ordTetrahedronEquiv σ).vertex j} :
    Finset (Fin T.numVertices)) = {e.1.1, e.1.2}
  rw [vertex_ordTetrahedronEquiv, vertex_ordTetrahedronEquiv, he]

end TriangulationB
