/-
Triangulations of dimension zero and one: signs of vertices, the point, the boundary of a
triangle.
-/
import Canon.Lemmas.FiniteGauge.Colouring
import Canon.Lemmas.Triangulation.KroneckerFundamentalClass
import Canon.Lemmas.Triangulation.Segment
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation

/-!
# Triangulations of dimension zero and one

* `TriangulationB.Orientation.ofSign`: in dimension zero every choice of signs of the vertices
  is an orientation.
* `TriangulationB.punit.kronecker_mk_fundamentalClass`: over a point whose vertex has the sign
  `ε`, a cohomology class of degree zero pairs with the fundamental class to `ε` times the value
  of a representing cocycle on the vertex.
* `TriangulationB.simplexBoundaryB.edgeColouring`: the flat colouring of the boundary of a
  triangle, a circle, in which one edge has a given colour and the other two the colour `1`.
-/

universe u w

open AlgebraicTopology

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X]

/-- In dimension zero every choice of signs of the vertices is an orientation: the only face of
a vertex is empty, and the empty set is no simplex. -/
def Orientation.ofSign (T : TriangulationB X) (ε : T.Simplex 0 → ℤˣ) : T.Orientation 0 where
  sign := ε
  boundary_eq_zero t ht := by
    have h : ∀ s : T.Simplex 0, s.1.erase (s.vertex 0) ≠ t := fun s h => by
      have h1 : (s.1.erase (s.vertex 0)).card = 0 :=
        (Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s.1 s.2.2 0)).trans
          (by rw [s.2.2])
      rw [h] at h1
      exact (T.complex.isRelLowerSet_faces ht).1.ne_empty (Finset.card_eq_zero.1 h1)
    simp [h]

namespace punit

/-- Over a point whose vertex has the sign `ε`, the Kronecker pairing of the class of a singular
cocycle of degree zero with the fundamental class is `ε` times the value of the cocycle on the
vertex. -/
theorem kronecker_mk_fundamentalClass {A : Type w} [AddCommGroup A] (ε : ℤˣ)
    (φ : singularCocyclesB ℤ PUnit.{u + 1} A 0) :
    singularCohomologyB.kronecker ℤ PUnit.{u + 1} A 0 (Submodule.Quotient.mk φ)
        (punit.{u}.fundamentalClass (Orientation.ofSign punit.{u} fun _ => ε)) =
      (ε : ℤ) • (φ : singularCochain PUnit.{u + 1} A 0) vertexSimplex.toSSet := by
  rw [TriangulationB.kronecker_mk_fundamentalClass, Fintype.sum_eq_single vertexSimplex
    fun s hs => absurd (eq_vertexSimplex s) hs]
  rfl

end punit

namespace simplexBoundaryB

/-- The boundary of a triangle has no simplex of dimension two. -/
theorem isEmpty_simplex_two : IsEmpty ((TriangulationB.simplexBoundaryB 1).Simplex 2) :=
  ⟨fun s => s.2.1.2 (Finset.eq_univ_of_card s.1 (s.2.2.trans (Fintype.card_fin 3).symm))⟩

/-- The colouring of the boundary of a triangle in which the edge from the vertex `1` to the
vertex `2` has the colour `g` and the other two edges have the colour `1`.  It is flat: there
is no triangle. -/
def edgeColouring {G : Type*} [Group G] (g : G) :
    (TriangulationB.simplexBoundaryB 1).FlatColouring G :=
  ⟨fun e => if ((e.vertex 0 : Fin _) : ℕ) = 1 then g else 1,
    fun s => isEmpty_simplex_two.elim s⟩

/-- The colour of the edge omitting the vertex `a`: it is `g` for `a = 0`. -/
theorem edgeColouring_facet {G : Type*} [Group G] (g : G) (a : Fin 3) (h : (0 : Fin 2) < 1) :
    edgeColouring g ((facet a).edge 0 1 h) = if a = 0 then g else 1 := by
  change (if ((((facet a).edge 0 1 h).vertex 0 : Fin _) : ℕ) = 1 then g else 1) = _
  rw [Simplex.edge_vertex_zero, facet_vertex]
  fin_cases a <;> rfl

end simplexBoundaryB

end TriangulationB
