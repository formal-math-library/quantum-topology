/-
Flat labellings of the boundary of the tetrahedron are gauge equivalent to the trivial one.
-/
import Canon.Lemmas.Quantum.KitaevModel
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation

/-!
# The quantum double model on the boundary of the tetrahedron

On the boundary of the tetrahedron, a sphere with four vertices, six edges and four triangles,
every labelling of the edges with trivial holonomy around the four triangles is carried to the
labelling by the identity by gauge transformations at three of the vertices.  A function of the
labellings that is invariant under all gauge transformations therefore takes the same value at
all these labellings.
-/

namespace Quantum

namespace QuantumDouble

open TriangulationB

/-- Two of the four vertices are not all of them. -/
theorem pair_ne_univ {a b : Fin 4} (h : a < b) : ({a, b} : Finset (Fin 4)) ≠ Finset.univ := by
  intro h'
  have h4 := congrArg Finset.card h'
  rw [Finset.card_pair h.ne, Finset.card_univ, Fintype.card_fin] at h4
  exact absurd h4 (by decide)

/-- The edge of the boundary of the tetrahedron that joins the vertices `a < b`. -/
def tetrahedronEdge (a b : Fin 4) (h : a < b) : (simplexBoundaryB 2).Simplex 1 :=
  ⟨({a, b} : Finset (Fin 4)), ⟨Finset.insert_nonempty _ _, pair_ne_univ h⟩,
    Finset.card_pair h.ne⟩

/-- Every edge of the boundary of the tetrahedron is the edge joining its two vertices. -/
theorem eq_tetrahedronEdge (t : (simplexBoundaryB 2).Simplex 1) :
    t = tetrahedronEdge (t.vertex 0) (t.vertex 1) (t.vertex.strictMono (by decide)) := by
  refine Subtype.ext ?_
  have h := Finset.image_orderEmbOfFin_univ t.1 t.2.2
  change t.1 = {t.vertex 0, t.vertex 1}
  rw [← h]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The edges of the triangle that omits the vertex `d`. -/
theorem facet_edge (d : Fin 4) (i j : Fin 3) (h : i < j) :
    (simplexBoundaryB.facet (n := 2) d).edge i j h =
      tetrahedronEdge (d.succAbove i) (d.succAbove j) (Fin.strictMono_succAbove d h) := by
  refine Subtype.ext ?_
  change ({(simplexBoundaryB.facet (n := 2) d).vertex i,
    (simplexBoundaryB.facet (n := 2) d).vertex j} : Finset (Fin 4)) = {d.succAbove i, d.succAbove j}
  rw [simplexBoundaryB.facet_vertex, simplexBoundaryB.facet_vertex]
  rfl

variable {G : Type*} [Group G]

/-- The label read upwards on an edge is trivial exactly when the label of the edge is. -/
theorem upLabel_eq_one_iff {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (rev : T.Simplex 1 → Bool) (x : T.Simplex 1 → G) (e : T.Simplex 1) :
    upLabel rev x e = 1 ↔ x e = 1 := by
  unfold upLabel
  cases rev e <;> simp

/-- On the boundary of the tetrahedron, a function of the labellings that is invariant under the
gauge transformations takes the same value at every labelling with trivial holonomy around the
four triangles as at the labelling by the identity: gauge transformations at the vertices `1`,
`2` and `3` make the labels of the edges at the vertex `0` trivial, and the triangles at `0` then
force the other three labels to be trivial. -/
theorem apply_eq_apply_one_of_holonomy (rev : (simplexBoundaryB 2).Simplex 1 → Bool) {α : Type*}
    (φ : ((simplexBoundaryB 2).Simplex 1 → G) → α)
    (hφ : ∀ (v : Fin 4) (h : G) (y : (simplexBoundaryB 2).Simplex 1 → G),
      φ (act rev v h y) = φ y)
    (x : (simplexBoundaryB 2).Simplex 1 → G)
    (hx : ∀ f, holonomy (simplexBoundaryB.orientation 2) rev x f = 1) : φ x = φ 1 := by
  have F3 := (holonomy_eq_one_iff _ rev x _).mp (hx (simplexBoundaryB.facet 3))
  have F2 := (holonomy_eq_one_iff _ rev x _).mp (hx (simplexBoundaryB.facet 2))
  have F1 := (holonomy_eq_one_iff _ rev x _).mp (hx (simplexBoundaryB.facet 1))
  simp only [upHolonomy, facet_edge] at F1 F2 F3
  have F3' : upLabel rev x (tetrahedronEdge 0 1 (by decide)) *
      upLabel rev x (tetrahedronEdge 1 2 (by decide)) *
      (upLabel rev x (tetrahedronEdge 0 2 (by decide)))⁻¹ = 1 := F3
  have F2' : upLabel rev x (tetrahedronEdge 0 1 (by decide)) *
      upLabel rev x (tetrahedronEdge 1 3 (by decide)) *
      (upLabel rev x (tetrahedronEdge 0 3 (by decide)))⁻¹ = 1 := F2
  have F1' : upLabel rev x (tetrahedronEdge 0 2 (by decide)) *
      upLabel rev x (tetrahedronEdge 2 3 (by decide)) *
      (upLabel rev x (tetrahedronEdge 0 3 (by decide)))⁻¹ = 1 := F1
  have key : ∀ (a b : Fin 4) (hab : a < b),
      (if (3 : Fin 4) = a then upLabel rev x (tetrahedronEdge 0 3 (by decide)) else 1) *
        ((if (2 : Fin 4) = a then upLabel rev x (tetrahedronEdge 0 2 (by decide)) else 1) *
          ((if (1 : Fin 4) = a then upLabel rev x (tetrahedronEdge 0 1 (by decide)) else 1) *
            upLabel rev x (tetrahedronEdge a b hab) *
            (if (1 : Fin 4) = b then upLabel rev x (tetrahedronEdge 0 1 (by decide)) else 1)⁻¹) *
          (if (2 : Fin 4) = b then upLabel rev x (tetrahedronEdge 0 2 (by decide)) else 1)⁻¹) *
        (if (3 : Fin 4) = b then upLabel rev x (tetrahedronEdge 0 3 (by decide)) else 1)⁻¹ = 1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | (simp; done)
      | simpa using F3'
      | simpa using F2'
      | simpa using F1'
  have h3 : act rev (3 : Fin 4) (upLabel rev x (tetrahedronEdge 0 3 (by decide)))
      (act rev (2 : Fin 4) (upLabel rev x (tetrahedronEdge 0 2 (by decide)))
        (act rev (1 : Fin 4) (upLabel rev x (tetrahedronEdge 0 1 (by decide))) x)) = 1 := by
    funext e
    have hu : upLabel rev (act rev (3 : Fin 4) (upLabel rev x (tetrahedronEdge 0 3 (by decide)))
        (act rev (2 : Fin 4) (upLabel rev x (tetrahedronEdge 0 2 (by decide)))
          (act rev (1 : Fin 4) (upLabel rev x (tetrahedronEdge 0 1 (by decide))) x))) e = 1 := by
      rw [upLabel_act rev (3 : Fin 4), upLabel_act rev (2 : Fin 4), upLabel_act rev (1 : Fin 4)]
      have hk := key (e.vertex 0) (e.vertex 1) (e.vertex.strictMono (by decide))
      rw [← eq_tetrahedronEdge e] at hk
      exact hk
    exact (upLabel_eq_one_iff rev _ e).mp hu
  rw [← h3, hφ, hφ, hφ]

end QuantumDouble

end Quantum
