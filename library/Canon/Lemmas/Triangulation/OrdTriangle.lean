/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.Triangulation.OrdSimplex

/-!
# Ordered triangles of the complex of a triangulation

The ordered triangles of the complex of a triangulation are its triangles.

## Main definitions

* `TriangulationB.ordTriangleEquiv`: ordered triangles of the complex and triangles.

## Main results

* `TriangulationB.Simplex.coe_face_triangle`: the edges of a triangle.
-/

open PreAbstractSimplicialComplex

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] (T : TriangulationB M)

/-- The set of the three vertices of a triangle. -/
theorem Simplex.triple_vertex {T : TriangulationB M} (t : T.Simplex 2) :
    ({t.vertex 0, t.vertex 1, t.vertex 2} : Finset (Fin T.numVertices)) = t.1 := by
  have h := Finset.map_orderEmbOfFin_univ t.1 t.2.2
  rw [show (Finset.univ : Finset (Fin (2 + 1))) = {0, 1, 2} from rfl, Finset.map_insert,
    Finset.map_insert, Finset.map_singleton] at h
  exact h

/-- The two vertices of an edge of a triangle. -/
theorem Simplex.coe_face_triangle {T : TriangulationB M} (t : T.Simplex 2) (i : Fin 3) :
    (t.face i).1 = {t.vertex (i.succAbove 0), t.vertex (i.succAbove 1)} := by
  rw [← (t.face i).pair_vertex, CraneYetter.vertex_face, CraneYetter.vertex_face]

/-- The ordered triangles of the complex of a triangulation are its triangles. -/
def ordTriangleEquiv :
    T.complex.toPreAbstractSimplicialComplex.OrdTriangle ≃ T.Simplex 2 where
  toFun t := ⟨{t.1.1, t.1.2.1, t.1.2.2}, t.2.2.2, Finset.card_eq_three.2
    ⟨_, _, _, t.2.1.ne, (t.2.1.trans t.2.2.1).ne, t.2.2.1.ne, rfl⟩⟩
  invFun s := ⟨(s.vertex 0, s.vertex 1, s.vertex 2), s.vertex.strictMono (by decide),
    s.vertex.strictMono (by decide), (congrArg (· ∈ T.faces) s.triple_vertex).mpr s.2.1⟩
  left_inv t := by
    have h := CraneYetter.vertex_eq_of_strictMono (T := T)
      ⟨{t.1.1, t.1.2.1, t.1.2.2}, t.2.2.2, Finset.card_eq_three.2
        ⟨_, _, _, t.2.1.ne, (t.2.1.trans t.2.2.1).ne, t.2.2.1.ne, rfl⟩⟩
      ![t.1.1, t.1.2.1, t.1.2.2] (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i
        exacts [t.2.1, t.2.2.1]) fun i => by fin_cases i <;> simp
    exact Subtype.ext (Prod.ext (h 0) (Prod.ext (h 1) (h 2)))
  right_inv s := Subtype.ext s.triple_vertex

theorem ordEdgeEquiv_symm_face_face (s : T.Simplex 3) (i : Fin 4) (j : Fin 3) :
    (T.ordEdgeEquiv.symm ((s.face i).face j)).1 = (s.vertex (i.succAbove (j.succAbove 0)),
      s.vertex (i.succAbove (j.succAbove 1))) :=
  Prod.ext ((CraneYetter.vertex_face ..).trans (CraneYetter.vertex_face ..))
    ((CraneYetter.vertex_face ..).trans (CraneYetter.vertex_face ..))

theorem ordTriangleEquiv_symm_face (s : T.Simplex 3) (i : Fin 4) :
    (T.ordTriangleEquiv.symm (s.face i)).1 = (s.vertex (i.succAbove 0), s.vertex (i.succAbove 1),
      s.vertex (i.succAbove 2)) :=
  Prod.ext (CraneYetter.vertex_face ..) (Prod.ext (CraneYetter.vertex_face ..)
    (CraneYetter.vertex_face ..))

end TriangulationB
