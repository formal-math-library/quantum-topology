/-
Two tetrahedra with one vertex, whose link is a torus.
-/
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.Links3.Triangulation.SimplexBoundary

/-!
# Two tetrahedra with a torus as link

The faces of two tetrahedra can be glued in such a way that all corners become one vertex and the
triangles cut off there form a torus.  The torus is cut into eight triangles, twelve edges and four
vertices, and no orientation-reversing homeomorphism keeps this triangulation.

## Main results

* `Canon.Models.cuspedPair`: the two tetrahedra.
* `Canon.Models.vertex_cuspedPair`: they have one vertex.
* `Canon.Models.cuspTorus`: the triangulated torus.
* `Canon.Models.cuspDart`: its darts in the two tetrahedra.
-/

namespace Canon.Models

open Equiv

/-- Two tetrahedra, each face of the one glued to the face of the other with the same number. -/
def cuspedPair : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap f := ![swap 2 3, swap 2 3, swap 1 3, swap 0 1] f.2
  partner_partner f := by simp
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- All corners are at one vertex. -/
theorem vertex_cuspedPair (t : Fin 2) (a : Fin 4) :
    cuspedPair.vertex t a = cuspedPair.vertex 0 0 := by
  have key : ∀ t b a, a ≠ b → cuspedPair.vertex t.rev (cuspedPair.vertexMap (t, b) a) =
      cuspedPair.vertex t a := fun t b a h => cuspedPair.vertex_vertexMap (t, b) h
  have h1 : cuspedPair.vertex 1 0 = cuspedPair.vertex 0 0 := key 0 1 0 (by decide)
  have h2 : cuspedPair.vertex 1 1 = cuspedPair.vertex 0 0 := key 0 3 0 (by decide)
  have h3 : cuspedPair.vertex 0 1 = cuspedPair.vertex 1 1 := key 1 0 1 (by decide)
  have h4 : cuspedPair.vertex 1 3 = cuspedPair.vertex 0 1 := key 0 2 1 (by decide)
  have h5 : cuspedPair.vertex 0 2 = cuspedPair.vertex 1 3 := key 1 0 3 (by decide)
  have h6 : cuspedPair.vertex 1 2 = cuspedPair.vertex 0 2 := key 0 3 2 (by decide)
  have h7 : cuspedPair.vertex 0 3 = cuspedPair.vertex 1 2 := key 1 0 2 (by decide)
  fin_cases t <;> fin_cases a
  exacts [rfl, h3.trans h2, h5.trans (h4.trans (h3.trans h2)),
    h7.trans (h6.trans (h5.trans (h4.trans (h3.trans h2)))), h1, h2,
    h6.trans (h5.trans (h4.trans (h3.trans h2))), h4.trans (h3.trans h2)]

/-- A torus cut into eight triangles with four vertices.  The darts `3 k`, `3 k + 1`, `3 k + 2` run
around the triangle `k`. -/
def cuspTorus : CombinatorialMapB (Fin 24) (Fin 4) (Fin 12) (Fin 8) :=
  CombinatorialMapB.ofTables
    ⟨![7, 3, 6, 12, 0, 9, 13, 1, 2, 17, 4, 15, 18, 5, 8, 11, 10, 21, 22, 14, 23, 19, 16, 20],
      ![4, 7, 8, 1, 10, 13, 2, 0, 14, 5, 16, 15, 3, 6, 19, 11, 22, 9, 12, 21, 23, 17, 18, 20],
      by decide, by decide⟩
    ⟨![3, 6, 7, 0, 9, 12, 1, 2, 13, 4, 15, 17, 5, 8, 18, 10, 21, 11, 14, 23, 22, 16, 20, 19],
      ![3, 6, 7, 0, 9, 12, 1, 2, 13, 4, 15, 17, 5, 8, 18, 10, 21, 11, 14, 23, 22, 16, 20, 19],
      by decide, by decide⟩
    ![0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 2, 0, 1, 1, 2, 0, 1, 0, 1, 3, 1, 0, 3]
    ![0, 1, 2, 0, 3, 4, 1, 2, 5, 3, 6, 7, 4, 5, 8, 6, 9, 7, 8, 10, 11, 9, 11, 10]
    ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7] 10
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

/-- The tetrahedron and the order of its vertices for a dart of the torus. -/
def cuspDart (d : Fin 24) : Fin 2 × Perm (Fin 4) :=
  (![0, 1, 1, 0, 0, 1, 1, 0] (Fin.divNat (m := 8) (n := 3) d),
    ![1, swap 0 1 * swap 1 2, swap 1 2 * swap 2 3, swap 0 2 * swap 0 3, swap 0 1 * swap 1 3,
      swap 0 2 * swap 1 3, swap 0 2 * swap 0 3, swap 0 1 * swap 0 2]
        (Fin.divNat (m := 8) (n := 3) d) *
      (swap 1 2 * swap 2 3) ^ (Fin.modNat (m := 8) (n := 3) d : ℕ))

end Canon.Models
