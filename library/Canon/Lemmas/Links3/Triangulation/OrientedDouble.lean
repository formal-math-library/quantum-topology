/-
The doubled tetrahedron with its orientation.
-/
import Canon.Lemmas.Links3.Triangulation.SimplexBoundary

/-!
# The oriented doubled tetrahedron

Two tetrahedra with their boundaries glued to each other form a 3-sphere.  When the vertices `0` and
`1` of the second are exchanged, both are positively numbered, and all faces are glued by an odd
permutation.

## Main results

* `Canon.Models.orientedDouble`: the oriented doubled tetrahedron.
* `Canon.Models.vertex_orientedDouble_eq_iff`: its four vertices.
-/

namespace Canon.Models

open Equiv

/-- Two tetrahedra with their boundaries glued to each other, both positively numbered. -/
def orientedDouble : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, swap 0 1 f.2)
  vertexMap _ := swap 0 1
  partner_partner f := by simp
  partner_ne := by decide
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- The names of the vertices: those of the first tetrahedron. -/
def doubleNames (t : Fin 2) (a : Fin 4) : Fin 4 :=
  if t = 0 then a else swap 0 1 a

/-- The vertices of the oriented double are known by their names. -/
theorem vertex_orientedDouble_eq_iff (t : Fin 2) (a : Fin 4) (t' : Fin 2) (a' : Fin 4) :
    orientedDouble.vertex t a = orientedDouble.vertex t' a' ↔ doubleNames t a = doubleNames t' a' :=
  orientedDouble.vertex_eq_iff_names (n := doubleNames) (by decide) (by decide) t a t' a'

end Canon.Models
