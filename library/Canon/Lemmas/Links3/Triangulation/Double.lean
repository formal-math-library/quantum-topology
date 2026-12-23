import Canon.Published2.FacePairing

/-!
# Triangulations with two tetrahedra

Two tetrahedra with each side of the first glued to the same side of the second give small examples
of triangulations by glued tetrahedra.

* `Published3.doubleTriangulation g hg I`: the side `f` is glued by the map `g f` of the vertices.
* `Published3.sideRotation`: a rotation of the side `0` of a tetrahedron.
-/

namespace Published3

open Published2.FacePairing TuraevViro

/-- Two tetrahedra, each side `f` of the first glued to the same side of the second by the map `g f`
of the vertices. All vertices are ideal, or none is. -/
abbrev doubleTriangulation (g : Fin 4 → Equiv.Perm (Fin 4)) (hg : ∀ f, g f f = f) (I : Prop) :
    GluedTetrahedra (GluedSpace (Equiv.prodComm (Fin 4) Bool) g fun _ _ => I) where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm := g
  perm_apex := hg
  ideal _ _ := I
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

variable {g : Fin 4 → Equiv.Perm (Fin 4)} {hg : ∀ f, g f f = f} {I : Prop}

/-- Each side is glued to the same side of the other tetrahedron. -/
theorem facePairing_double (s : Bool × Fin 4) :
    (facePairing (doubleTriangulation g hg I)).partner s = (!s.1, s.2) :=
  rfl

/-- The side `f` of the first tetrahedron is glued by `g f`, and that of the second one by the
inverse map. -/
theorem gluingMap_double (s : Bool × Fin 4) :
    (facePairing (doubleTriangulation g hg I)).vertexMap s = if s.1 then (g s.2)⁻¹ else g s.2 :=
  rfl

/-- A rotation of the side `0` of a tetrahedron. -/
def sideRotation : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3

end Published3
