/-
The mirror double of a partial gluing is its double.
-/
import Canon.Lemmas.NormalSurfaces.Counting.MirrorDouble
import Canon.Published3.Triangulation.DoubleFold

/-!
# The mirror double of a partial gluing

The mirror double of a partial gluing of tetrahedra is the double of that gluing: it has the same
tetrahedra and the same gluings of faces.  The map that forgets the copy is the folding map of the
double, and the inclusions of the two copies are the same maps.
-/

namespace Published3.Links.MirrorDouble

variable {n : ℕ} (G : PartialGluing n)

/-- The mirror double glues every face of a tetrahedron as the double does. -/
theorem mirrorPair_eq (f : (Fin n × Bool) × Fin 4) :
    NormalSurfaces.mirrorPair G f =
      ((doubledGluing G).partner f, (doubledGluing G).vertexMap f) :=
  rfl

/-- The mirror double is the double. -/
theorem mirrorDouble_eq : NormalSurfaces.mirrorDouble G = doubledGluing G :=
  rfl

/-- Forgetting the copy is the folding map of the double. -/
theorem foldMap_eq : NormalSurfaces.foldMap G = doubleFold G :=
  rfl

/-- The copies of the space in the mirror double are those in the double. -/
theorem mirrorInclusion_eq (s : Bool) :
    NormalSurfaces.mirrorInclusion G s = doubleInclusion G s :=
  rfl

end Published3.Links.MirrorDouble
