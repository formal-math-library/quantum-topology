/-
Orientations and first sides for the erasure of a vertex of three vertices on a circle.
-/
import Canon.Lemmas.CombinatorialMap.TrigonSphere
import Canon.StringNet.Basic

/-!
# Three vertices on a circle: orientations and first sides

The erasure of the vertex `2` of `CombinatorialMapB.trigonSphere`, which gives
`CombinatorialMapB.bigonSphere`, with the choices that the string-net spaces of the two maps
need: every orientation of the two edges of `bigonSphere` comes from one orientation of the
three edges of `trigonSphere`, in which the two halves of the cut edge point the same way, and
the darts `0` and `1` are first sides of the two faces of both maps.
-/

namespace StringNet

open CombinatorialMapB

/-- The orientation of the three edges between three vertices on a circle that restricts to a
given orientation of the two edges between two vertices: the two halves of the cut edge are
oriented as the edge they make. -/
def trigonSphereOrientation (o' : Orientation bigonSphere) : Orientation trigonSphere :=
  ⟨![o'.1 0, o'.1 1, o'.1 2, o'.1 3, !o'.1 1, !o'.1 3], fun d => by
    fin_cases d
    · exact o'.2 0
    · rfl
    · exact o'.2 2
    · rfl
    · exact (Bool.not_not _).symm
    · exact (Bool.not_not _).symm⟩

/-- The orientation `StringNet.trigonSphereOrientation` restricts to the given orientation of
the two edges between two vertices. -/
theorem trigonSphereOrientation_apply (o' : Orientation bigonSphere) (x : Fin 4) :
    o'.1 x = (trigonSphereOrientation o').1 ((![0, 1, 2, 3] : Fin 4 → Fin 6) x) := by
  fin_cases x <;> rfl

/-- The darts `0` and `1` are sides of the two faces of three vertices on a circle. -/
theorem trigonSphere_face_base : ∀ f, trigonSphere.face ((![0, 1] : Fin 2 → Fin 6) f) = f := by
  decide

/-- The first sides `0` and `1` of the faces of two edges between two vertices are the first
sides of the faces of three vertices on a circle that they lie on. -/
theorem trigonSphere_base_face : ∀ f : Fin 2,
    (![0, 1] : Fin 2 → Fin 6) (trigonSphere.face ((![0, 1, 2, 3] : Fin 4 → Fin 6)
      ((![0, 1] : Fin 2 → Fin 4) f))) =
      (![0, 1, 2, 3] : Fin 4 → Fin 6) ((![0, 1] : Fin 2 → Fin 4) f) := by
  decide

end StringNet
