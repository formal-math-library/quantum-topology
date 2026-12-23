/-
The once-punctured torus with an ideal triangulation of two triangles.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.InteriorEdge

/-!
# The triangulated once-punctured torus

Two ideal triangles whose sides are glued in pairs, in their order, make a once-punctured torus.

## Main definitions

* `Published5.triangulatedTorus`: the once-punctured torus with its two triangles.
-/

open Surface Surface.IdealRealization

namespace Published5

/-- Two triangles whose sides `k` are glued for every `k`: the once-punctured torus. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The once-punctured torus with its two triangles. -/
def triangulatedTorus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  .ofSide torusSide (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)

/-- All edges of the triangulated torus are interior. -/
theorem triangulatedTorus_isInteriorEdge (e : Fin 3) : triangulatedTorus.IsInteriorEdge e := by
  have key : ∀ e : Fin 3, ¬ ∃! p : Fin 2 × Fin 3, torusSide p.1 p.2 = e := by
    unfold ExistsUnique
    decide
  exact key e

end Published5
