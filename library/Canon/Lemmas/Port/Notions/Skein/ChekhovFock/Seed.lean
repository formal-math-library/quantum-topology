import Canon.Lemmas.Port.Notions.Skein.ChekhovFock.Gluing
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card

/-!
# The matrices of the cluster seed of a triangulation

For a triangulation without vertices in the interior of the surface, the exchange matrix and the
orientation matrix of Muller's quantum seed, read off from the gluing data.
-/

namespace Port.TriangleGluing

variable {E F : Type*}

/-- The corner `c'` follows the corner `c` anticlockwise about their common vertex, where a corner
`(f, n)` lies between side `n + 1` and, anticlockwise, side `n` of the face `f`: it is across the
edge on side `n`. -/
def NextCorner (G : TriangleGluing E F) (c c' : F × Fin 3) : Prop :=
  G.side c'.1 (c'.2 + 1) = G.side c.1 c.2 ∧ (c'.1, c'.2 + 1) ≠ c

end Port.TriangleGluing
