/-
What the first stage needs from listed tetrahedra of the exterior of a knot.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Stage
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tetrahedra of an exterior

The facts about ordered tetrahedra of the exterior of a knot from which the invariants of the
first stage follow: stars of vertices and edges are connected through common faces, the link of an
inner vertex has the Euler characteristic of a sphere, the boundary is connected and met by every
component, and closed surfaces separate.

## Main definitions

* `Stage.IsExteriorData`.
-/

namespace NormalSurfaces.Knottedness.Stage

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- Tetrahedra as in a triangulated exterior of a knot, said by labellings. -/
structure IsExteriorData (v : Fin n → Fin 4 → V) : Prop where
  /-- The tetrahedra at a vertex are connected through faces at it. -/
  vertex_star : ∀ (r : Fin n → Prop) (x : V),
    (∀ p q, Matched v p q → x ∈ faceSet v p → (r p.1 ↔ r q.1)) →
      ∀ i a j b, v i a = x → v j b = x → (r i ↔ r j)
  /-- The tetrahedra at an edge are connected through faces at it. -/
  edge_star : ∀ (r : Fin n → Prop) (x y : V), x ≠ y →
    (∀ p q, Matched v p q → x ∈ faceSet v p → y ∈ faceSet v p → (r p.1 ↔ r q.1)) →
      ∀ i a b j c d, v i a = x → v i b = y → v j c = x → v j d = y → (r i ↔ r j)
  /-- The link of an inner vertex has half as many triangles as vertices, less four halves. -/
  sphere_link : ∀ (x : V) (i : Fin n) (a : Fin 4), v i a = x → ¬ OnBoundary v x →
    2 * Nat.card {y // y ≠ x ∧ ∃ i a b, v i a = x ∧ v i b = y} =
      Nat.card {i // ∃ a, v i a = x} + 4
  /-- The boundary is connected through its faces. -/
  boundary_connected : ∀ r : V → Prop,
    (∀ p, partner v p = none → ∀ a ∈ faceSet v p, ∀ b ∈ faceSet v p, r a → r b) →
      ∀ a b, OnBoundary v a → OnBoundary v b → r a → r b
  /-- Every component meets the boundary. -/
  exists_boundary : ∀ r : Fin n → Prop, (∀ p q, Matched v p q → r p.1 → r q.1) →
    ∀ i, r i → ∃ p, partner v p = none ∧ r p.1
  /-- Values on edges that add up round the tetrahedra and are zero on the boundary are changes
  of values at the vertices. -/
  exact : ∀ m : V → V → ZMod 2,
    (∀ i a b c, m (v i a) (v i b) + m (v i b) (v i c) = m (v i a) (v i c)) →
    (∀ p, partner v p = none → ∀ a ∈ faceSet v p, ∀ b ∈ faceSet v p, m a b = 0) →
      ∃ f : V → ZMod 2, ∀ i a b, m (v i a) (v i b) = f (v i a) + f (v i b)

end NormalSurfaces.Knottedness.Stage
