import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Homeomorph.Defs

/-!
# Boxes and flat boxes

Open sets of a space that are convex sets in coordinates, and open sets meeting a given subset in
the product of a box with a coordinate point: the neighbourhoods that local flatness provides for
a submanifold of codimension two.
-/

open Set Topology

namespace Port

variable {X : Type*} [TopologicalSpace X]

/-- A subset is a convex piece when it is homeomorphic to a convex set of some `ℝⁿ`. -/
def IsConvexPiece (A : Set X) : Prop :=
  ∃ (n : ℕ) (C : Set (Fin n → ℝ)), Convex ℝ C ∧ Nonempty (A ≃ₜ C)

/-- Every point has arbitrarily small open neighbourhoods that are convex pieces. -/
def HasConvexNhds (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConvexPiece V

end Port
