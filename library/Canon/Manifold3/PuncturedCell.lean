/-
Punctured 3-cells.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Punctured 3-cells

A punctured 3-cell is what is left of a 3-cell when the interiors of finitely many disjoint closed
balls in its interior are removed.  These are the pieces of Kneser's theorem on families of
disjoint spheres in a compact 3-manifold.

## Main definitions

* `Manifold3.IsPuncturedCell X`: the space `X` is a punctured 3-cell.
-/

open Metric

namespace Manifold3

/-- The space `X` is a *punctured 3-cell*: for some `n` it is homeomorphic to the closed unit ball
of `ℝ³` less `n` open balls whose closures are pairwise disjoint closed balls in the open unit
ball.  For `n = 0` it is a 3-cell.

See more: bachman-note-kneser-haken p.1
Convention: the removed balls are round and none need be removed; a tame closed ball is carried to a round one by a homeomorphism of the cell, so round balls lose no generality. The notion is topological and does not see how `X` sits in a manifold. -/
def IsPuncturedCell (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (n : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ),
    (∀ j, 0 < r j) ∧ (∀ j, closedBall (a j) (r j) ⊆ ball 0 1) ∧
      Pairwise (fun i j => Disjoint (closedBall (a i) (r i)) (closedBall (a j) (r j))) ∧
      Nonempty (X ≃ₜ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ ⋃ j, ball (a j) (r j) :
        Set (EuclideanSpace ℝ (Fin 3))))

end Manifold3
