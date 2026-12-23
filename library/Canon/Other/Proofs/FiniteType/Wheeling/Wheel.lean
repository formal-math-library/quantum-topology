import Canon.Other.Proofs.FiniteType.JacobiSpace
import Mathlib.Tactic.Linarith

/-!
# Wheels

The open Jacobi diagram made of a polygon with one leg at each corner.
-/

namespace Canon.FiniteType.JacobiDiagram

/-- The edges of the wheel: each spoke joins a corner to its leg, each rim edge a corner to the
next one. -/
def wheelMate (k : ℕ) {p : Skeleton.Component (Skeleton.circles 0) → ℕ} :
    End k p k → End k p k
  | .inl (v, 0) => legEnd v
  | .inl (v, 1) => vertexEnd (finRotate k v) 2
  | .inl (v, 2) => vertexEnd ((finRotate k).symm v) 1
  | .inr (.inl q) => .inr (.inl q)
  | .inr (.inr j) => vertexEnd j 0

/-- The wheel with `k` spokes: `k` internal vertices placed around a polygon, each with one leg
pointing out, oriented counterclockwise in the plane. At the vertex `v` the ends `0`, `1`, `2` are
the spoke, the rim edge to `v + 1` and the rim edge to `v - 1`.


-/
def wheel (k : ℕ) : JacobiDiagram (Skeleton.circles 0) Unit where
  numVertices := k
  numPoints _ := 0
  numLegs := k
  colour _ := ()
  mate := wheelMate k
  mate_involutive := by
    rintro (⟨v, i⟩ | q | j)
    · fin_cases i <;>
        simp only [wheelMate, Equiv.apply_symm_apply, Equiv.symm_apply_apply] <;> rfl
    · rfl
    · rfl
  mate_ne := by
    rintro (⟨v, i⟩ | q | j) h
    · fin_cases i <;> simp [wheelMate] at h
    · exact q.2.elim0
    · simp [wheelMate] at h

theorem hasNoClosedComponent_wheel (k : ℕ) : (wheel k).HasNoClosedComponent := fun v ↦
  ⟨.inr v, Relation.ReflTransGen.single (Or.inl rfl)⟩

theorem degree_wheel (k : ℕ) : (wheel k).degree = k := by
  simp only [degree, wheel, Finset.sum_const_zero, add_zero]
  omega

end Canon.FiniteType.JacobiDiagram
