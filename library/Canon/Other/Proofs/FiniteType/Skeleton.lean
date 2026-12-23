import Mathlib.Data.List.Rotate
import Mathlib.Data.Fintype.Sum

/-!
# Skeletons of chord diagrams

The skeleton of a chord diagram is a compact oriented one-dimensional manifold. Up to a
diffeomorphism that keeps the names of the components it is given by the number of its circles
and the number of its intervals.
-/

namespace Canon.FiniteType

/-- A skeleton for chord and Jacobi diagrams: a compact oriented one-manifold with numbered
components, recorded by how many of them are circles and how many are intervals. It does not
record where the end points of the intervals sit.



-/
@[ext]
structure Skeleton where
  /-- The number of circle components. -/
  numCircles : ℕ
  /-- The number of interval components. -/
  numIntervals : ℕ
deriving DecidableEq

namespace Skeleton

/-- The components of a skeleton: `.inl` are the circles and `.inr` are the intervals. -/
abbrev Component (X : Skeleton) : Type := Fin X.numCircles ⊕ Fin X.numIntervals

/-- The skeleton of a knot, one oriented circle.

-/
abbrev circle : Skeleton where
  numCircles := 1
  numIntervals := 0

/-- The skeleton of a link of `m` components, `m` numbered oriented circles.

-/
abbrev circles (m : ℕ) : Skeleton where
  numCircles := m
  numIntervals := 0

/-- The skeleton of a string link: `m` numbered intervals.




-/
abbrev strands (m : ℕ) : Skeleton where
  numCircles := 0
  numIntervals := m

/-- The skeleton of a long knot, one oriented interval.

-/
abbrev interval : Skeleton := strands 1

/-- Two sequences of points on a component, both read along its orientation, are in the same
order: equal on an interval, equal up to a cyclic rotation on a circle. -/
def SameOrder (X : Skeleton) {α : Type*} : X.Component → List α → List α → Prop
  | .inl _, u, v => u ~r v
  | .inr _, u, v => u = v

variable {X : Skeleton} {α β : Type*} {c : X.Component} {u v w : List α}

instance [DecidableEq α] : DecidableRel (X.SameOrder c (α := α)) := fun u v =>
  match c with
  | .inl _ => inferInstanceAs (Decidable (u ~r v))
  | .inr _ => inferInstanceAs (Decidable (u = v))

@[refl] theorem SameOrder.refl (u : List α) : X.SameOrder c u u := by
  cases c
  · exact List.IsRotated.refl u
  · rfl

theorem SameOrder.symm (h : X.SameOrder c u v) : X.SameOrder c v u := by
  cases c
  · exact List.IsRotated.symm h
  · exact Eq.symm h

theorem SameOrder.trans (h : X.SameOrder c u v) (h' : X.SameOrder c v w) :
    X.SameOrder c u w := by
  cases c
  · exact List.IsRotated.trans h h'
  · exact Eq.trans h h'

theorem SameOrder.map (f : α → β) (h : X.SameOrder c u v) :
    X.SameOrder c (u.map f) (v.map f) := by
  cases c
  · exact List.IsRotated.map h f
  · exact congrArg _ h

theorem SameOrder.perm (h : X.SameOrder c u v) : u.Perm v := by
  cases c
  · exact List.IsRotated.perm h
  · exact h ▸ List.Perm.refl u

theorem SameOrder.of_eq (h : u = v) : X.SameOrder c u v := h ▸ .refl u

end Skeleton

end Canon.FiniteType
