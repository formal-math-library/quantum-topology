import Mathlib.Init

/-!
# Binary operations on a set

A binary operation on a set `S` is a map from the Cartesian product `S × S` to `S`.
-/

universe u

/-- A binary operation on the set `S`: a map from the Cartesian product `S × S` to `S`.  The
value of the operation `f` at the pair `(a, b)` is `f (a, b)`.
See more: shoup-computational-intro p.17 -/
def BinaryOperation (S : Type u) : Type u :=
  S × S → S
