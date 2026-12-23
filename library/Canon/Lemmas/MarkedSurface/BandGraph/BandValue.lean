/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MarkedSurface.BandGraph.GoodMatching
import Mathlib.Algebra.BigOperators.Field

/-!
# The value of a band graph with weighted boundary segments

Without coefficients, and with the boundary segments weighted as well as the arcs, the good
matchings of the band graph of a closed path give one number: the lambda length of a loop.  The
perfect matchings of the snake graph of a path give in the same way the lambda length of an arc.

## Main definitions

* `MarkedSurface.CrossingPath.bandValue`: the sum over the good matchings of the weights of all
  labels, over the weights of the crossed arcs and of the cut edge.
* `MarkedSurface.CrossingPath.snakeValue`: the same for the perfect matchings of a snake graph.
-/

open scoped Classical

noncomputable section

namespace MarkedSurface.CrossingPath

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} {A : Type*} [Field A]

/-- The value of the band graph of a closed path for weights of arcs and boundary segments. -/
def bandValue (c : CrossingPath side d) (w : ι ⊕ E → A) : A :=
  (∑ Q ∈ c.goodMatchings, ∏ e ∈ Q, w (c.edgeLabel e)) /
    ((if hd : 0 < d then w (c.cutLabel hd) else 1) * ∏ j, w (Sum.inl (c.label j)))

/-- The value of the snake graph of a path for weights of arcs and boundary segments. -/
def snakeValue (c : CrossingPath side d) (w : ι ⊕ E → A) : A :=
  (∑ Q ∈ c.perfectMatchings, ∏ e ∈ Q, w (c.edgeLabel e)) / ∏ j, w (Sum.inl (c.label j))

/-- The band value commutes with homomorphisms of fields. -/
theorem map_bandValue {B : Type*} [Field B] (f : A →+* B) (c : CrossingPath side d)
    (w : ι ⊕ E → A) : f (c.bandValue w) = c.bandValue (f ∘ w) := by
  by_cases hd : 0 < d <;> simp [bandValue, hd]

/-- The snake value commutes with homomorphisms of fields. -/
theorem map_snakeValue {B : Type*} [Field B] (f : A →+* B) (c : CrossingPath side d)
    (w : ι ⊕ E → A) : f (c.snakeValue w) = c.snakeValue (f ∘ w) := by
  simp [snakeValue]

end MarkedSurface.CrossingPath

end
