/-
Squares with given edges in simply connected spaces.
-/
import Canon.Lemmas.Topology.PathSquare
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Squares with given edges

Four paths `left`, `top`, `bottom` and `right` of a simply connected space which match at the
corners are the edges of a continuous map of the square.

## Main results

* `SimplyConnectedSpace.exists_square`: the square.
-/

open unitInterval

/-- In a simply connected space four paths which match at the corners are the edges of a map of the
square. -/
theorem SimplyConnectedSpace.exists_square {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    {a b c d : X} (left : Path a b) (top : Path b d) (bottom : Path a c) (right : Path c d) :
    ∃ K : C(I × I, X), (∀ u, K (0, u) = left u) ∧ (∀ s, K (s, 1) = top s) ∧
      (∀ s, K (s, 0) = bottom s) ∧ ∀ u, K (1, u) = right u := by
  obtain ⟨K, hb, ht, hl, hr⟩ := Path.Homotopic.exists_square
    (SimplyConnectedSpace.paths_homotopic (bottom.trans right) (left.trans top))
  exact ⟨K, hl, ht, hb, hr⟩
