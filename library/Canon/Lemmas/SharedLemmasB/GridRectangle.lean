import Canon.Lemmas.Grid.LegacyRect
import Canon.Lemmas.Grid.RectPair

/-!
# Empty rectangles of a grid diagram, by columns

The lemmas on `∂ ∘ ∂ = 0` describe a rectangle that starts at a grid state `x` by the vertical
circles `a` and `b` of its sides, and call it empty by `Grid.EmptyAt x a b`. For the rectangle with
these sides this is the condition `Grid.Rectangle.IsEmptyFor`.
-/

namespace SharedLemmasB

open Grid

variable {n : ℕ}

/-- A rectangle whose lower left and upper right corners are points of the grid state `x` has no
point of `x` in its interior exactly when it is empty by its columns. -/
theorem emptyAt_iff_isEmptyFor {r : Rectangle n} {x : Equiv.Perm (Fin n)}
    (hl : x r.left = r.bottom) (hr : x r.right = r.top) :
    EmptyAt x r.left r.right ↔ r.IsEmptyFor x := by
  simp only [EmptyAt, Rectangle.IsEmptyFor, Legacy.isInterior_iff, hl, hr, not_and]

end SharedLemmasB
