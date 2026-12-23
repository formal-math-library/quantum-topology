import Mathlib.Data.Real.Basic

/-!
# Positive real points of a split algebraic torus

The set of points at which all coordinates of the torus are positive real numbers, on which the
positive structures of Fock and Goncharov are read.
-/

namespace Canon

/-- The positive real points of the split algebraic torus with coordinates indexed by `E`: the
assignments of a positive real number to each coordinate.

-/
abbrev PositivePoints (E : Type*) : Type _ := {x : E → ℝ // ∀ e, 0 < x e}

end Canon
