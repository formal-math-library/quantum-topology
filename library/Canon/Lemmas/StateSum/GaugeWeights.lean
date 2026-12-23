/-
The weights of gauge theory with the group of two elements.
-/
import Canon.Published3.StateSum.Weights
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic

/-!
# The weights of gauge theory with two elements

* `StateSum.gaugeWeights`: the weights for which a colouring of the edges by elements of the group
  counts when the colours around every triangle add up to zero.
-/

namespace StateSum

/-- The weights of gauge theory with the group of two elements: a triangle has the weight `1` if the
colours of its edges add up to zero, and otherwise `0`; edges and tetrahedra have the weight `1`. -/
def gaugeWeights : Published3.StateSumWeights ℚ (ZMod 2) where
  edge _ := 1
  triangle i j k := if i + j + k = 0 then 1 else 0
  tetrahedron _ _ _ _ _ _ := 1
  triangle_swap := by decide
  triangle_swap' := by decide
  tetrahedron_swap _ _ _ _ _ _ := rfl
  tetrahedron_swap' _ _ _ _ _ _ := rfl
  tetrahedron_flip _ _ _ _ _ _ := rfl

end StateSum
