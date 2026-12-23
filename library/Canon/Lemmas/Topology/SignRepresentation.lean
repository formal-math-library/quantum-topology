import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The sign representation

The units `±1` of `ℤ` act on the real line by multiplication; this is the sign representation
of the group with two elements.  The origin is its only fixed point.
-/

namespace SignRepresentation

/-- The origin of the real line, a fixed point of the action of the units `±1` of `ℤ` by
multiplication. -/
def zero : MulAction.fixedPoints ℤˣ ℝ :=
  ⟨0, fun u => smul_zero u⟩

/-- The unit `-1` of `ℤ` sends the real number `1` to `-1`. -/
theorem neg_one_smul_one : (-1 : ℤˣ) • (1 : ℝ) = -1 := by
  simp [Units.smul_def]

end SignRepresentation
