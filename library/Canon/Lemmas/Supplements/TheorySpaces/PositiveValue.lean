/-
The value of a constant map to a spectrum, at any point.
-/
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.TheorySpaces

/-!
# The values of the positive lines

The spectrum `A_pos` consists of the constant maps from `Bℤ/2` to `A`.  Its map to `A` takes such a
map to its value at one point, and the value is the same at every point.

## Main results

* `Supplements.positiveLines.value_app_apply`: the value, at any point.
-/

namespace Supplements.positiveLines

/-- The map `A_pos → A` takes a constant map to its value at any point `x` of `Bℤ/2`. -/
theorem value_app_apply (A : SequentialSpectrum.{0}) (n : ℕ) (f : (positiveLines A).space n)
    (x : MilnorJoin.Base ℤˣ) :
    SequentialSpectrum.Hom.app (value A) n f = ContinuousMap.toFun f.1 x := by
  obtain ⟨_, a, rfl⟩ := f
  rfl

end Supplements.positiveLines
