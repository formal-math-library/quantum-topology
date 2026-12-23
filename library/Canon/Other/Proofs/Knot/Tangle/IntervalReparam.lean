import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Changes of parameter on the unit interval

An arc is parametrised by `[0, 1]`; its parameter may be changed by a diffeomorphism of the
interval that keeps both ends in place. We record such a map on the whole line.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- A direction-preserving diffeomorphism of `[0, 1]`, extended to the line.
-/
structure IntervalReparam where
  /-- The map. -/
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  deriv_pos : ∀ t, 0 < deriv toFun t
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  surjective : Function.Surjective toFun

namespace IntervalReparam

/-- The identity. -/
protected def id : IntervalReparam where
  toFun t := t
  smooth := contDiff_id
  deriv_pos t := by simp
  map_zero := rfl
  map_one := rfl
  surjective t := ⟨t, rfl⟩

end IntervalReparam

end Canon
