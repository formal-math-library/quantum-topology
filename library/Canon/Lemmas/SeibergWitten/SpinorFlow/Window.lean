/-
Parts of functions on the product of a line and a space.
-/
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Parts of functions on a cylinder

## Main definition

* `SeibergWitten.SpinorFlow.window a t t' b`: the part of the function `a` between two times.
-/

namespace SeibergWitten.SpinorFlow

variable {Y W : Type*}

/-- The function `a` between the times `t` and `t'`, seen from the time `b` and constant before and
after. -/
def window (a : ℝ × Y → W) (t t' b : ℝ) (q : ℝ × Y) : W :=
  a (max t (min (b + q.1) t'), q.2)

theorem window_of_mem {a : ℝ × Y → W} {t t' b : ℝ} {q : ℝ × Y} (h : t ≤ b + q.1)
    (h' : b + q.1 ≤ t') : window a t t' b q = a (b + q.1, q.2) := by
  rw [window, min_eq_left h', max_eq_right h]

theorem continuous_window [TopologicalSpace Y] [TopologicalSpace W] {a : ℝ × Y → W}
    (ha : Continuous a) (t t' b : ℝ) : Continuous (window a t t' b) :=
  ha.comp (by fun_prop)

end SeibergWitten.SpinorFlow
