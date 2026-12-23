import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.BigOperators.Fin

/-!
# The ramp function on the real line

Supports and closed supports of the ramp `x ↦ max 0 (min 1 x)`, of its complement
`x ↦ 1 - max 0 (min 1 x)` and of the constant function `1`. The ramp and its complement are the
members of a partition of unity of `ℝ` that serves as an example in tests.
-/

namespace PartitionOfUnity.Ramp

open Set Function

/-- The ramp is continuous. -/
theorem continuous_ramp : Continuous fun x : ℝ => max 0 (min 1 x) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The ramp takes values at most `1`. -/
theorem ramp_le_one (x : ℝ) : max 0 (min 1 x) ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- The ramp is nonzero exactly on the open half-line `(0, ∞)`. -/
theorem support_ramp : support (fun x : ℝ => max 0 (min 1 x)) = Ioi 0 := by
  ext x
  simp only [mem_support, mem_Ioi]
  constructor
  · intro h
    by_contra hx
    exact h (by rw [min_eq_right (by linarith), max_eq_left (not_lt.1 hx)])
  · intro hx
    have : 0 < min 1 x := lt_min one_pos hx
    rw [max_eq_right this.le]
    exact this.ne'

/-- The complement of the ramp is nonzero exactly on the open half-line `(-∞, 1)`. -/
theorem support_one_sub_ramp : support (fun x : ℝ => 1 - max 0 (min 1 x)) = Iio 1 := by
  ext x
  simp only [mem_support, mem_Iio]
  constructor
  · intro h
    by_contra hx
    exact h (by rw [min_eq_left (not_lt.1 hx), max_eq_right zero_le_one, sub_self])
  · intro hx
    have : max 0 (min 1 x) < 1 := max_lt one_pos (by rw [min_eq_right hx.le]; exact hx)
    linarith

/-- The closed support of the ramp is the closed half-line `[0, ∞)`. -/
theorem tsupport_ramp : tsupport (fun x : ℝ => max 0 (min 1 x)) = Ici 0 := by
  rw [tsupport, support_ramp, closure_Ioi]

/-- The closed support of the complement of the ramp is the closed half-line `(-∞, 1]`. -/
theorem tsupport_one_sub_ramp : tsupport (fun x : ℝ => 1 - max 0 (min 1 x)) = Iic 1 := by
  rw [tsupport, support_one_sub_ramp, closure_Iio]

/-- The closed support of the constant function `1` on the real line is the whole line. -/
theorem tsupport_const_one : tsupport (fun _ : ℝ => (1 : ℝ)) = univ := by
  have : support (fun _ : ℝ => (1 : ℝ)) = univ := by
    ext x
    simp
  rw [tsupport, this, closure_univ]

end PartitionOfUnity.Ramp
