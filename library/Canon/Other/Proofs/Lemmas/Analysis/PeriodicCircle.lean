import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Functions of period one on the circle

A function of period one takes one value on each point of the circle `ℝ / ℤ`, and two reals give
one point when they differ by an integer.
-/

open Function

namespace Canon

/-- A function of period one takes equal values at parameters that agree modulo one. -/
theorem apply_eq_of_unitAddCircle_eq {X : Type*} {f : ℝ → X} (hf : Periodic f 1) {x y : ℝ}
    (h : (x : UnitAddCircle) = y) : f x = f y := by
  rw [← hf.lift_coe x, ← hf.lift_coe y, h]

/-- Two reals give one point of the circle when they differ by an integer. -/
theorem unitAddCircle_coe_eq_iff {s t : ℝ} :
    (s : UnitAddCircle) = t ↔ ∃ k : ℤ, t = s + k := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by simp at hk; linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by simp [hk]⟩

end Canon
