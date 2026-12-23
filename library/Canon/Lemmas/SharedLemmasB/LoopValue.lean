import Canon.Lemmas.Subfactor.PathLevel
import Canon.Skein.TemperleyLieb.Diagram

/-!
# The loop value of the path model is the loop weight at a root of unity

`TemperleyLieb.loopWeight q` is the value `q + q⁻¹` of a circle at a parameter `q` of any
commutative ring, and `Subfactor.PathLevel.loop r` is the real number `2 cos (π / r)`. The second
is the first for exactly two complex parameters, the root of unity `exp (π i / r)` and its inverse.
-/

namespace SharedLemmasB.LoopValue

open Complex

/-- The loop weight at the complex parameter `q` is the loop value of the path model on the line
graph with `r - 1` vertices exactly when `q` is `exp (π i / r)` or its inverse. -/
theorem loopWeight_eq_loop_iff (r : ℕ) (q : ℂˣ) :
    TemperleyLieb.loopWeight q = (Subfactor.PathLevel.loop r : ℂ) ↔
      (q : ℂ) = exp (Real.pi * I / r) ∨ (q : ℂ) = exp (-(Real.pi * I / r)) := by
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  have hz : exp (Real.pi * I / r) ≠ 0 := exp_ne_zero _
  have hloop : (Subfactor.PathLevel.loop r : ℂ) =
      exp (Real.pi * I / r) + (exp (Real.pi * I / r))⁻¹ := by
    rw [Subfactor.PathLevel.loop, ofReal_mul, ofReal_cos, ofReal_div, ofReal_natCast, ofReal_ofNat,
      two_cos, ← exp_neg]
    congr 2 <;> ring
  rw [TemperleyLieb.loopWeight, hloop, exp_neg, Units.val_inv_eq_inv_val]
  generalize exp (Real.pi * I / r) = z at hz ⊢
  constructor
  · intro h
    have h' : ((q : ℂ) - z) * (q * z - 1) = 0 := by
      field_simp at h
      linear_combination h
    exact (mul_eq_zero.1 h').imp sub_eq_zero.1 fun h => eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h)
  · rintro (h | h)
    · rw [h]
    · rw [h, inv_inv, add_comm]

end SharedLemmasB.LoopValue
