/-
The profile of the squeeze of the rows of a ruled tail.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The squeeze profile

The rows of a ruled tail are shortened between two heights by a factor that is `1` near the two
ends of the replaced part and a small constant in the middle. The factor is the function
`RibbonGraphB.squeezeProfile a b c d μ₀`: it is smooth, equal to `1` outside `(a, d)` and to
`μ₀` on `[b, c]`, and lies between `μ₀` and `1`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The squeeze profile: the factor `1` below the height `a` and above the height `d`, the
factor `μ₀` between the heights `b` and `c`. -/
def squeezeProfile (a b c d μ₀ z : ℝ) : ℝ :=
  1 - (1 - μ₀) * (smoothStep a b z * (1 - smoothStep c d z))

variable {a b c d μ₀ z : ℝ}

theorem contDiff_squeezeProfile (a b c d μ₀ : ℝ) : ContDiff ℝ ∞ (squeezeProfile a b c d μ₀) :=
  contDiff_const.sub (contDiff_const.mul
    ((contDiff_smoothStep a b).mul (contDiff_const.sub (contDiff_smoothStep c d))))

theorem squeezeProfile_of_le (hab : a < b) (h : z ≤ a) : squeezeProfile a b c d μ₀ z = 1 := by
  unfold squeezeProfile
  rw [smoothStep_of_le hab h, zero_mul, mul_zero, sub_zero]

theorem squeezeProfile_of_ge (hcd : c < d) (h : d ≤ z) : squeezeProfile a b c d μ₀ z = 1 := by
  unfold squeezeProfile
  rw [smoothStep_of_ge hcd h, sub_self, mul_zero, mul_zero, sub_zero]

theorem squeezeProfile_of_mem (hab : a < b) (hcd : c < d) (h : z ∈ Icc b c) :
    squeezeProfile a b c d μ₀ z = μ₀ := by
  unfold squeezeProfile
  rw [smoothStep_of_ge hab h.1, smoothStep_of_le hcd h.2]
  ring

theorem le_squeezeProfile (hμ : μ₀ ≤ 1) (z : ℝ) : μ₀ ≤ squeezeProfile a b c d μ₀ z := by
  have h1 := smoothStep_nonneg a b z
  have h2 := smoothStep_le_one a b z
  have h3 := smoothStep_nonneg c d z
  have h4 := smoothStep_le_one c d z
  have h5 : smoothStep a b z * (1 - smoothStep c d z) ≤ 1 := by nlinarith
  unfold squeezeProfile
  nlinarith

theorem squeezeProfile_le_one (hμ : μ₀ ≤ 1) (z : ℝ) : squeezeProfile a b c d μ₀ z ≤ 1 := by
  have h1 := smoothStep_nonneg a b z
  have h4 := smoothStep_le_one c d z
  have h5 : 0 ≤ smoothStep a b z * (1 - smoothStep c d z) := mul_nonneg h1 (sub_nonneg.2 h4)
  unfold squeezeProfile
  nlinarith

theorem squeezeProfile_pos (hμ₀ : 0 < μ₀) (hμ : μ₀ ≤ 1) (z : ℝ) :
    0 < squeezeProfile a b c d μ₀ z :=
  hμ₀.trans_le (le_squeezeProfile hμ z)

end RibbonGraphB

end
