/-
Turning plane vectors by an angle.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.RowInterp

/-!
# Turning plane vectors

The rows of a band are turned about its core by turning their vectors: `RibbonGraphB.turnVec θ`
is the rotation of the plane by the angle `θ`. It is additive in the angle, linear in the
vector, keeps lengths, and adds `θ` to the angle of a vector.
-/

open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The plane vector `v` turned by the angle `θ`. -/
def turnVec (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * v.1 - Real.sin θ * v.2, Real.sin θ * v.1 + Real.cos θ * v.2)

/-- Turning by the angle `0` changes nothing. -/
@[simp] theorem turnVec_zero (v : ℝ × ℝ) : turnVec 0 v = v := by
  simp [turnVec]

/-- Turning by a whole number of full turns changes nothing. -/
theorem turnVec_int_mul_two_pi (k : ℤ) (v : ℝ × ℝ) : turnVec (k * (2 * Real.pi)) v = v := by
  unfold turnVec
  rw [Real.cos_int_mul_two_pi,
    Real.sin_eq_zero_iff_cos_eq.2 (Or.inl (Real.cos_int_mul_two_pi k))]
  simp

/-- Turning a vector of the angle `α` by `θ` gives the vector of the same length and the angle
`α + θ`. -/
theorem turnVec_polar (θ r α : ℝ) :
    turnVec θ (r * Real.cos α, r * Real.sin α) =
      (r * Real.cos (α + θ), r * Real.sin (α + θ)) := by
  unfold turnVec
  rw [Real.cos_add, Real.sin_add]
  ext <;> simp only <;> ring

/-- Turning keeps the length of a vector. -/
theorem turnVec_sq_add_sq (θ : ℝ) (v : ℝ × ℝ) :
    (turnVec θ v).1 ^ 2 + (turnVec θ v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  unfold turnVec
  simp only
  nlinarith [sq_nonneg v.1, sq_nonneg v.2]

/-- Turning a nonzero vector gives a nonzero vector. -/
theorem turnVec_ne_zero {v : ℝ × ℝ} (h : v ≠ 0) (θ : ℝ) : turnVec θ v ≠ 0 := by
  intro h0
  have h1 := turnVec_sq_add_sq θ v
  rw [h0] at h1
  exact (sq_add_sq_pos_of_ne_zero h).ne' (by simpa using h1.symm)

/-- A smooth row turned by a smooth angle is smooth. -/
theorem contDiff_turnVec {φ : ℝ → ℝ} {w : ℝ → ℝ × ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ fun z => turnVec (φ z) (w z) := by
  unfold turnVec
  fun_prop

/-- Turning the vectors of a row keeps their lengths. -/
theorem rowLength_turnVec (φ : ℝ → ℝ) (w : ℝ → ℝ × ℝ) (z : ℝ) :
    rowLength (fun z => turnVec (φ z) (w z)) z = rowLength w z := by
  unfold rowLength
  rw [turnVec_sq_add_sq]

end RibbonGraphB

end
