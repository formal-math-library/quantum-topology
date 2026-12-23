/-
The projection to the multiples of one fixed vector of a unitary matrix.
-/
import Canon.Lemmas.Walker.Turning.Shift

/-!
# Unitary matrices with one fixed vector

The orthogonal projection to the multiples of a fixed vector of a unitary matrix is that to its
fixed vectors if and only if there are no others.

## Main definition

* `ComparisonTheorems.Walker.lineProjection`

## Main result

* `ComparisonTheorems.Walker.isFixedProjection_lineProjection_iff`
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace ComparisonTheorems.Walker

variable {n : Type*} [Fintype n]

/-- The orthogonal projection to the multiples of a vector. -/
def lineProjection (v : n → ℂ) : Matrix n n ℂ := (star v ⬝ᵥ v)⁻¹ • vecMulVec v (star v)

/-- The projection is Hermitian. -/
theorem isHermitian_lineProjection (v : n → ℂ) : (lineProjection v).IsHermitian := by
  have h : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := (star_dotProduct v v).symm
  rw [Matrix.IsHermitian, lineProjection, conjTranspose_smul, conjTranspose_vecMulVec, star_star,
    star_inv₀, h]

/-- The values of the projection. -/
theorem lineProjection_mulVec (v y : n → ℂ) :
    lineProjection v *ᵥ y = ((star v ⬝ᵥ v)⁻¹ * (star v ⬝ᵥ y)) • v := by
  rw [lineProjection, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- The projection fixes the vector. -/
theorem lineProjection_mulVec_self (v : n → ℂ) : lineProjection v *ᵥ v = v := by
  rw [lineProjection_mulVec]
  rcases eq_or_ne v 0 with rfl | h
  · simp
  · rw [inv_mul_cancel₀ (mt dotProduct_star_self_eq_zero.1 h), one_smul]

/-- The projection is idempotent. -/
theorem lineProjection_mul_self [DecidableEq n] (v : n → ℂ) :
    lineProjection v * lineProjection v = lineProjection v :=
  Matrix.ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, lineProjection_mulVec v (Pi.single i 1), mulVec_smul,
      lineProjection_mulVec_self]

/-- If the unitary matrix `U` fixes `v`, then the projection to the multiples of `v` is that to the
fixed vectors of `U` if and only if there are no others. -/
theorem isFixedProjection_lineProjection_iff [DecidableEq n] {U : unitaryGroup n ℂ} {v : n → ℂ}
    (hv : U.1 *ᵥ v = v) :
    IsFixedProjection U.1 (lineProjection v) ↔ ∀ y, U.1 *ᵥ y = y → ∃ c : ℂ, y = c • v := by
  have hP := isHermitian_lineProjection v
  have hPP := lineProjection_mul_self v
  have hUP : U.1 * lineProjection v = lineProjection v := Matrix.ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, lineProjection_mulVec, mulVec_smul, hv]
  have hPU := mul_eq_of_isHermitian hP hUP
  constructor
  · rintro ⟨-, -, -, hu⟩ y hy
    have h1 : (U.1 - 1 + lineProjection v) *ᵥ (y - lineProjection v *ᵥ y) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, add_mul, sub_mul, hUP, hPP, one_mul, sub_self, zero_add,
        add_mulVec, sub_mulVec, hy, one_mulVec, sub_self, zero_add, sub_self]
    have h2 := (injective_iff_map_eq_zero (Matrix.mulVecLin _)).1
      (Matrix.mulVec_injective_iff_isUnit.2 hu) _ h1
    exact ⟨_, (sub_eq_zero.1 h2).trans (lineProjection_mulVec v y)⟩
  · intro h
    refine ⟨hP, hPP, hUP, Matrix.mulVec_injective_iff_isUnit.1
      ((injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun y hy => ?_)⟩
    have hy' : (U.1 - 1 + lineProjection v) *ᵥ y = 0 := hy
    have h1 : lineProjection v *ᵥ y = 0 := by
      have h2 := congrArg (lineProjection v *ᵥ ·) hy'
      simpa [mulVec_mulVec, mul_add, mul_sub, hPU, hPP] using h2
    rw [add_mulVec, h1, add_zero, sub_mulVec, one_mulVec, sub_eq_zero] at hy'
    obtain ⟨c, rfl⟩ := h y hy'
    rwa [mulVec_smul, lineProjection_mulVec_self] at h1

end ComparisonTheorems.Walker

end
