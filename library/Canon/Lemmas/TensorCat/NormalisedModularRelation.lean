import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.PositiveDimension

/-!
# The modular relation for the normalised S-matrix

Let `C` be a modular category over `ℂ` with twist `θ`, let `S' = (s_{a^*, b})` be the matrix
`TensorCat.dualSMatrix`, `T` the diagonal matrix `TensorCat.twistMatrix` of the twists and `D`
a non-zero complex number.  Then

* `TensorCat.IsModular.inv_smul_dualSMatrix_mul_twistMatrix_pow_three`:
  `((D⁻¹ S') T)³ = (τ⁺ / D) (D⁻¹ S')²`;
* `TensorCat.IsModular.inv_smul_dualSMatrix_mul_twistMatrix_pow_three_eq_iff`: a scalar `c`
  satisfies `((D⁻¹ S') T)³ = c (D⁻¹ S')²` exactly when `c = τ⁺ / D`;
* `TensorCat.IsPremodular.exists_pos_sqrt_premodularDim`: the real square root of the real part
  of `dim C` is positive and its square is `dim C`.

Two lemmas on the exponential: `TensorCat.exp_two_pi_mul_div_eight_eq_iff` says that
`e^{2πi z/8} = e^{2πi w/8}` exactly when `z` and `w` have the same class in `ℂ/8ℤ`, and
`TensorCat.exists_exp_two_pi_mul_div_eight_eq` that every non-zero complex number is of the
form `e^{2πi z/8}`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix

section Exponential

/-- The numbers `e^{2πi z/8}` and `e^{2πi w/8}` are equal exactly when `z` and `w` have the same
class in `ℂ/8ℤ`. -/
theorem exp_two_pi_mul_div_eight_eq_iff (z w : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * z / 8) = Complex.exp (2 * Real.pi * Complex.I * w / 8) ↔
      (z : AddCircle (8 : ℂ)) = w := by
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Complex.exp_eq_exp_iff_exists_int, QuotientAddGroup.eq_iff_sub_mem,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (z - w - n * 8) = 0 := by
      linear_combination 8 * hn
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hpi
    · rw [zsmul_eq_mul]
      linear_combination -h2
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul] at hn
    have h3 : z = w + n * 8 := by linear_combination -hn
    rw [h3]
    ring

/-- Every non-zero complex number is `e^{2πi z/8}` for some complex number `z`. -/
theorem exists_exp_two_pi_mul_div_eight_eq {c : ℂ} (hc : c ≠ 0) :
    ∃ z : ℂ, Complex.exp (2 * Real.pi * Complex.I * z / 8) = c := by
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨8 * Complex.log c / (2 * Real.pi * Complex.I), ?_⟩
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (8 * Complex.log c / (2 * Real.pi * Complex.I)) / 8 =
    Complex.log c by field_simp, Complex.exp_log hc]

end Exponential

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a pre-modular category over `ℂ` the real square root of the real part of
`dim C = ∑ d_X²` is a positive real number whose square is `dim C`. -/
theorem IsPremodular.exists_pos_sqrt_premodularDim (h : IsPremodular ℂ θ) :
    0 < Real.sqrt (premodularDim ℂ θ).re ∧
      ((Real.sqrt (premodularDim ℂ θ).re : ℝ) : ℂ) ^ 2 = premodularDim ℂ θ := by
  obtain ⟨r, hr, hD⟩ := h.exists_pos_map_premodularDim (RingHom.id ℂ)
  rw [RingHom.id_apply] at hD
  rw [hD, Complex.ofReal_re]
  exact ⟨Real.sqrt_pos.2 hr, by rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]⟩

variable [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- **The modular relation for the normalised S-matrix.**  In a modular category over `ℂ`, for
a non-zero number `D`: `((D⁻¹ S') T)³ = (τ⁺ / D) (D⁻¹ S')²`, where `S' = (s_{a^*, b})`, `T` is
the diagonal matrix of the twists and `τ⁺` the Gauss sum of the twists. -/
theorem IsModular.inv_smul_dualSMatrix_mul_twistMatrix_pow_three (h : IsModular ℂ θ) {D : ℂ}
    (hD : D ≠ 0) :
    ((D⁻¹ • dualSMatrix ℂ θ) * twistMatrix ℂ θ) ^ 3 =
      (gaussSum ℂ θ 1 / D) • (D⁻¹ • dualSMatrix ℂ θ) ^ 2 := by
  rw [Matrix.smul_mul, smul_pow, smul_pow, h.dualSMatrix_mul_twistMatrix_pow_three ℂ, smul_smul,
    smul_smul]
  congr 1
  field_simp

/-- In a modular category over `ℂ`, for a non-zero number `D`, the square of the normalised
S-matrix `D⁻¹ S'` is not zero. -/
theorem IsModular.inv_smul_dualSMatrix_sq_ne_zero (h : IsModular ℂ θ) {D : ℂ} (hD : D ≠ 0) :
    (D⁻¹ • dualSMatrix ℂ θ) ^ 2 ≠ 0 := by
  have := h.1.1
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit ℂ C⟩
  rw [smul_pow]
  intro h0
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact pow_ne_zero 2 (inv_ne_zero hD) h1
  · exact ((h.isUnit_dualSMatrix ℂ).pow 2).ne_zero h1

/-- **The scalar of the modular relation is unique.**  In a modular category over `ℂ`, for a
non-zero number `D`, a scalar `c` satisfies `((D⁻¹ S') T)³ = c (D⁻¹ S')²` exactly when
`c = τ⁺ / D`. -/
theorem IsModular.inv_smul_dualSMatrix_mul_twistMatrix_pow_three_eq_iff (h : IsModular ℂ θ)
    {D : ℂ} (hD : D ≠ 0) (c : ℂ) :
    ((D⁻¹ • dualSMatrix ℂ θ) * twistMatrix ℂ θ) ^ 3 = c • (D⁻¹ • dualSMatrix ℂ θ) ^ 2 ↔
      c = gaussSum ℂ θ 1 / D := by
  rw [h.inv_smul_dualSMatrix_mul_twistMatrix_pow_three hD]
  constructor
  · intro h1
    have h2 : (gaussSum ℂ θ 1 / D - c) • (D⁻¹ • dualSMatrix ℂ θ) ^ 2 = 0 := by
      rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact (sub_eq_zero.1 h3).symm
    · exact absurd h3 (h.inv_smul_dualSMatrix_sq_ne_zero hD)
  · rintro rfl
    rfl

end TensorCat
