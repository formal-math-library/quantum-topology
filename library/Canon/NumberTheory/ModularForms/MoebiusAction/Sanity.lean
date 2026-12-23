/-
Tests for the Möbius action of `SL(2, ℝ)` on the upper half-plane.
-/
import Canon.NumberTheory.ModularForms.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Tests for `UpperHalfPlane.sl2Moebius`

* The denominator `c z + d` does not vanish, and `Im (γ z) = Im z / |c z + d|²`.
* The rule `(γ, z) ↦ γ z` is a left action: the identity matrix fixes every point and
  `(γ δ) z = γ (δ z)`; it is not a right action.  It agrees with Mathlib's action of `SL(2, ℝ)`.
* The action is transitive; `-1` acts trivially; the stabiliser of `i` consists of the rotation
  matrices.
* Values: `(1 b; 0 1)` is the translation `z ↦ z + b`, `(t 0; 0 1/t)` the dilation `z ↦ t² z`,
  and `(0 -1; 1 0)` the inversion `z ↦ -1 / z`, which fixes `i`.
* Column vectors: the matrix `γ` carries a column vector `(ω₁, ω₂)` with `ω₂ ≠ 0` and
  `Im (ω₁ / ω₂) > 0` to a vector of the same kind, whose quotient is `γ (ω₁ / ω₂)`.
-/

namespace UpperHalfPlane

open scoped MatrixGroups

/-! ### The denominator and the imaginary part -/

/-- The denominator `c z + d` does not vanish on the upper half-plane. -/
theorem sl2Moebius_denom_ne_zero (γ : SL(2, ℝ)) (z : UpperHalfPlane) :
    ((γ.1 1 0 : ℝ) : ℂ) * (z : ℂ) + (γ.1 1 1 : ℝ) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero,
    Complex.zero_re] at him hre
  have hc : γ.1 1 0 = 0 := by
    rcases mul_eq_zero.mp him with hc | hc
    · exact hc
    · exact absurd hc z.im_pos.ne'
  have hd : γ.1 1 1 = 0 := by simpa [hc] using hre
  have h := γ.det_coe
  rw [Matrix.det_fin_two, hc, hd] at h
  simp at h

/-- The value of `γ z` as a complex number, with the entries of `γ` named. -/
theorem coe_sl2Moebius_of_entries (γ : SL(2, ℝ)) (z : UpperHalfPlane) (a b c d : ℝ)
    (ha : γ.1 0 0 = a) (hb : γ.1 0 1 = b) (hc : γ.1 1 0 = c) (hd : γ.1 1 1 = d) :
    ((sl2Moebius γ z : UpperHalfPlane) : ℂ) = ((a : ℂ) * (z : ℂ) + b) / ((c : ℂ) * (z : ℂ) + d) := by
  subst ha hb hc hd
  rfl

/-- `Im (γ z) = Im z / |c z + d|²`. -/
theorem im_sl2Moebius (γ : SL(2, ℝ)) (z : UpperHalfPlane) :
    (sl2Moebius γ z).im =
      z.im / Complex.normSq (((γ.1 1 0 : ℝ) : ℂ) * (z : ℂ) + (γ.1 1 1 : ℝ)) := by
  have hq := sl2Moebius_denom_ne_zero γ z
  have hq' : Complex.normSq (((γ.1 1 0 : ℝ) : ℂ) * (z : ℂ) + (γ.1 1 1 : ℝ)) ≠ 0 := by
    simpa [Complex.normSq_eq_zero] using hq
  have h := γ.det_coe
  rw [Matrix.det_fin_two] at h
  have e : (sl2Moebius γ z).im = ((sl2Moebius γ z : UpperHalfPlane) : ℂ).im := rfl
  rw [e, coe_sl2Moebius_of_entries γ z (γ.1 0 0) (γ.1 0 1) (γ.1 1 0) (γ.1 1 1) rfl rfl rfl rfl,
    Complex.div_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.add_re, Complex.mul_re, sub_zero]
  have hz : (z : ℂ).im = z.im := rfl
  rw [hz]
  field_simp
  linear_combination h

/-! ### A left action, the same as Mathlib's -/

/-- The Möbius action is Mathlib's action of `SL(2, ℝ)` on the upper half-plane. -/
theorem sl2Moebius_eq_smul (γ : SL(2, ℝ)) (z : UpperHalfPlane) : sl2Moebius γ z = γ • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [sl2Moebius]

/-- The identity matrix fixes every point. -/
theorem sl2Moebius_one (z : UpperHalfPlane) : sl2Moebius 1 z = z := by
  rw [sl2Moebius_eq_smul, one_smul]

/-- The Möbius action is a left action: `(γ δ) z = γ (δ z)`. -/
theorem sl2Moebius_mul (γ δ : SL(2, ℝ)) (z : UpperHalfPlane) :
    sl2Moebius (γ * δ) z = sl2Moebius γ (sl2Moebius δ z) := by
  simp only [sl2Moebius_eq_smul, mul_smul]

/-- The matrix `-1` acts trivially. -/
theorem sl2Moebius_neg_one (z : UpperHalfPlane) : sl2Moebius (-1) z = z := by
  apply UpperHalfPlane.ext
  rw [coe_sl2Moebius_of_entries (-1) z (-1) 0 0 (-1) (by simp) (by simp) (by simp) (by simp)]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  push_cast
  field_simp
  ring

/-! ### Values -/

/-- An upper unitriangular matrix `(1 b; 0 1)` acts as the translation `z ↦ z + b`. -/
theorem coe_sl2Moebius_of_upper (γ : SL(2, ℝ)) (z : UpperHalfPlane) (h00 : γ.1 0 0 = 1)
    (h10 : γ.1 1 0 = 0) (h11 : γ.1 1 1 = 1) :
    ((sl2Moebius γ z : UpperHalfPlane) : ℂ) = (z : ℂ) + (γ.1 0 1 : ℝ) := by
  rw [coe_sl2Moebius_of_entries γ z 1 (γ.1 0 1) 0 1 h00 rfl h10 h11]
  simp

/-- A diagonal matrix `(t 0; 0 s)` (so that `t s = 1`) acts as the dilation `z ↦ t² z`. -/
theorem coe_sl2Moebius_of_diagonal (γ : SL(2, ℝ)) (z : UpperHalfPlane) (h01 : γ.1 0 1 = 0)
    (h10 : γ.1 1 0 = 0) :
    ((sl2Moebius γ z : UpperHalfPlane) : ℂ) = ((γ.1 0 0 : ℝ) : ℂ) ^ 2 * (z : ℂ) := by
  have h := γ.det_coe
  rw [Matrix.det_fin_two, h01, h10] at h
  have hd : γ.1 1 1 ≠ 0 := by
    intro hd
    rw [hd] at h
    simp at h
  have hd' : ((γ.1 1 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
  have h' : ((γ.1 0 0 : ℝ) : ℂ) * (γ.1 1 1 : ℝ) = 1 := by
    have : γ.1 0 0 * γ.1 1 1 = 1 := by linarith
    exact_mod_cast this
  rw [coe_sl2Moebius_of_entries γ z (γ.1 0 0) 0 0 (γ.1 1 1) rfl h01 h10 rfl]
  simp only [Complex.ofReal_zero, add_zero, zero_mul, zero_add]
  rw [div_eq_iff hd']
  linear_combination (-((γ.1 0 0 : ℝ) : ℂ) * (z : ℂ)) * h'

/-- The matrix `(0 -1; 1 0)` acts as the inversion `z ↦ -1 / z`. -/
theorem coe_sl2Moebius_of_inversion (γ : SL(2, ℝ)) (z : UpperHalfPlane) (h00 : γ.1 0 0 = 0)
    (h01 : γ.1 0 1 = -1) (h10 : γ.1 1 0 = 1) (h11 : γ.1 1 1 = 0) :
    ((sl2Moebius γ z : UpperHalfPlane) : ℂ) = -1 / (z : ℂ) := by
  rw [coe_sl2Moebius_of_entries γ z 0 (-1) 1 0 h00 h01 h10 h11]
  simp

/-- The inversion `(0 -1; 1 0)` fixes the point `i`. -/
theorem sl2Moebius_inversion_I (γ : SL(2, ℝ)) (h00 : γ.1 0 0 = 0) (h01 : γ.1 0 1 = -1)
    (h10 : γ.1 1 0 = 1) (h11 : γ.1 1 1 = 0) : sl2Moebius γ UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [coe_sl2Moebius_of_inversion γ _ h00 h01 h10 h11]
  simp [UpperHalfPlane.coe_I]

/-- The translation by `1` moves `i` to `1 + i`: the action is not trivial, and the matrix is
read with its upper right entry in the numerator. -/
theorem sl2Moebius_translation_I (γ : SL(2, ℝ)) (h00 : γ.1 0 0 = 1) (h01 : γ.1 0 1 = 1)
    (h10 : γ.1 1 0 = 0) (h11 : γ.1 1 1 = 1) :
    ((sl2Moebius γ UpperHalfPlane.I : UpperHalfPlane) : ℂ) = 1 + Complex.I := by
  rw [coe_sl2Moebius_of_upper γ _ h00 h10 h11, h01, UpperHalfPlane.coe_I]
  push_cast
  ring

/-! ### Transitivity and the stabiliser of `i` -/

/-- The action is transitive. -/
theorem exists_sl2Moebius_eq (z w : UpperHalfPlane) : ∃ γ : SL(2, ℝ), sl2Moebius γ z = w := by
  obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq SL(2, ℝ) z w
  exact ⟨γ, by rw [sl2Moebius_eq_smul, hγ]⟩

/-- A matrix fixes `i` exactly when it is a rotation matrix `(a b; -b a)`. -/
theorem sl2Moebius_I_eq_I_iff (γ : SL(2, ℝ)) :
    sl2Moebius γ UpperHalfPlane.I = UpperHalfPlane.I ↔
      γ.1 0 0 = γ.1 1 1 ∧ γ.1 0 1 = -γ.1 1 0 := by
  have hq := sl2Moebius_denom_ne_zero γ UpperHalfPlane.I
  rw [UpperHalfPlane.ext_iff,
    coe_sl2Moebius_of_entries γ _ (γ.1 0 0) (γ.1 0 1) (γ.1 1 0) (γ.1 1 1) rfl rfl rfl rfl,
    div_eq_iff hq, UpperHalfPlane.coe_I, Complex.ext_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The rule is not a right action: there are `γ`, `δ` and `z` with
`(γ δ) z ≠ δ (γ z)`. -/
theorem exists_sl2Moebius_mul_ne :
    ∃ (γ δ : SL(2, ℝ)) (z : UpperHalfPlane), sl2Moebius (γ * δ) z ≠ sl2Moebius δ (sl2Moebius γ z) := by
  have key : ∀ γ δ : SL(2, ℝ), γ.1 0 0 = 1 → γ.1 0 1 = 1 → γ.1 1 0 = 0 → γ.1 1 1 = 1 →
      δ.1 0 0 = 0 → δ.1 0 1 = -1 → δ.1 1 0 = 1 → δ.1 1 1 = 0 →
      sl2Moebius (γ * δ) UpperHalfPlane.I ≠ sl2Moebius δ (sl2Moebius γ UpperHalfPlane.I) := by
    intro γ δ g00 g01 g10 g11 d00 d01 d10 d11 h
    rw [sl2Moebius_mul, sl2Moebius_inversion_I δ d00 d01 d10 d11] at h
    have h1 := congrArg UpperHalfPlane.coe h
    rw [coe_sl2Moebius_of_inversion δ _ d00 d01 d10 d11,
      sl2Moebius_translation_I γ g00 g01 g10 g11] at h1
    have h2 := congrArg Complex.re h1
    norm_num [Complex.div_re, Complex.normSq] at h2
  exact ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩,
    ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, UpperHalfPlane.I,
    key _ _ rfl rfl rfl rfl rfl rfl rfl rfl⟩

/-! ### Column vectors -/

/-- The matrix `γ` carries the column vector `(z, 1)` to `(c z + d)` times the column vector
`(γ z, 1)`: on column vectors up to scalars, the action is multiplication by `γ`. -/
theorem mulVec_eq_smul_sl2Moebius (γ : SL(2, ℝ)) (z : UpperHalfPlane) :
    (γ.1.map Complex.ofReal).mulVec ![(z : ℂ), 1] =
      (((γ.1 1 0 : ℝ) : ℂ) * (z : ℂ) + (γ.1 1 1 : ℝ)) •
        ![((sl2Moebius γ z : UpperHalfPlane) : ℂ), 1] := by
  have hq := sl2Moebius_denom_ne_zero γ z
  rw [coe_sl2Moebius_of_entries γ z (γ.1 0 0) (γ.1 0 1) (γ.1 1 0) (γ.1 1 1) rfl rfl rfl rfl]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_div_cancel₀ _ hq]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For a column vector `(ω₁, ω₂)` with `ω₂ ≠ 0` and `Im (ω₁ / ω₂) > 0`, the vector
`γ (ω₁, ω₂) = (a ω₁ + b ω₂, c ω₁ + d ω₂)` has nonzero second coordinate and its quotient is
`γ (ω₁ / ω₂)`. -/
theorem quotient_mulVec_eq_sl2Moebius (γ : SL(2, ℝ)) (ω₁ ω₂ : ℂ) (h₂ : ω₂ ≠ 0)
    (h : 0 < (ω₁ / ω₂).im) :
    ((γ.1 1 0 : ℝ) : ℂ) * ω₁ + (γ.1 1 1 : ℝ) * ω₂ ≠ 0 ∧
      (((γ.1 0 0 : ℝ) : ℂ) * ω₁ + (γ.1 0 1 : ℝ) * ω₂) /
          (((γ.1 1 0 : ℝ) : ℂ) * ω₁ + (γ.1 1 1 : ℝ) * ω₂) =
        ((sl2Moebius γ ⟨ω₁ / ω₂, h⟩ : UpperHalfPlane) : ℂ) := by
  have hq := sl2Moebius_denom_ne_zero γ ⟨ω₁ / ω₂, h⟩
  have hq' : ((γ.1 1 0 : ℝ) : ℂ) * (ω₁ / ω₂) + (γ.1 1 1 : ℝ) ≠ 0 := hq
  have e : ((γ.1 1 0 : ℝ) : ℂ) * ω₁ + (γ.1 1 1 : ℝ) * ω₂ =
      (((γ.1 1 0 : ℝ) : ℂ) * (ω₁ / ω₂) + (γ.1 1 1 : ℝ)) * ω₂ := by
    field_simp
  refine ⟨by rw [e]; exact mul_ne_zero hq' h₂, ?_⟩
  rw [coe_sl2Moebius_of_entries γ _ (γ.1 0 0) (γ.1 0 1) (γ.1 1 0) (γ.1 1 1) rfl rfl rfl rfl, e]
  change _ = (((γ.1 0 0 : ℝ) : ℂ) * (ω₁ / ω₂) + (γ.1 0 1 : ℝ)) /
    (((γ.1 1 0 : ℝ) : ℂ) * (ω₁ / ω₂) + (γ.1 1 1 : ℝ))
  field_simp

end UpperHalfPlane
