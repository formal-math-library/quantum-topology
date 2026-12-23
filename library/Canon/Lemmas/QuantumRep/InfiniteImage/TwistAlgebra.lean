/-
The algebra of two disc twists on a two-dimensional block.
-/
import Canon.Lemmas.QuantumRep.InfiniteOrder

/-!
# Two disc twists on a two-dimensional block: the algebra

Let `a` be a nonzero complex number, `δ = -a² - a⁻²` the value of a trivial loop and
`c = a⁴ + a⁻⁴`.  In the skein module of a handlebody, the full twists of two strands along a
separating disc and along a non-separating disc act on the span of two multicurves `u`, `v` by
the matrices

`!![a⁸, 0; a⁶ - a², 1]` and `!![1, a⁶ - a²; 0, a⁸]`,

or by the same matrices with `a⁻¹` in place of `a`, according to the handedness of the twist.
This file contains the facts about these matrices which do not involve topology.

## Main results

* `QuantumRep.bridgeMatrix_mul_inv`: the matrix of the full twist along the non-separating disc
  for `a⁻¹` is the inverse of the matrix for `a`.
* `QuantumRep.det_neckMatrix_mul_bridgeMatrix_inv`,
  `QuantumRep.trace_neckMatrix_mul_bridgeMatrix_inv`: the product of the two full twists of
  opposite handedness has determinant `1` and trace `c² - c`.
* `QuantumRep.neckMatrix_mul_bridgeMatrix_inv_pow_ne`: no positive power of it is a scalar
  matrix when `a⁴` is a primitive root of unity of order `r ≥ 5`, `r ≠ 6, 10`.
* `QuantumRep.det_gram_ne_zero`: the matrix `!![δ, δ²; δ², δ λ²]`, `λ = -a⁴ - a⁻⁴`, of the
  Kauffman brackets of `u`, `v` alone and with a circle round the non-separating disc is
  invertible.
-/

open Matrix

namespace QuantumRep

/-- The matrices `!![1, a⁶ - a²; 0, a⁸]` of the full twist along the non-separating disc for `a`
and for `a⁻¹` are inverse to each other. -/
theorem bridgeMatrix_mul_inv {a : ℂ} (ha : a ≠ 0) :
    (!![1, a ^ 6 - a ^ 2; 0, a ^ 8] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![1, a⁻¹ ^ 6 - a⁻¹ ^ 2; 0, a⁻¹ ^ 8] = 1 := by
  have h1 : 1 * (a⁻¹ ^ 6 - a⁻¹ ^ 2) + (a ^ 6 - a ^ 2) * a⁻¹ ^ 8 = 0 := by
    field_simp
    ring
  have h2 : a ^ 8 * a⁻¹ ^ 8 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]
  rw [Matrix.mul_fin_two, Matrix.one_fin_two, h1, h2]
  simp

/-- The product of the full twist along the separating disc for `a` and the full twist along the
non-separating disc for `a⁻¹` has determinant `1`. -/
theorem det_neckMatrix_mul_bridgeMatrix_inv {a : ℂ} (ha : a ≠ 0) :
    ((!![a ^ 8, 0; a ^ 6 - a ^ 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![1, a⁻¹ ^ 6 - a⁻¹ ^ 2; 0, a⁻¹ ^ 8]).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  field_simp
  ring

/-- The product of the full twist along the separating disc for `a` and the full twist along the
non-separating disc for `a⁻¹` has trace `c² - c`, `c = a⁴ + a⁻⁴`. -/
theorem trace_neckMatrix_mul_bridgeMatrix_inv {a : ℂ} (ha : a ≠ 0) :
    ((!![a ^ 8, 0; a ^ 6 - a ^ 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![1, a⁻¹ ^ 6 - a⁻¹ ^ 2; 0, a⁻¹ ^ 8]).trace =
      (a ^ 4 + (a ^ 4)⁻¹) ^ 2 - (a ^ 4 + (a ^ 4)⁻¹) := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  field_simp
  ring

/-- **No power of the product of the two twists is a scalar.**  Let `a⁴` be a primitive root of
unity of order `r ≥ 5`, `r ≠ 6, 10`.  No positive power of the product of the full twist along
the separating disc for `a` and the full twist along the non-separating disc for `a⁻¹` is a
scalar matrix. -/
theorem neckMatrix_mul_bridgeMatrix_inv_pow_ne {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10)
    {a : ℂ} (hζ : IsPrimitiveRoot (a ^ 4) r) {m : ℕ} (hm : 0 < m) (s : ℂ) :
    ((!![a ^ 8, 0; a ^ 6 - a ^ 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![1, a⁻¹ ^ 6 - a⁻¹ ^ 2; 0, a⁻¹ ^ 8]) ^ m ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    have h0 := hζ.pow_eq_one
    rw [zero_pow (by norm_num), zero_pow (by omega)] at h0
    exact zero_ne_one h0
  exact pow_ne_smul_one_of_trace_eq h5 h6 h10 hζ _ (det_neckMatrix_mul_bridgeMatrix_inv ha)
    (trace_neckMatrix_mul_bridgeMatrix_inv ha) hm s

/-- **The twists of either handedness.**  Let `a⁴` be a primitive root of unity of order `r ≥ 5`,
`r ≠ 6, 10`, and let `Ma` and `Mb` be the matrices of a full twist along the separating disc and
of a full twist along the non-separating disc, each for `a` or for `a⁻¹`.  Then no positive power
of `Ma * Mb⁻¹` is a scalar matrix, or no positive power of `Ma * Mb` is: the first when the two
twists have the same handedness, the second when they have not. -/
theorem exists_mul_pow_ne_of_twistMatrices {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10)
    {a : ℂ} (hζ : IsPrimitiveRoot (a ^ 4) r) {Ma Mb : Matrix (Fin 2) (Fin 2) ℂ}
    (hMa : Ma = !![a ^ 8, 0; a ^ 6 - a ^ 2, 1] ∨ Ma = !![a⁻¹ ^ 8, 0; a⁻¹ ^ 6 - a⁻¹ ^ 2, 1])
    (hMb : Mb = !![1, a ^ 6 - a ^ 2; 0, a ^ 8] ∨ Mb = !![1, a⁻¹ ^ 6 - a⁻¹ ^ 2; 0, a⁻¹ ^ 8]) :
    (∀ m : ℕ, 0 < m → ∀ s : ℂ, (Ma * Mb⁻¹) ^ m ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∨
      ∀ m : ℕ, 0 < m → ∀ s : ℂ, (Ma * Mb) ^ m ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    have h0 := hζ.pow_eq_one
    rw [zero_pow (by norm_num), zero_pow (by omega)] at h0
    exact zero_ne_one h0
  have hζ' : IsPrimitiveRoot (a⁻¹ ^ 4) r := by
    rw [inv_pow]
    exact hζ.inv
  have hinv : (!![1, a ^ 6 - a ^ 2; 0, a ^ 8] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      !![1, a⁻¹ ^ 6 - a⁻¹ ^ 2; 0, a⁻¹ ^ 8] :=
    Matrix.inv_eq_right_inv (bridgeMatrix_mul_inv ha)
  have hinv' : (!![1, a⁻¹ ^ 6 - a⁻¹ ^ 2; 0, a⁻¹ ^ 8] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      !![1, a ^ 6 - a ^ 2; 0, a ^ 8] := by
    refine Matrix.inv_eq_right_inv ?_
    have h := bridgeMatrix_mul_inv (inv_ne_zero ha)
    rwa [inv_inv] at h
  have key := fun m (hm : 0 < m) s => neckMatrix_mul_bridgeMatrix_inv_pow_ne h5 h6 h10 hζ hm s
  have key' := fun m (hm : 0 < m) s =>
    neckMatrix_mul_bridgeMatrix_inv_pow_ne h5 h6 h10 hζ' hm s
  simp only [inv_inv] at key'
  rcases hMa with rfl | rfl <;> rcases hMb with rfl | rfl
  · left
    rw [hinv]
    exact key
  · right
    exact key
  · right
    exact key'
  · left
    rw [hinv']
    exact key'

/-- **The brackets of the block are independent.**  Let `δ = -a² - a⁻²` and `λ = -a⁴ - a⁻⁴`.  If
`a⁴` is not `1`, not `-1` and not a primitive cube root of unity, the matrix
`!![δ, δ²; δ², δ λ²]` is invertible: its determinant is `δ² (c - 2) (c + 1)`, `c = a⁴ + a⁻⁴`. -/
theorem det_gram_ne_zero {a : ℂ} (ha : a ≠ 0) (h1 : a ^ 4 ≠ 1) (h2 : a ^ 4 ≠ -1)
    (h3 : a ^ 12 ≠ 1) :
    (!![-a ^ 2 - a⁻¹ ^ 2, (-a ^ 2 - a⁻¹ ^ 2) ^ 2;
        (-a ^ 2 - a⁻¹ ^ 2) ^ 2, (-a ^ 2 - a⁻¹ ^ 2) * (-a ^ 4 - a⁻¹ ^ 4) ^ 2] :
      Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
  rw [Matrix.det_fin_two_of]
  have h4 : (-a ^ 2 - a⁻¹ ^ 2) * ((-a ^ 2 - a⁻¹ ^ 2) * (-a ^ 4 - a⁻¹ ^ 4) ^ 2) -
      (-a ^ 2 - a⁻¹ ^ 2) ^ 2 * (-a ^ 2 - a⁻¹ ^ 2) ^ 2 =
      (a ^ 4 + 1) ^ 2 * (a ^ 4 - 1) ^ 2 * (a ^ 8 + a ^ 4 + 1) / a ^ 12 := by
    field_simp
    ring
  rw [h4]
  have h5 : a ^ 8 + a ^ 4 + 1 ≠ 0 := by
    intro h0
    apply h3
    have : a ^ 12 - 1 = (a ^ 4 - 1) * (a ^ 8 + a ^ 4 + 1) := by ring
    rw [h0, mul_zero] at this
    linear_combination this
  have h6 : a ^ 4 + 1 ≠ 0 := fun h0 => h2 (by linear_combination h0)
  have h7 : a ^ 4 - 1 ≠ 0 := sub_ne_zero.2 h1
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h6) (pow_ne_zero 2 h7)) h5)
    (pow_ne_zero 12 ha)

end QuantumRep
