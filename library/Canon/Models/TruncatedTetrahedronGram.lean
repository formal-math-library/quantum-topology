import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section

open Complex

namespace TruncatedTetrahedronGram

/-- The Gram matrix `(-cos αᵢⱼ)` of four planes, `1` on the diagonal, in the library's `angles`
order (`α₀ = α₀₁, α₁ = α₀₂, α₂ = α₁₂, α₃ = α₂₃, α₄ = α₁₃, α₅ = α₀₃`).
No source consulted prints a Gram matrix of a tetrahedron. Of that order Costantino (p. 5)
prints only that `αᵢ` and `αᵢ₊₃` are opposite, and the triples of `Δ̂(T)`; the rest of the
order is the library's own choice. -/
def gram4 {R : Type*} [CommRing R] (c : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, -c 0, -c 1, -c 5; -c 0, 1, -c 2, -c 4; -c 1, -c 2, 1, -c 3; -c 5, -c 4, -c 3, 1]

/-- The Gram determinant `1 - x² - y² - w² - 2xyw` of three planes through a vertex. -/
def gram3 {R : Type*} [CommRing R] (x y w : R) : R := 1 - x ^ 2 - y ^ 2 - w ^ 2 - 2 * x * y * w

/-- The three angles at the vertex `v_t = ∩_{i ≠ t} Hᵢ`, as indices into the `angles` order:
`v₀ ↦ (3, 4, 2)`, `v₁ ↦ (3, 1, 5)`, `v₂ ↦ (0, 4, 5)`, `v₃ ↦ (0, 1, 2)` (the triples of `Δ̂`).
The four triples are printed, as sets, in `Δ̂(T)` (Costantino, p. 5); the table, its order and the
attribution of a triple to the vertex `v_t` are ours. -/
def vertexTriple : Fin 4 → Fin 6 × Fin 6 × Fin 6 :=
  ![(3, 4, 2), (3, 1, 5), (0, 4, 5), (0, 1, 2)]

/-- The determinant of `gram4 c`, expanded. -/
theorem gram4_det {R : Type*} [CommRing R] (c : Fin 6 → R) : (gram4 c).det =
    1 - c 0 ^ 2 - c 1 ^ 2 - c 2 ^ 2 - c 3 ^ 2 - c 4 ^ 2 - c 5 ^ 2
      + c 0 ^ 2 * c 3 ^ 2 + c 1 ^ 2 * c 4 ^ 2 + c 2 ^ 2 * c 5 ^ 2
      - 2 * (c 0 * c 1 * c 2 + c 0 * c 4 * c 5 + c 1 * c 3 * c 5 + c 2 * c 3 * c 4)
      - 2 * (c 0 * c 1 * c 3 * c 4 + c 0 * c 2 * c 3 * c 5 + c 1 * c 2 * c 4 * c 5) := by
  rw [Matrix.det_succ_row_zero]
  simp only [gram4, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.of_apply, Matrix.cons_val, Fin.isValue, Fin.succAbove, Fin.lt_def, Fin.castSucc,
    Fin.castAdd, Fin.castLE, Fin.succ, Fin.coe_ofNat_eq_mod]
  norm_num
  ring

/-- The algebraic core of `|D|² - 4S² = -4 det G`: with `cos αₖ = (aₖ + aₖ⁻¹)/2`,
`sin αₖ = (aₖ - aₖ⁻¹)/2i` and `conj D = D(a⁻¹)`. -/
theorem h4_core (a : Fin 6 → ℂ) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h3 : a 3 ≠ 0)
    (h4 : a 4 ≠ 0) (h5 : a 5 ≠ 0) :
    (a 0 * a 3 + a 1 * a 4 + a 2 * a 5 + a 0 * a 1 * a 5 + a 0 * a 2 * a 4 +
        a 1 * a 2 * a 3 + a 3 * a 4 * a 5 + a 0 * a 1 * a 2 * a 3 * a 4 * a 5) *
      ((a 0)⁻¹ * (a 3)⁻¹ + (a 1)⁻¹ * (a 4)⁻¹ + (a 2)⁻¹ * (a 5)⁻¹ +
        (a 0)⁻¹ * (a 1)⁻¹ * (a 5)⁻¹ + (a 0)⁻¹ * (a 2)⁻¹ * (a 4)⁻¹ +
        (a 1)⁻¹ * (a 2)⁻¹ * (a 3)⁻¹ + (a 3)⁻¹ * (a 4)⁻¹ * (a 5)⁻¹ +
        (a 0)⁻¹ * (a 1)⁻¹ * (a 2)⁻¹ * (a 3)⁻¹ * (a 4)⁻¹ * (a 5)⁻¹) -
      4 * ((a 0 - (a 0)⁻¹) / (2 * I) * ((a 3 - (a 3)⁻¹) / (2 * I)) +
        (a 1 - (a 1)⁻¹) / (2 * I) * ((a 4 - (a 4)⁻¹) / (2 * I)) +
        (a 2 - (a 2)⁻¹) / (2 * I) * ((a 5 - (a 5)⁻¹) / (2 * I))) ^ 2 =
      -4 * (gram4 (fun k => (a k + (a k)⁻¹) / 2)).det := by
  rw [gram4_det]
  field_simp
  ring_nf
  simp only [I_pow_four]
  ring

/-- A vertex Gram determinant factors: at `(X + X⁻¹)/2, (Y + Y⁻¹)/2, (W + W⁻¹)/2` it is
`-¼ (XYW)⁻² (1 + XYW)(X + YW)(Y + XW)(W + XY)`. -/
theorem gram3_factor (X Y W : ℂ) (hX : X ≠ 0) (hY : Y ≠ 0) (hW : W ≠ 0) :
    gram3 ((X + X⁻¹) / 2) ((Y + Y⁻¹) / 2) ((W + W⁻¹) / 2) =
      -(1 / 4) * ((X * Y * W)⁻¹) ^ 2 *
        ((1 + X * Y * W) * (X + Y * W) * (Y + X * W) * (W + X * Y)) := by
  simp only [gram3]
  field_simp
  ring

/-- A nonzero vertex Gram determinant has four nonzero factors. -/
theorem factors_ne_zero_of_gram3 {X Y W : ℂ} (hX : X ≠ 0) (hY : Y ≠ 0) (hW : W ≠ 0)
    (h : gram3 ((X + X⁻¹) / 2) ((Y + Y⁻¹) / 2) ((W + W⁻¹) / 2) ≠ 0) :
    1 + X * Y * W ≠ 0 ∧ X + Y * W ≠ 0 ∧ Y + X * W ≠ 0 ∧ W + X * Y ≠ 0 := by
  rw [gram3_factor X Y W hX hY hW] at h
  have h' := right_ne_zero_of_mul h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> apply h' <;> rw [h0] <;> ring

/-- `gram3` commutes with the cast `ℝ → ℂ`. -/
theorem ofReal_gram3 (x y w : ℝ) : ((gram3 x y w : ℝ) : ℂ) = gram3 (x : ℂ) (y : ℂ) (w : ℂ) := by
  simp only [gram3]
  push_cast
  ring

/-- `det (B η Bᵀ) = -(det B)²` for `η = diag(1, -1, -1, -1)`: the engine of the negativity of the
Gram determinants of independent vectors of `ℝ^{1,3}`. -/
theorem lorentzGram (B : Matrix (Fin 4) (Fin 4) ℝ) :
    (B * Matrix.diagonal ![1, -1, -1, -1] * B.transpose).det = -(B.det ^ 2) := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Fin.prod_univ_four]
  change B.det * (1 * -1 * -1 * -1) * B.det = -(B.det ^ 2)
  ring

/-- If `z p = 1` and `1 + z q = 0` with `z ≠ 0`, then `p + q = 0`. -/
theorem add_eq_zero_of_mul {z p q : ℂ} (hz : z ≠ 0) (hp : z * p = 1) (hq : 1 + z * q = 0) :
    p + q = 0 := by
  have h : z * (p + q) = 0 := by linear_combination hp + hq
  exact (mul_eq_zero.1 h).resolve_left hz

/-- If `∏(1 - z pⱼ) = ∏(1 + z qₖ)`, `z ≠ 0`, and no `pⱼ + qₖ` vanishes, then no `z pⱼ` is `1`
and no `z qₖ` is `-1`: a zero factor on one side forces one on the other. -/
theorem ne_of_root_of_pairs {z p0 p1 p2 p3 q0 q1 q2 q3 : ℂ} (hz : z ≠ 0)
    (hp : (1 - z * p0) * (1 - z * p1) * (1 - z * p2) * (1 - z * p3) =
      (1 + z * q0) * (1 + z * q1) * (1 + z * q2) * (1 + z * q3))
    (hpq : ∀ p ∈ [p0, p1, p2, p3], ∀ q ∈ [q0, q1, q2, q3], p + q ≠ 0) :
    (∀ p ∈ [p0, p1, p2, p3], z * p ≠ 1) ∧ (∀ q ∈ [q0, q1, q2, q3], z * q ≠ -1) := by
  have hL : (1 - z * p0) * (1 - z * p1) * (1 - z * p2) * (1 - z * p3) = 0 ↔
      ∃ p ∈ [p0, p1, p2, p3], 1 - z * p = 0 := by
    simp only [mul_eq_zero, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left]
    tauto
  have hR : (1 + z * q0) * (1 + z * q1) * (1 + z * q2) * (1 + z * q3) = 0 ↔
      ∃ q ∈ [q0, q1, q2, q3], 1 + z * q = 0 := by
    simp only [mul_eq_zero, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left]
    tauto
  refine ⟨fun p hp0 h1 => ?_, fun q hq0 h1 => ?_⟩
  · have hz0 : (1 - z * p0) * (1 - z * p1) * (1 - z * p2) * (1 - z * p3) = 0 :=
      hL.2 ⟨p, hp0, by rw [h1, sub_self]⟩
    obtain ⟨q, hq, hq1⟩ := hR.1 (hp ▸ hz0)
    exact hpq p hp0 q hq (add_eq_zero_of_mul hz h1 hq1)
  · have hz0 : (1 + z * q0) * (1 + z * q1) * (1 + z * q2) * (1 + z * q3) = 0 :=
      hR.2 ⟨q, hq0, by rw [h1]; ring⟩
    obtain ⟨p, hp1, hp2⟩ := hL.1 (hp.symm ▸ hz0)
    exact hpq p hp1 q hq0 (add_eq_zero_of_mul hz (by linear_combination -hp2)
      (by linear_combination h1))

end TruncatedTetrahedronGram
