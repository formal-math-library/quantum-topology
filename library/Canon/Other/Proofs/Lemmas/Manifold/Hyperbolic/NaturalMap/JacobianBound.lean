import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Linarith

/-!
# The determinant inequality of Besson, Courtois and Gallot in dimension three

If `H` is positive semidefinite of trace one with `1 - H` positive definite, and the bilinear
form of `(1 - H) * D` is bounded by `√(4/3)` times the Euclidean norm and the norm of `H`, then
`|det D| ≤ 1`, with equality only for `H = 1/3` and `D` orthogonal. In an eigenbasis of `H` the
hypothesis bounds the rows, Hadamard's inequality bounds the determinant, and what is left is
an inequality between the elementary symmetric functions of the three eigenvalues.

## Main results

* `Canon.UpperHalfSpace3.abs_det_le_one`
-/

noncomputable section

open Matrix

namespace Canon.UpperHalfSpace3

/-- The square of the dot product of two vectors in space is at most the product of their
squared lengths. -/
private theorem sq_dotProduct_le (u c : Fin 3 → ℝ) : (u ⬝ᵥ c) ^ 2 ≤ (u ⬝ᵥ u) * (c ⬝ᵥ c) := by
  have h := cross_dot_cross u c u c
  have h0 : 0 ≤ u ⨯₃ c ⬝ᵥ u ⨯₃ c :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((u ⨯₃ c) i)
  rw [dotProduct_comm c u] at h
  nlinarith

/-- Hadamard's inequality for a triple product, keeping the angle between the last two factors. -/
private theorem sq_triple_le (u v w : Fin 3 → ℝ) :
    (u ⬝ᵥ v ⨯₃ w) ^ 2 ≤ (u ⬝ᵥ u) * ((v ⬝ᵥ v) * (w ⬝ᵥ w) - (v ⬝ᵥ w) ^ 2) := by
  have h := sq_dotProduct_le u (v ⨯₃ w)
  rwa [cross_dot_cross, dotProduct_comm w v, ← pow_two] at h

/-- Three vectors of length at most one that span a parallelepiped of volume one: the first has
length one and the other two are orthogonal. -/
private theorem triple_eq_one (u v w : Fin 3 → ℝ) (hu : u ⬝ᵥ u ≤ 1) (hv : v ⬝ᵥ v ≤ 1)
    (hw : w ⬝ᵥ w ≤ 1) (h : (u ⬝ᵥ v ⨯₃ w) ^ 2 = 1) : u ⬝ᵥ u = 1 ∧ v ⬝ᵥ w = 0 := by
  have hle := sq_triple_le u v w
  have hu0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  have hv0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hvw : (v ⬝ᵥ v) * (w ⬝ᵥ w) ≤ 1 :=
    mul_le_one₀ hv (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)) hw
  rw [h] at hle
  have h1 : 1 ≤ u ⬝ᵥ u := by nlinarith [sq_nonneg (v ⬝ᵥ w)]
  have huu : u ⬝ᵥ u = 1 := le_antisymm hu h1
  rw [huu, one_mul] at hle
  exact ⟨huu, pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm (by linarith) (sq_nonneg _))⟩

/-- The square of a determinant is at most the product of the squared lengths of the rows. -/
private theorem sq_det_le (M : Matrix (Fin 3) (Fin 3) ℝ) : M.det ^ 2 ≤ ∏ i, M i ⬝ᵥ M i := by
  have e : M = ![M 0, M 1, M 2] := by
    ext i j
    fin_cases i <;> rfl
  have h := sq_triple_le (M 0) (M 1) (M 2)
  rw [triple_product_eq_det, ← e] at h
  rw [Fin.prod_univ_three, mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (M 1 ⬝ᵥ M 2)]) ?_)
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (M 0 i)

/-- A matrix whose rows have length at most one and whose determinant has absolute value one is
orthogonal. -/
private theorem mul_transpose_eq_one (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hrow : ∀ i, M i ⬝ᵥ M i ≤ 1) (h : M.det ^ 2 = 1) : M * Mᵀ = 1 := by
  have e : M = ![M 0, M 1, M 2] := by
    ext i j
    fin_cases i <;> rfl
  have h₀ : (M 0 ⬝ᵥ M 1 ⨯₃ M 2) ^ 2 = 1 := by
    rw [triple_product_eq_det, ← e, h]
  obtain ⟨a0, a12⟩ := triple_eq_one _ _ _ (hrow 0) (hrow 1) (hrow 2) h₀
  rw [triple_product_permutation] at h₀
  obtain ⟨a1, a20⟩ := triple_eq_one _ _ _ (hrow 1) (hrow 2) (hrow 0) h₀
  rw [triple_product_permutation] at h₀
  obtain ⟨a2, a01⟩ := triple_eq_one _ _ _ (hrow 2) (hrow 0) (hrow 1) h₀
  ext i j
  change M i ⬝ᵥ M j = _
  fin_cases i <;> fin_cases j <;>
    simp [a0, a1, a2, a01, a12, a20, dotProduct_comm (M 1) (M 0), dotProduct_comm (M 2) (M 1),
      dotProduct_comm (M 0) (M 2)]

/-- For non-negative numbers of sum one, `64 / 27` times their product is at most the square of
the product of their complements, with equality only at `1/3` where the product is not zero. -/
private theorem symmetric_inequality {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) :
    64 / 27 * (a * b * c) ≤ ((1 - a) * (1 - b) * (1 - c)) ^ 2 ∧
      (64 / 27 * (a * b * c) = ((1 - a) * (1 - b) * (1 - c)) ^ 2 → a * b * c ≠ 0 →
        a = 1 / 3 ∧ b = 1 / 3 ∧ c = 1 / 3) := by
  set p := a * b * c with hp
  set q := a * b + b * c + c * a with hq
  obtain rfl : c = 1 - a - b := by linarith
  have hprod : (1 - a) * (1 - b) * (1 - (1 - a - b)) = q - p := by rw [hp, hq]; ring
  have hp0 : 0 ≤ p := by positivity
  have h9 : 9 * p ≤ q := by
    rw [hp, hq]
    nlinarith [mul_nonneg ha (sq_nonneg (b - (1 - a - b))),
      mul_nonneg hb (sq_nonneg (a - (1 - a - b))), mul_nonneg hc (sq_nonneg (a - b))]
  have hsq : q ^ 2 - 3 * p = ((a * b - b * (1 - a - b)) ^ 2 +
      (b * (1 - a - b) - (1 - a - b) * a) ^ 2 + ((1 - a - b) * a - a * b) ^ 2) / 2 := by
    rw [hp, hq]; ring
  have h8 : (8 / 9 * q) ^ 2 ≤ (q - p) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [hprod]
  refine ⟨?_, fun he hne ↦ ?_⟩
  · nlinarith [sq_nonneg (a * b - b * (1 - a - b)),
      sq_nonneg (b * (1 - a - b) - (1 - a - b) * a), sq_nonneg ((1 - a - b) * a - a * b)]
  · obtain ⟨⟨hane, hbne⟩, hcne⟩ : (a ≠ 0 ∧ b ≠ 0) ∧ 1 - a - b ≠ 0 := by
      simpa [hp] using hne
    have h1 : a * b - b * (1 - a - b) = 0 := by
      nlinarith [sq_nonneg (b * (1 - a - b) - (1 - a - b) * a),
        sq_nonneg ((1 - a - b) * a - a * b)]
    have h2 : b * (1 - a - b) - (1 - a - b) * a = 0 := by
      nlinarith [sq_nonneg (a * b - b * (1 - a - b)),
        sq_nonneg ((1 - a - b) * a - a * b)]
    have e1 : a - (1 - a - b) = 0 :=
      (mul_eq_zero.1 (show b * (a - (1 - a - b)) = 0 by linarith)).resolve_left hbne
    have e2 : b - a = 0 :=
      (mul_eq_zero.1 (show (1 - a - b) * (b - a) = 0 by linarith)).resolve_left hcne
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The determinant inequality behind the Jacobian bound of the natural map in dimension three:
a positive semidefinite `H` of trace one with `1 - H` positive definite and a matrix `D` with
`((1 - H) D a · w)² ≤ 4/3 (a · a) (w · H w)` have `|det D| ≤ 1`, with equality only if `H = 1/3`
and `D` is orthogonal. -/
theorem abs_det_le_one {H D : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.PosSemidef) (htr : H.trace = 1)
    (hlt : (1 - H).PosDef)
    (hb : ∀ a w : Fin 3 → ℝ, (((1 - H) * D) *ᵥ a ⬝ᵥ w) ^ 2 ≤ 4 / 3 * (a ⬝ᵥ a) * (w ⬝ᵥ H *ᵥ w)) :
    |D.det| ≤ 1 ∧ (|D.det| = 1 → H = (3 : ℝ)⁻¹ • 1 ∧ Dᵀ * D = 1) := by
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.1.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
    with hU
  set h := hH.1.eigenvalues with hh
  have hUU : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hH.1.eigenvectorUnitary
  have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hUU
  have hHd : H = U * diagonal h * Uᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    conv_lhs => rw [hH.1.spectral_theorem]
    rfl
  have hh0 : ∀ i, 0 ≤ h i := hH.eigenvalues_nonneg
  have hsum : h 0 + h 1 + h 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact hH.1.trace_eq_sum_eigenvalues.symm.trans htr
  have h1H : 1 - H = U * diagonal (fun i ↦ 1 - h i) * Uᵀ := by
    rw [show (diagonal fun i ↦ 1 - h i) = 1 - diagonal h by
      rw [← diagonal_one, diagonal_sub], Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU',
      ← hHd]
  set E := Uᵀ * D with hE
  -- the rows of `E`
  have hrow : ∀ i, (1 - h i) ^ 2 * (E i ⬝ᵥ E i) ≤ 4 / 3 * h i := by
    intro i
    have hw : (fun j ↦ U j i) ⬝ᵥ H *ᵥ (fun j ↦ U j i) = h i := by
      have : (Uᵀ * H * U) i i = h i := by
        rw [hHd, show Uᵀ * (U * diagonal h * Uᵀ) * U = (Uᵀ * U) * diagonal h * (Uᵀ * U) by
          simp only [Matrix.mul_assoc], hUU, Matrix.one_mul, Matrix.mul_one, diagonal_apply_eq]
      rw [← this, Matrix.mul_assoc]
      rfl
    have hlin : ∀ a, ((1 - H) * D) *ᵥ a ⬝ᵥ (fun j ↦ U j i) = (1 - h i) * (E i ⬝ᵥ a) := by
      intro a
      rw [dotProduct_comm, show (fun j ↦ U j i) ⬝ᵥ ((1 - H) * D) *ᵥ a =
        (Uᵀ *ᵥ (((1 - H) * D) *ᵥ a)) i from rfl, mulVec_mulVec,
        show Uᵀ * ((1 - H) * D) = diagonal (fun i ↦ 1 - h i) * E by
          rw [h1H, hE]
          simp only [← Matrix.mul_assoc]
          rw [hUU, Matrix.one_mul], ← mulVec_mulVec, mulVec_diagonal]
      rfl
    have h2 := hb (E i) (fun j ↦ U j i)
    rw [hw, hlin] at h2
    have hnn : (0 : ℝ) ≤ E i ⬝ᵥ E i := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (E i j)
    rcases hnn.eq_or_lt' with h0 | h0
    · rw [h0, mul_zero]
      linarith [hh0 i]
    · exact le_of_mul_le_mul_right (by linarith) h0
  -- determinants
  have hdetE : |E.det| = |D.det| := by
    have hdU : U.det * U.det = 1 := by
      have := congrArg det hUU
      rwa [det_mul, det_transpose, det_one] at this
    rcases mul_self_eq_one_iff.1 hdU with hu | hu <;> simp [hE, hu]
  have hpos : 0 < (1 - h 0) * (1 - h 1) * (1 - h 2) := by
    have hd : (1 - H).det = ∏ i, (1 - h i) := by
      rw [h1H, det_mul, det_mul, det_diagonal, mul_right_comm, ← det_mul, hUU', det_one, one_mul]
    rw [← Fin.prod_univ_three (fun i ↦ 1 - h i), ← hd]
    exact hlt.det_pos
  have hdet : D.det ^ 2 * ((1 - h 0) * (1 - h 1) * (1 - h 2)) ^ 2 ≤
      64 / 27 * (h 0 * h 1 * h 2) := by
    have hp : ∏ i, (1 - h i) ^ 2 * (E i ⬝ᵥ E i) ≤ ∏ i, 4 / 3 * h i :=
      Finset.prod_le_prod (fun i _ ↦ mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (E i j))) fun i _ ↦ hrow i
    rw [Finset.prod_mul_distrib] at hp
    have hmul := mul_le_mul_of_nonneg_left (sq_det_le E)
      (Finset.prod_nonneg fun i _ ↦ sq_nonneg (1 - h i) : (0 : ℝ) ≤ ∏ i, (1 - h i) ^ 2)
    rw [← sq_abs D.det, ← hdetE, sq_abs]
    calc _ = (∏ i, (1 - h i) ^ 2) * E.det ^ 2 := by rw [Fin.prod_univ_three]; ring
      _ ≤ ∏ i, 4 / 3 * h i := hmul.trans hp
      _ = _ := by rw [Fin.prod_univ_three]; ring
  obtain ⟨hineq, heq⟩ := symmetric_inequality (hh0 0) (hh0 1) (hh0 2) hsum
  have hD : D.det ^ 2 ≤ 1 :=
    le_of_mul_le_mul_right (by linarith) (pow_pos hpos 2)
  refine ⟨abs_le_one_iff_mul_self_le_one.2 (by rwa [← pow_two]), fun hD1 ↦ ?_⟩
  have hD2 : D.det ^ 2 = 1 := by rw [← sq_abs, hD1, one_pow]
  rw [hD2, one_mul] at hdet
  have h3 : ∀ i, h i = 1 / 3 := by
    obtain ⟨e0, e1, e2⟩ := heq (le_antisymm hineq hdet) fun h0 ↦ by
      rw [h0, mul_zero] at hdet
      exact (pow_pos hpos 2).not_ge hdet
    intro i
    fin_cases i <;> assumption
  have hE1 : E * Eᵀ = 1 := by
    refine mul_transpose_eq_one E (fun i ↦ ?_) (by rw [← sq_abs, hdetE, sq_abs, hD2])
    have := hrow i
    rw [h3 i] at this
    linarith
  refine ⟨?_, ?_⟩
  · rw [hHd, show h = fun _ ↦ (3 : ℝ)⁻¹ by ext i; rw [h3 i, one_div],
      ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
  · rw [← mul_eq_one_comm.1 hE1, hE, transpose_mul, transpose_transpose]
    rw [Matrix.mul_assoc Dᵀ, ← Matrix.mul_assoc U, hUU', Matrix.one_mul]

end Canon.UpperHalfSpace3

end
