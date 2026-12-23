import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.QuadrupleCorner

/-!
# The block at the branch of the square of `3311`

After a gauge the corner at the branch of the square of the graph `3311` is a matrix of size three
with the weights `p, q, q`, `p = q + 1` and `p ^ 2 + 1 = 2 q ^ 2`.  The unitarity relations leave a
curve of solutions.  If two turns of the difference of the two short branches through the matrix
vanish at the long branch, the solution is one of two, up to the exchanges of the short branches.

## Main results

* `SmallIndexSubfactors.ghj_block`: the classification.
-/

open scoped ComplexConjugate

namespace SmallIndexSubfactors

/-- Out to the columns and back to the rows through a matrix, with weights. -/
def ghjTurn (w : Fin 3 → ℂ) (M : Fin 3 → Fin 3 → ℂ) (x : Fin 3 → ℂ) (a : Fin 3) : ℂ :=
  ∑ b, w b * M a b * ∑ a', w a' * M a' b * x a'

/-- The value at the long branch of two turns of the difference of the short branches. -/
def ghjTwoTurns (w : Fin 3 → ℂ) (M : Fin 3 → Fin 3 → ℂ) : ℂ :=
  ghjTurn w M (ghjTurn w M ![0, 1, -1]) 0

/-- Two turns are of degree four in the matrix. -/
theorem ghjTwoTurns_smul (w : Fin 3 → ℂ) (M : Fin 3 → Fin 3 → ℂ) (s : ℂ) :
    ghjTwoTurns w (fun a b => s * M a b) = s ^ 4 * ghjTwoTurns w M := by
  simp only [ghjTwoTurns, ghjTurn, Fin.sum_univ_three]
  ring

/-- The conjugate of a number of absolute value one is its inverse. -/
private theorem self_mul_conj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj', hz]
  norm_num

/-- When the row and the column of the long branch have the same entries `B`, `C`, their sum
vanishes. -/
private theorem false_of_symmetric {A B C F G I J : ℂ} {p q : ℝ} (hq : 1 < q)
    (hA : ‖(p : ℂ) * A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hG : ‖G‖ = 1) (hs : B + C ≠ 0)
    (r₂ : 1 + (p : ℂ) * A + q * (B + C) = 0) (r₃ : 1 + (p : ℂ) * B + q * (F + G) = 0)
    (r₄ : 1 + (p : ℂ) * C + q * (I + J) = 0) (c₃ : 1 + (p : ℂ) * B + q * (F + I) = 0)
    (o₃ : (p : ℂ) + p * A * conj B + q * (B * conj F + C * conj G) = 0)
    (o₄ : (p : ℂ) + p * A * conj C + q * (B * conj I + C * conj J) = 0) : False := by
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  obtain rfl : G = I := mul_left_cancel₀ hqc (by linear_combination r₃ - c₃)
  have r₃' : 1 + (p : ℂ) * conj B + q * (conj F + conj G) = 0 := by
    simpa using congrArg conj r₃
  have r₄' : 1 + (p : ℂ) * conj C + q * (conj G + conj J) = 0 := by
    simpa using congrArg conj r₄
  have e₁ : (q : ℂ) * (C - B) * conj G = B - (p : ℂ) * A * conj B := by
    linear_combination o₃ - B * r₃' + (p : ℂ) * self_mul_conj hB
  have e₂ : (q : ℂ) * (B - C) * conj G = C - (p : ℂ) * A * conj C := by
    linear_combination o₄ - C * r₄' + (p : ℂ) * self_mul_conj hC
  have hBC : (p : ℂ) * A = B * C := by
    apply mul_left_cancel₀ hs
    linear_combination (B * C) * (e₁ + e₂) -
      (p : ℂ) * A * C * self_mul_conj hB - (p : ℂ) * A * B * self_mul_conj hC
  have h : (C - B) * ((q : ℂ) * conj G + 1) = 0 := by
    linear_combination e₁ - conj B * hBC - C * self_mul_conj hB
  rcases mul_eq_zero.1 h with h | h
  · have h2 : 1 + (p : ℂ) * A = -((2 * q : ℝ) : ℂ) * B := by
      push_cast
      linear_combination r₂ - (q : ℂ) * h
    have := norm_add_le 1 ((p : ℂ) * A)
    rw [h2, norm_mul, norm_neg, Complex.norm_real, hA, hB, norm_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at this
    linarith
  · have := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left h)
    simp [hG, abs_of_pos (show (0 : ℝ) < q by linarith)] at this
    linarith

/-- The two relations on the phases of the long branch leave two solutions. -/
private theorem sq_eq_of_phases {B E : ℂ} {p q : ℝ} (hq : 1 < q) (hp : p = q + 1)
    (hB : ‖B‖ = 1) (hE : ‖E‖ = 1)
    (hT : (p ^ 2 - 1) * (B.re * E.re) + (p ^ 2 + 1) * (B.im * E.im) = 0)
    (hflat : (B ^ 2 - 1) *
      (1 + (2 * p * q + p ^ 2 : ℂ) * (B ^ 2 + E ^ 2) + B ^ 2 * E ^ 2) = 0) :
    (B ^ 2 = 1 ∧ E ^ 2 = -1) ∨ (B ^ 2 = -1 ∧ E ^ 2 = 1) := by
  have nB : B.re * B.re + B.im * B.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hB, one_pow]
  have nE : E.re * E.re + E.im * E.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hE, one_pow]
  have hp1 : 0 < p ^ 2 - 1 := by nlinarith
  have real : ∀ {z : ℂ}, z.re * z.re + z.im * z.im = 1 → z.im = 0 → z ^ 2 = 1 := by
    intro z hz h0
    have : z.re * z.re = 1 := by rw [h0] at hz; linarith
    apply Complex.ext <;> simp [pow_two, h0, this]
  have imag : ∀ {z : ℂ}, z.re * z.re + z.im * z.im = 1 → z.re = 0 → z ^ 2 = -1 := by
    intro z hz h0
    have : z.im * z.im = 1 := by rw [h0] at hz; linarith
    apply Complex.ext <;> simp [pow_two, h0, this]
  rcases mul_eq_zero.1 hflat with h | h
  · have h1 : B.re * B.im = 0 := by
      have := congrArg Complex.im h
      simp [pow_two] at this
      linarith
    have h2 : B.re * B.re - B.im * B.im = 1 := by
      have := congrArg Complex.re h
      simp [pow_two] at this
      linarith
    have hb : B.im = 0 := mul_self_eq_zero.1 (by linarith)
    have hc : E.re = 0 := by
      rw [hb, zero_mul, mul_zero, add_zero] at hT
      exact (mul_eq_zero.1 ((mul_eq_zero.1 hT).resolve_left hp1.ne')).resolve_left
        fun h0 => by rw [h0, hb] at nB; linarith
    exact .inl ⟨real nB hb, imag nE hc⟩
  · have h' : conj B * conj E + B * E +
        (2 * p * q + p ^ 2 : ℂ) * (B * conj E + E * conj B) = 0 := by
      linear_combination conj B * conj E * h +
        (-(B * E) - (2 * p * q + p ^ 2 : ℂ) * B * conj E) * self_mul_conj hB +
        (-(B * E) * (B * conj B) - (2 * p * q + p ^ 2 : ℂ) * E * conj B) * self_mul_conj hE
    have h1 := congrArg Complex.re h'
    simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
      neg_mul, neg_neg, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.mul_im, zero_mul, add_zero, sub_neg_eq_add, Complex.add_im,
      Complex.zero_re] at h1
    have hs : B.re * E.re + B.im * E.im = 0 := by
      have h0 : (2 * p * q + 2 * p ^ 2) * (B.re * E.re + B.im * E.im) = 0 := by
        linear_combination h1 / 2 + hT
      exact (mul_eq_zero.1 h0).resolve_left (by nlinarith)
    have hac : B.re * E.re = 0 := by
      have : (-2 : ℝ) * (B.re * E.re) = 0 := by linear_combination hT - (p ^ 2 + 1) * hs
      linarith
    have hbd : B.im * E.im = 0 := by linarith
    rcases mul_eq_zero.1 hac with h0 | h0
    · have : E.im = 0 := (mul_eq_zero.1 hbd).resolve_left
        fun h2 => by rw [h0, h2] at nB; linarith
      exact .inr ⟨imag nB h0, real nE this⟩
    · have : B.im = 0 := (mul_eq_zero.1 hbd).resolve_right
        fun h2 => by rw [h0, h2] at nE; linarith
      exact .inl ⟨real nB this, imag nE h0⟩

/-- **The classification of the block.**  All rows and columns have the weighted sum `-1`, the
first row is orthogonal to the others after the correction `p`, and two turns of the difference
of the short branches vanish at the long one. -/
theorem ghj_block {A B C E F G H I J : ℂ} {p q : ℝ} (hq : 1 < q) (hp : p = q + 1)
    (hpq : p ^ 2 + 1 = 2 * q ^ 2) (hA : ‖(p : ℂ) * A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1)
    (hE : ‖E‖ = 1) (hF : ‖F‖ = 1) (hG : ‖G‖ = 1) (hH : ‖H‖ = 1) (hJ : ‖J‖ = 1)
    (r₂ : 1 + (p : ℂ) * A + q * (B + C) = 0) (r₃ : 1 + (p : ℂ) * E + q * (F + G) = 0)
    (r₄ : 1 + (p : ℂ) * H + q * (I + J) = 0) (c₂ : 1 + (p : ℂ) * A + q * (E + H) = 0)
    (c₃ : 1 + (p : ℂ) * B + q * (F + I) = 0) (c₄ : 1 + (p : ℂ) * C + q * (G + J) = 0)
    (o₃ : (p : ℂ) + p * A * conj E + q * (B * conj F + C * conj G) = 0)
    (o₄ : (p : ℂ) + p * A * conj H + q * (B * conj I + C * conj J) = 0)
    (hflat : ghjTwoTurns ![(p : ℂ), q, q] ![![A, B, C], ![E, F, G], ![H, I, J]] = 0) :
    (p : ℂ) * A = -1 ∧ C = -B ∧ H = -E ∧ 2 * q * F = -1 - p * E - p * B + E * B ∧
      2 * q * G = -1 - p * E + p * B - E * B ∧ 2 * q * I = -1 + p * E - p * B - E * B ∧
      2 * q * J = -1 + p * E + p * B + E * B ∧
      ((B ^ 2 = 1 ∧ E ^ 2 = -1) ∨ (B ^ 2 = -1 ∧ E ^ 2 = 1)) := by
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hs : B + C = 0 := by
    by_contra hs
    rcases eq_or_eq_swap_of_add_eq hB hC hE hH
        (mul_left_cancel₀ hqc (by linear_combination r₂ - c₂)) hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact false_of_symmetric hq hA hB hC hG hs r₂ r₃ r₄ c₃ o₃ o₄
    · exact false_of_symmetric hq hA hB hC hJ hs r₂ r₄ r₃ (by linear_combination c₃) o₄ o₃
  have hpA : (p : ℂ) * A = -1 := by linear_combination r₂ - (q : ℂ) * hs
  obtain rfl : C = -B := by linear_combination hs
  obtain rfl : H = -E := by
    apply mul_left_cancel₀ hqc
    linear_combination c₂ - hpA
  have o₃' : (p : ℂ) - E + q * conj B * (F - G) = 0 := by
    have h := congrArg conj o₃
    simp only [neg_mul, map_add, Complex.conj_ofReal, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, map_neg, map_zero] at h
    have hpA' : (p : ℂ) * conj A = -1 := by simpa using congrArg conj hpA
    linear_combination h - E * hpA'
  have o₄' : (p : ℂ) + E + q * conj B * (I - J) = 0 := by
    have h := congrArg conj o₄
    simp only [map_neg, mul_neg, neg_mul, map_add, Complex.conj_ofReal, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at h
    have hpA' : (p : ℂ) * conj A = -1 := by simpa using congrArg conj hpA
    linear_combination h + E * hpA'
  have dFG : (q : ℂ) * (F - G) = (E - p) * B := by
    linear_combination B * o₃' - (q : ℂ) * (F - G) * self_mul_conj hB
  have dIJ : (q : ℂ) * (I - J) = -(E + p) * B := by
    linear_combination B * o₄' - (q : ℂ) * (I - J) * self_mul_conj hB
  have eF : 2 * (q : ℂ) * F = -1 - p * E - p * B + E * B := by linear_combination r₃ + dFG
  have eG : 2 * (q : ℂ) * G = -1 - p * E + p * B - E * B := by linear_combination r₃ - dFG
  have eI : 2 * (q : ℂ) * I = -1 + p * E - p * B - E * B := by linear_combination r₄ + dIJ
  have eJ : 2 * (q : ℂ) * J = -1 + p * E + p * B + E * B := by linear_combination r₄ - dIJ
  refine ⟨hpA, rfl, rfl, eF, eG, eI, eJ, sq_eq_of_phases hq hp hB hE ?_ ?_⟩
  · have h : ‖2 * (q : ℂ) * F‖ ^ 2 = 4 * q ^ 2 := by
      rw [norm_mul, hF, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      simp
      ring
    rw [eF, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.sub_im,
      Complex.neg_im, Complex.one_im, neg_zero, Complex.mul_im, add_zero, zero_sub] at h
    have nB : B.re * B.re + B.im * B.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hB, one_pow]
    have nE : E.re * E.re + E.im * E.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hE, one_pow]
    linear_combination h / 2 - hpq -
      ((E.re * E.re + E.im * E.im + p ^ 2 - 2 * p * E.re) / 2) * nB -
      ((1 + p ^ 2 - 2 * p * B.re) / 2) * nE
  · have hE0 : E ≠ 0 := fun h => by simp [h] at hE
    have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    obtain rfl : A = -1 / p := by rw [eq_div_iff hpc]; linear_combination hpA
    obtain rfl : F = (-1 - p * E - p * B + E * B) / (2 * q) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hqc)]; linear_combination eF
    obtain rfl : G = (-1 - p * E + p * B - E * B) / (2 * q) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hqc)]; linear_combination eG
    obtain rfl : I = (-1 + p * E - p * B - E * B) / (2 * q) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hqc)]; linear_combination eI
    obtain rfl : J = (-1 + p * E + p * B + E * B) / (2 * q) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hqc)]; linear_combination eJ
    simp only [ghjTwoTurns, ghjTurn, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hflat
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hqc) hE0)
    rw [mul_zero]
    field_simp at hflat ⊢
    linear_combination hflat / 8

end SmallIndexSubfactors
