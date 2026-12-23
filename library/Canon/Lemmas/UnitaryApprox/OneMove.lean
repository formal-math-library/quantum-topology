import Canon.Lemmas.UnitaryApprox.Base
import Canon.Lemmas.UnitaryApprox.Trace

/-!
# One move of the greedy descent towards a special unitary matrix

Let `B c` be skew-Hermitian traceless complex matrices (the directions) of Frobenius norm at most
`b`, and suppose that they form a frame with constant `κ`: every skew-Hermitian traceless matrix
`S` has real inner product at least `κ` times its Frobenius norm with some `B c`. Let `Δ` be a
unitary matrix, at Frobenius distance `D` from the identity, for which the trace of `Δ - 1` is at
most `C * D ^ 2` in norm (as holds for special unitary matrices), and let `g c` be matrices with
`g c - 1` within `η * u` of `u • B c`, where `η ≤ κ / 8`. If `2 * b ^ 2 * u ≤ κ * D` and
`(1 + 2 * C) * D ≤ 1`, then some `g c` is nearer to `Δ` than the identity is, by at least
`κ * u / 8` (`exists_sqrt_sum_normSq_sub_le_of_frame`; in the Frobenius norm of Mathlib,
`exists_norm_sub_le_of_frame`). For the frame of `Canon.Lemmas.UnitaryApprox.Frame` and a special
unitary matrix `Δ` of size `n ≥ 2` the constants are `κ = 1 / n`, `b ^ 2 = 2` and
`C = n ^ 2 * (1 + 2 * n) ^ n` (`exists_sqrt_sum_normSq_sub_frame_le`).

For the proof write `X = Δ - 1`. Unitarity gives `X + Xᴴ = -(Xᴴ * X)`, so the Hermitian part of
`X` is of second order in `D`; so is the scalar part of its skew-Hermitian part, by the bound on
the trace. The remaining skew-Hermitian traceless part `S₀` has norm at least `D / 2`, and the
Hermitian and the scalar part are orthogonal to every direction. A direction `B c` with inner
product at least `κ * D / 2` with `X` then gives
`‖X - u • B c‖ ^ 2 ≤ D ^ 2 - κ * u * D + u ^ 2 * b ^ 2 ≤ (D - κ * u / 4) ^ 2`.

The real inner product of two matrices is written as the explicit sum
`∑ i, ∑ j, (X i j * conj (B i j)).re`.
-/

namespace UnitaryApprox

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The real inner product `∑ i, ∑ j, re (X i j * conj (B i j))` of two complex matrices is the
real part of the trace of `X * Bᴴ`. -/
theorem sum_re_mul_conj_eq_re_trace (X B : Matrix n n ℂ) :
    ∑ i, ∑ j, (X i j * (starRingEnd ℂ) (B i j)).re = ((X * Bᴴ).trace).re := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rfl

omit [DecidableEq n] in
/-- The real inner product of two matrices is also the real part of the trace of `Xᴴ * B`. -/
theorem sum_re_mul_conj_eq_re_trace_conjTranspose_mul (X B : Matrix n n ℂ) :
    ∑ i, ∑ j, (X i j * (starRingEnd ℂ) (B i j)).re = ((Xᴴ * B).trace).re := by
  rw [sum_re_mul_conj_eq_re_trace, ← Complex.conj_re ((Xᴴ * B).trace), starRingEnd_apply,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm]

omit [DecidableEq n] in
/-- The squared Frobenius distance of two complex matrices, expanded by the real inner
product. -/
theorem sum_normSq_sub_eq (X Y : Matrix n n ℂ) :
    ∑ i, ∑ j, Complex.normSq ((X - Y) i j) =
      ∑ i, ∑ j, Complex.normSq (X i j) - 2 * ∑ i, ∑ j, (X i j * (starRingEnd ℂ) (Y i j)).re +
        ∑ i, ∑ j, Complex.normSq (Y i j) := by
  simp only [Matrix.sub_apply, Complex.normSq_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  ring

omit [DecidableEq n] in
/-- A Hermitian matrix is orthogonal to a skew-Hermitian matrix for the real inner product. -/
theorem sum_re_mul_conj_eq_zero_of_hermitian_of_skew {H B : Matrix n n ℂ} (hH : Hᴴ = H)
    (hB : Bᴴ = -B) : ∑ i, ∑ j, (H i j * (starRingEnd ℂ) (B i j)).re = 0 := by
  rw [sum_re_mul_conj_eq_re_trace, hB]
  have h1 : ((H * -B).trace).re = ((starRingEnd ℂ) ((H * -B).trace)).re := by
    rw [Complex.conj_re]
  have h2 : (starRingEnd ℂ) ((H * -B).trace) = -(H * -B).trace := by
    rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_neg, hB, hH, neg_neg, Matrix.trace_mul_comm, Matrix.mul_neg,
      Matrix.trace_neg, neg_neg]
  rw [h2, Complex.neg_re] at h1
  linarith

/-- A scalar matrix is orthogonal to a traceless matrix for the real inner product. -/
theorem sum_re_smul_one_mul_conj_eq_zero (z : ℂ) {B : Matrix n n ℂ} (hB : B.trace = 0) :
    ∑ i, ∑ j, ((z • (1 : Matrix n n ℂ)) i j * (starRingEnd ℂ) (B i j)).re = 0 := by
  rw [sum_re_mul_conj_eq_re_trace, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_conjTranspose, hB]
  simp

/-- The sum of `Complex.normSq` over the entries of a scalar matrix. -/
theorem sum_normSq_smul_one (z : ℂ) :
    ∑ i, ∑ j, Complex.normSq ((z • (1 : Matrix n n ℂ)) i j) =
      Fintype.card n * Complex.normSq z := by
  have h : ∀ i j : n, Complex.normSq ((z • (1 : Matrix n n ℂ)) i j) =
      if i = j then Complex.normSq z else 0 := by
    intro i j
    by_cases hij : i = j <;> simp [hij]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- **One move of the greedy descent**, in the Frobenius norm of Mathlib: if the directions `B c`
form a frame with constant `κ` and `g c - 1` is within `η * u` of `u • B c`, then some `g c` is
nearer to the unitary matrix `Δ` than the identity is, by at least `κ * u / 8`, as long as
`2 * b ^ 2 * u ≤ κ * ‖Δ - 1‖` and `(1 + 2 * C) * ‖Δ - 1‖ ≤ 1`. -/
theorem exists_norm_sub_le_of_frame {I : Type*} (B g : I → Matrix n n ℂ) {Δ : Matrix n n ℂ}
    {κ b C u η : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hBskew : ∀ c, (B c)ᴴ = -B c) (hBtr : ∀ c, (B c).trace = 0) (hBnorm : ∀ c, ‖B c‖ ≤ b)
    (hframe : ∀ S : Matrix n n ℂ, Sᴴ = -S → S.trace = 0 →
      ∃ c, κ * ‖S‖ ≤ ∑ i, ∑ j, (S i j * (starRingEnd ℂ) (B c i j)).re)
    (hΔ : Δ ∈ Matrix.unitaryGroup n ℂ) (htr : ‖(Δ - 1).trace‖ ≤ C * ‖Δ - 1‖ ^ 2)
    (hg : ∀ c, ‖g c - 1 - (u : ℂ) • B c‖ ≤ η * u) (hη : η ≤ κ / 8)
    (hlow : 2 * b ^ 2 * u ≤ κ * ‖Δ - 1‖) (hup : (1 + 2 * C) * ‖Δ - 1‖ ≤ 1) :
    ∃ c, ‖Δ - g c‖ ≤ ‖Δ - 1‖ - κ * u / 8 := by
  set X : Matrix n n ℂ := Δ - 1 with hX
  clear_value X
  set D : ℝ := ‖X‖ with hD
  clear_value D
  have hD0 : 0 < D := by
    by_contra h
    have : D = 0 := le_antisymm (not_lt.1 h) (hD ▸ norm_nonneg X)
    rw [this, mul_zero] at hlow
    nlinarith [sq_pos_of_pos hb]
  have hκ : 0 < κ := by
    by_contra h
    have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hD0.le
    have h2 := mul_pos (sq_pos_of_pos hb) hu
    linarith
  -- the index type is nonempty
  have hn : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : X = 0 := Subsingleton.elim _ _
    rw [hD, this, norm_zero] at hD0
    exact lt_irrefl _ hD0
  have hcard : (Fintype.card n : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  -- unitarity
  have hXX : X + Xᴴ = -(Xᴴ * X) := by
    have h1 : star Δ * Δ = 1 := Matrix.mem_unitaryGroup_iff'.1 hΔ
    have h2 : Δ = 1 + X := by rw [hX]; abel
    rw [h2, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
      at h1
    have h3 : (1 + Xᴴ) * (1 + X) = 1 + ((X + Xᴴ) + Xᴴ * X) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
    rw [h3] at h1
    exact eq_neg_of_add_eq_zero_left (by simpa using h1)
  obtain ⟨H, hH⟩ : ∃ H : Matrix n n ℂ, H = (2⁻¹ : ℂ) • (X + Xᴴ) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Matrix n n ℂ, S = (2⁻¹ : ℂ) • (X - Xᴴ) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = S.trace / Fintype.card n := ⟨_, rfl⟩
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Matrix n n ℂ, S₀ = S - z • 1 := ⟨_, rfl⟩
  have hdecomp : X = H + S₀ + z • 1 := by
    rw [hS₀, hH, hS, add_assoc, sub_add_cancel, ← smul_add]
    have : X + Xᴴ + (X - Xᴴ) = (2 : ℂ) • X := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  have hHherm : Hᴴ = H := by
    rw [hH, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm Xᴴ X]
    simp
  have hSskew : Sᴴ = -S := by
    rw [hS, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, ← smul_neg, neg_sub]
    simp
  have htrS : star S.trace = -S.trace := by
    rw [← Matrix.trace_conjTranspose, hSskew, Matrix.trace_neg]
  have hzstar : star z = -z := by
    rw [hz, star_div₀, htrS, neg_div]; simp
  have hS₀skew : S₀ᴴ = -S₀ := by
    rw [hS₀, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hSskew, hzstar, neg_smul]
    abel
  have hS₀tr : S₀.trace = 0 := by
    rw [hS₀, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hz, smul_eq_mul,
      div_mul_cancel₀ _ hcard, sub_self]
  have h2inv : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
  -- the Hermitian part is of second order
  have hHnorm : ‖H‖ ≤ D ^ 2 / 2 := by
    rw [hH, hXX, smul_neg, norm_neg, norm_smul, h2inv]
    have := Matrix.frobenius_norm_mul Xᴴ X
    rw [Matrix.frobenius_norm_conjTranspose] at this
    nlinarith [norm_nonneg (Xᴴ * X)]
  -- the scalar part is of second order
  have hznorm : ‖z • (1 : Matrix n n ℂ)‖ ≤ C * D ^ 2 := by
    have h1 : ‖z • (1 : Matrix n n ℂ)‖ ^ 2 = Fintype.card n * Complex.normSq z := by
      rw [frobenius_norm_sq, sum_normSq_smul_one]
    have h2 : ‖S.trace‖ ≤ ‖X.trace‖ := by
      rw [hS, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, smul_eq_mul,
        norm_mul, h2inv]
      have := norm_sub_le X.trace (star X.trace)
      rw [norm_star] at this
      linarith
    have h3 : ‖z • (1 : Matrix n n ℂ)‖ ^ 2 ≤ ‖S.trace‖ ^ 2 := by
      have hc : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
      rw [h1, hz, Complex.normSq_div, Complex.normSq_natCast, Complex.normSq_eq_norm_sq,
        mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
        (sq_nonneg ‖S.trace‖)) (sub_nonneg.2 hc)]
    exact ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3).trans
      (h2.trans htr)
  -- the traceless skew-Hermitian part carries at least half of the norm
  have hS₀norm : D / 2 ≤ ‖S₀‖ := by
    have h1 : ‖X‖ ≤ ‖H‖ + ‖S₀‖ + ‖z • (1 : Matrix n n ℂ)‖ := by
      conv_lhs => rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have h2 : (1 + 2 * C) * D * D ≤ D := by nlinarith
    nlinarith
  obtain ⟨c, hc⟩ := hframe S₀ hS₀skew hS₀tr
  refine ⟨c, ?_⟩
  -- the inner product of `X` with the direction `B c`
  have hinner : κ * D / 2 ≤ ∑ i, ∑ j, (X i j * (starRingEnd ℂ) (B c i j)).re := by
    have h1 : ∑ i, ∑ j, (X i j * (starRingEnd ℂ) (B c i j)).re =
        ∑ i, ∑ j, (S₀ i j * (starRingEnd ℂ) (B c i j)).re := by
      have e1 := sum_re_mul_conj_eq_zero_of_hermitian_of_skew hHherm (hBskew c)
      have e2 := sum_re_smul_one_mul_conj_eq_zero z (hBtr c)
      conv_lhs => rw [hdecomp]
      simp only [Matrix.add_apply, add_mul, Complex.add_re, Finset.sum_add_distrib]
      rw [e1, e2, zero_add, add_zero]
    rw [h1]
    nlinarith
  -- expansion of the square
  have hsq : ‖X - (u : ℂ) • B c‖ ^ 2 ≤ (D - κ * u / 4) ^ 2 - (κ * u / 4) ^ 2 := by
    rw [frobenius_norm_sq, sum_normSq_sub_eq, ← frobenius_norm_sq, ← frobenius_norm_sq]
    have h1 : ∑ i, ∑ j, (X i j * (starRingEnd ℂ) (((u : ℂ) • B c) i j)).re =
        u * ∑ i, ∑ j, (X i j * (starRingEnd ℂ) (B c i j)).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, ← mul_assoc,
        mul_comm (X i j), mul_assoc, Complex.re_ofReal_mul]
    have h2 : ‖(u : ℂ) • B c‖ ≤ u * b := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hu.le]
      exact mul_le_mul_of_nonneg_left (hBnorm c) hu.le
    have h3 : ‖(u : ℂ) • B c‖ ^ 2 ≤ (u * b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left hinner hu.le, mul_le_mul_of_nonneg_left hlow hu.le]
  have hDκ : κ * u / 4 ≤ D := by
    have h0 := sq_nonneg ‖X - (u : ℂ) • B c‖
    by_contra hlt
    have hlt' := not_le.1 hlt
    nlinarith
  have hstep : ‖X - (u : ℂ) • B c‖ ≤ D - κ * u / 4 := by
    have h0 : 0 ≤ D - κ * u / 4 := by linarith
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
    nlinarith [sq_nonneg (κ * u / 4)]
  have hfinal : Δ - g c = (X - (u : ℂ) • B c) - (g c - 1 - (u : ℂ) • B c) := by
    rw [hX]; abel
  rw [hfinal]
  refine (norm_sub_le _ _).trans ?_
  have := hg c
  nlinarith [mul_le_mul_of_nonneg_right hη hu.le]

/-- **One move of the greedy descent.** Let the directions `B c` be skew-Hermitian traceless
matrices of Frobenius norm at most `b` forming a frame with constant `κ`, let `Δ` be a unitary
matrix at Frobenius distance `D` from the identity with `‖trace (Δ - 1)‖ ≤ C * D ^ 2`, and let
`g c - 1` be within `η * u` of `u • B c`, with `η ≤ κ / 8`. If `2 * b ^ 2 * u ≤ κ * D` and
`(1 + 2 * C) * D ≤ 1`, then for some `c` the distance from `Δ` to `g c` is at most
`D - κ * u / 8`. Frobenius norms are written as square roots of explicit sums. -/
theorem exists_sqrt_sum_normSq_sub_le_of_frame {I : Type*} (B g : I → Matrix n n ℂ)
    {Δ : Matrix n n ℂ} {κ b C u η : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hBskew : ∀ c, (B c)ᴴ = -B c) (hBtr : ∀ c, (B c).trace = 0)
    (hBnorm : ∀ c, Real.sqrt (∑ i, ∑ j, Complex.normSq (B c i j)) ≤ b)
    (hframe : ∀ S : Matrix n n ℂ, Sᴴ = -S → S.trace = 0 →
      ∃ c, κ * Real.sqrt (∑ i, ∑ j, Complex.normSq (S i j)) ≤
        ∑ i, ∑ j, (S i j * (starRingEnd ℂ) (B c i j)).re)
    (hΔ : Δ ∈ Matrix.unitaryGroup n ℂ)
    (htr : ‖(Δ - 1).trace‖ ≤ C * ∑ i, ∑ j, Complex.normSq ((Δ - 1) i j))
    (hg : ∀ c, Real.sqrt (∑ i, ∑ j, Complex.normSq ((g c - 1 - (u : ℂ) • B c) i j)) ≤ η * u)
    (hη : η ≤ κ / 8)
    (hlow : 2 * b ^ 2 * u ≤ κ * Real.sqrt (∑ i, ∑ j, Complex.normSq ((Δ - 1) i j)))
    (hup : (1 + 2 * C) * Real.sqrt (∑ i, ∑ j, Complex.normSq ((Δ - 1) i j)) ≤ 1) :
    ∃ c, Real.sqrt (∑ i, ∑ j, Complex.normSq ((Δ - g c) i j)) ≤
      Real.sqrt (∑ i, ∑ j, Complex.normSq ((Δ - 1) i j)) - κ * u / 8 := by
  simp only [← frobenius_norm_eq_sqrt_sum_normSq] at hBnorm hframe hg hlow hup ⊢
  rw [← frobenius_norm_sq] at htr
  exact exists_norm_sub_le_of_frame B g hb hu hBskew hBtr hBnorm hframe hΔ htr hg hη hlow hup

end Frobenius

/-- **One move of the greedy descent along the frame.** Let `Δ` be a special unitary matrix of
size `n ≥ 2` at Frobenius distance `D` from the identity, and let `g c - 1` be within `η * u` of
`u • frame c` for every direction `c` of the frame, where `8 * n * η ≤ 1`. If `4 * n * u ≤ D` and
`(1 + 2 * n ^ 2 * (1 + 2 * n) ^ n) * D ≤ 1`, then for some direction `c` the distance from `Δ` to
`g c` is at most `D - u / (8 * n)`. -/
theorem exists_sqrt_sum_normSq_sub_frame_le [Nontrivial n] {Δ : Matrix n n ℂ}
    (hΔ : Δ ∈ Matrix.specialUnitaryGroup n ℂ) (g : FrameIndex n → Matrix n n ℂ) {u η : ℝ}
    (hu : 0 < u)
    (hg : ∀ c, Real.sqrt (∑ i, ∑ j, Complex.normSq ((g c - 1 - (u : ℂ) • frame c) i j)) ≤ η * u)
    (hη : 8 * Fintype.card n * η ≤ 1)
    (hlow : 4 * Fintype.card n * u ≤ Real.sqrt (∑ i, ∑ j, Complex.normSq ((Δ - 1) i j)))
    (hup : (1 + 2 * ((Fintype.card n : ℝ) ^ 2 * (1 + 2 * Fintype.card n) ^ Fintype.card n)) *
      Real.sqrt (∑ i, ∑ j, Complex.normSq ((Δ - 1) i j)) ≤ 1) :
    ∃ c, Real.sqrt (∑ i, ∑ j, Complex.normSq ((Δ - g c) i j)) ≤
      Real.sqrt (∑ i, ∑ j, Complex.normSq ((Δ - 1) i j)) - u / (8 * Fintype.card n) := by
  have hcard : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hb : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  obtain ⟨c, hc⟩ := exists_sqrt_sum_normSq_sub_le_of_frame (κ := (Fintype.card n : ℝ)⁻¹)
    (b := Real.sqrt 2) (C := (Fintype.card n : ℝ) ^ 2 * (1 + 2 * Fintype.card n) ^ Fintype.card n)
    (fun c : FrameIndex n => frame c) g hb hu frame_conjTranspose trace_frame
    (fun c => by rw [sum_normSq_frame])
    (fun S hS htr => by
      obtain ⟨c, hc⟩ := exists_inv_card_mul_sqrt_le_re_trace S hS htr
      exact ⟨c, by rw [sum_re_mul_conj_eq_re_trace_conjTranspose_mul]; exact hc⟩)
    (Matrix.mem_specialUnitaryGroup_iff.1 hΔ).1 (norm_trace_sub_one_le hΔ) hg
    (by rw [le_div_iff₀ (by norm_num), inv_eq_one_div, le_div_iff₀ hcard]; linarith)
    (by
      rw [Real.sq_sqrt two_pos.le, inv_mul_eq_div, le_div_iff₀ hcard]
      linarith)
    hup
  refine ⟨c, hc.trans (le_of_eq ?_)⟩
  rw [inv_mul_eq_div, div_div, mul_comm (Fintype.card n : ℝ) 8]

end UnitaryApprox
