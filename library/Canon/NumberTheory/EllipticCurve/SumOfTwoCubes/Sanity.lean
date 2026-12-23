import Canon.NumberTheory.EllipticCurve.SumOfTwoCubes
import Canon.NumberTheory.ModularForms.ThetaSeries.QuadraticForm
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.NormNum.Prime

open Complex ModularForm WeierstrassCurve
open scoped Real UpperHalfPlane

section

local notation "𝓔" => QuadraticAlgebra ℤ (-1) (-1)
local notation "𝓞₇" => QuadraticAlgebra ℤ (-2) 1

instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The Legendre symbol `(·/7)` as a Dirichlet character modulo `7`. -/
noncomputable def legendreSeven : DirichletCharacter ℂ 7 :=
  (quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)

private theorem legendreSeven_sq {a : ZMod 7} (ha : a ≠ 0) : legendreSeven (a ^ 2) = 1 := by
  simp only [legendreSeven, MulChar.ringHomComp_apply, quadraticChar_sq_one' ha, eq_intCast,
    Int.cast_one]

private theorem legendreSeven_neg_one : legendreSeven (-1) = -1 := by
  have h := quadraticChar_neg_one (F := ZMod 7) (by rw [ZMod.ringChar_zmod_n]; norm_num)
  rw [ZMod.card, ZMod.χ₄_nat_three_mod_four (by norm_num)] at h
  simp only [legendreSeven, MulChar.ringHomComp_apply, h, Int.reduceNeg, eq_intCast,
    Int.cast_neg, Int.cast_one]

private theorem legendreSeven_values :
    legendreSeven 0 = 0 ∧ legendreSeven 1 = 1 ∧ legendreSeven 2 = 1 ∧ legendreSeven 3 = -1 ∧
      legendreSeven 4 = 1 ∧ legendreSeven 5 = -1 ∧ legendreSeven 6 = -1 := by
  have h2 : legendreSeven 2 = 1 := by
    rw [show (2 : ZMod 7) = 3 ^ 2 by decide]; exact legendreSeven_sq (by decide)
  have h4 : legendreSeven 4 = 1 := by
    rw [show (4 : ZMod 7) = 2 ^ 2 by decide]; exact legendreSeven_sq (by decide)
  refine ⟨MulChar.map_zero _, map_one _, h2, ?_, h4, ?_, ?_⟩
  · rw [show (3 : ZMod 7) = -1 * 4 by decide, map_mul, legendreSeven_neg_one, h4]; ring
  · rw [show (5 : ZMod 7) = -1 * 2 by decide, map_mul, legendreSeven_neg_one, h2]; ring
  · rw [show (6 : ZMod 7) = -1 by decide, legendreSeven_neg_one]

private theorem dvd_sqrtNegSeven {z : 𝓞₇} (h : (⟨-1, 2⟩ : 𝓞₇) ∣ z) : (7 : ℤ) ∣ z.re + 4 * z.im := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w.re, by
    simp only [Int.reduceNeg, QuadraticAlgebra.re_mul, neg_mul, one_mul, Int.reduceMul,
      QuadraticAlgebra.im_mul]
    ring⟩

private theorem neg_one_not_sq_mod_seven {u v k : ℤ}
    (hk : -1 - u ^ 2 - 8 * u * v - 2 * v ^ 2 = 7 * k) : False := by
  have h := congrArg (Int.cast : ℤ → ZMod 7) hk
  push_cast at h
  rw [show (7 : ZMod 7) = 0 by decide, zero_mul] at h
  revert h
  generalize (u : ZMod 7) = a
  generalize (v : ZMod 7) = b
  revert a b
  decide

private theorem eisenstein_norm_nonneg (z : 𝓔) : 0 ≤ QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]

private theorem eisenstein_bounds {z : 𝓔} (h : QuadraticAlgebra.norm z = 1) :
    -1 ≤ z.re ∧ z.re ≤ 1 ∧ -1 ≤ z.im ∧ z.im ≤ 1 := by
  rw [QuadraticAlgebra.norm_def] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg (2 * z.im - z.re)]

private theorem eisenstein_pow_six {z : 𝓔} (h : QuadraticAlgebra.norm z = 1) : z ^ 6 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := eisenstein_bounds h
  rw [QuadraticAlgebra.norm_def] at h
  obtain ⟨x, y⟩ := z
  simp only at h1 h2 h3 h4 h
  interval_cases x <;> interval_cases y <;> first | (norm_num at h; done) | rfl

/-- `Θ_{[a,b,c]}(z + 1) = Θ_{[a,b,c]}(z)`: the series is in integral powers of `q = e^{2πiz}`.
Catalogue: nt-con-binary-theta-series-of-a-quadratic-form. -/
theorem binaryThetaSeries_add_one (a b c : ℤ) (z : ℂ) :
    binaryThetaSeries a b c (z + 1) = binaryThetaSeries a b c z := by
  unfold binaryThetaSeries
  congr 1; funext v
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = a * v.1 ^ 2 + b * v.1 * v.2 + c * v.2 ^ 2 := ⟨_, rfl⟩
  rw [← hk, show 2 * π * I * (k : ℂ) * (z + 1) = 2 * π * I * k * z + k * (2 * π * I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `Θ_{[a,-b,c]} = Θ_{[a,b,c]}`: the sum runs over all of `ℤ²` (so `(m, n) ↦ (m, -n)` permutes it).
Catalogue: nt-con-binary-theta-series-of-a-quadratic-form. -/
theorem binaryThetaSeries_neg_middle (a b c : ℤ) (z : ℂ) :
    binaryThetaSeries a (-b) c z = binaryThetaSeries a b c z := by
  unfold binaryThetaSeries
  rw [← Equiv.tsum_eq (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ))]
  congr 1; funext v
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.neg_apply, Prod.map_fst, Prod.map_snd,
    id]
  push_cast
  ring_nf

/-- `Θ_{[a,b,c]} = Θ_{[c,b,a]}`: the swap `(m, n) ↦ (n, m)` of `ℤ²` exchanges the outer
coefficients and keeps the cross term `b m n`.
Catalogue: nt-con-binary-theta-series-of-a-quadratic-form. -/
theorem binaryThetaSeries_swap (a b c : ℤ) (z : ℂ) :
    binaryThetaSeries a b c z = binaryThetaSeries c b a z := by
  unfold binaryThetaSeries
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
  congr 1; funext v
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  congr 1; push_cast; ring

/-- Degenerate case: for the zero form every term is `1`, the family is not summable over the
infinite `ℤ²`, and the series is Mathlib's junk value `0`.
Catalogue: nt-con-binary-theta-series-of-a-quadratic-form. -/
theorem binaryThetaSeries_zero_form (z : ℂ) : binaryThetaSeries 0 0 0 z = 0 := by
  simp only [binaryThetaSeries, zero_mul, add_zero, Int.cast_zero, mul_zero, exp_zero, tsum_const,
    Nat.card_eq_zero_of_infinite, zero_nsmul]

/-- Agreement with Canon's theta series of a quadratic form
(`Canon.NumberTheory.ModularForms.ThetaSeries.QuadraticForm`): on `ℍ`, `Θ_{[a,b,c]}` is
`QuadraticForm.thetaSeries` of the form `(m, n) ↦ a m² + b m n + c n²` on `ℤ × ℤ`.
Catalogue: nt-con-binary-theta-series-of-a-quadratic-form. -/
theorem binaryThetaSeries_eq_thetaSeries (a b c : ℤ) (z : ℍ) :
    binaryThetaSeries a b c z = QuadraticForm.thetaSeries
      (a • QuadraticMap.linMulLin (LinearMap.fst ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ) +
        b • QuadraticMap.linMulLin (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) +
        c • QuadraticMap.linMulLin (LinearMap.snd ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)) z := by
  unfold binaryThetaSeries QuadraticForm.thetaSeries
  congr 1; funext v
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, add_apply, smul_apply,
    QuadraticMap.linMulLin_apply, LinearMap.fst_apply, Int.zsmul_eq_mul,
    LinearMap.snd_apply]
  ring_nf

/-- The coefficient of `q²` in `G_{1,ε}` is `ε(1) + ε(2) = 2`.
Catalogue: nt-def-weight-one-eisenstein-series-attached-to-a-dirichlet-charact. -/
theorem eisensteinSeriesWeightOneCoeff_two :
    eisensteinSeriesWeightOneCoeff legendreSeven 2 = 2 := by
  obtain ⟨-, h1, h2, -⟩ := legendreSeven_values
  rw [eisensteinSeriesWeightOneCoeff, if_neg two_ne_zero, Nat.Prime.divisors Nat.prime_two,
    Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_one, h1, Nat.cast_ofNat, h2]; norm_num

/-- The coefficient of `q³` in `G_{1,ε}` is `ε(1) + ε(3) = 0` (`3` is a non-residue mod `7`).
Catalogue: nt-def-weight-one-eisenstein-series-attached-to-a-dirichlet-charact. -/
theorem eisensteinSeriesWeightOneCoeff_three :
    eisensteinSeriesWeightOneCoeff legendreSeven 3 = 0 := by
  obtain ⟨-, h1, -, h3, -⟩ := legendreSeven_values
  rw [eisensteinSeriesWeightOneCoeff, if_neg three_ne_zero, Nat.Prime.divisors Nat.prime_three,
    Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_one, h1, Nat.cast_ofNat, h3, add_neg_cancel]

/-- The constant term of `G_{1,ε}` is the source's `1/2` (`= L(0, ε)/2`, `h(-7) = 1`).
Catalogue: nt-def-weight-one-eisenstein-series-attached-to-a-dirichlet-charact. -/
theorem eisensteinSeriesWeightOneCoeff_zero :
    eisensteinSeriesWeightOneCoeff legendreSeven 0 = 1 / 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := legendreSeven_values
  rw [eisensteinSeriesWeightOneCoeff, if_pos rfl]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
    Nat.cast_zero, h0, mul_zero, Nat.cast_one, h1, mul_one, zero_add, Nat.cast_ofNat, h2, h3,
    mul_neg, h4, h5, h6, neg_add_rev, neg_neg, one_div]
  norm_num

/-- `G_{1,χ}(z + 1) = G_{1,χ}(z)`: a series in integral powers of `q = e^{2πiz}`.
Catalogue: nt-def-weight-one-eisenstein-series-attached-to-a-dirichlet-charact. -/
theorem eisensteinSeriesWeightOne_add_one {N : ℕ} (χ : DirichletCharacter ℂ N) (z : ℂ) :
    eisensteinSeriesWeightOne χ (z + 1) = eisensteinSeriesWeightOne χ z := by
  unfold eisensteinSeriesWeightOne
  congr 1; funext n
  rw [show 2 * π * I * (n : ℂ) * (z + 1) = 2 * π * I * n * z + n * (2 * π * I) by ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `α_1 = 1/54` when `Θ(z₀) ≠ 0` (the prefactor is `∛p / 54`).
Catalogue: nt-con-the-algebraic-numbers-p-and-p. -/
theorem sumOfTwoCubesAlpha_one (h : binaryThetaSeries 1 1 1 (1 / 2 + I / (6 * √3)) ≠ 0) :
    sumOfTwoCubesAlpha 1 = 1 / 54 := by
  unfold sumOfTwoCubesAlpha
  simp only [Nat.cast_one, Real.one_rpow, ofReal_one, one_mul]
  rw [mul_div_assoc, div_self h, mul_one]

/-- `α_8 = (2/54) Θ(8 z₀) / Θ(z₀)`: the root in the prefactor is the cube root (`∛8 = 2`).
Catalogue: nt-con-the-algebraic-numbers-p-and-p. -/
theorem sumOfTwoCubesAlpha_eight :
    sumOfTwoCubesAlpha 8 = 2 / 54 * binaryThetaSeries 1 1 1 (8 * (1 / 2 + I / (6 * √3))) /
      binaryThetaSeries 1 1 1 (1 / 2 + I / (6 * √3)) := by
  unfold sumOfTwoCubesAlpha
  have h : ((8 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show ((8 : ℕ) : ℝ) = 2 ^ 3 by norm_num, one_div,
      show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  simp only [h]
  push_cast
  ring

namespace ComplementaryLemmas.SumOfTwoCubes

/-- `η(z + n) = e^{πin/12} η(z)` for an integer `n`. -/
theorem eta_add_int (z : ℂ) (n : ℤ) :
    ModularForm.eta (z + n) = cexp (π * I * n / 12) * ModularForm.eta z := by
  have hq (m : ℕ) : eta_q m (z + n) = eta_q m z := by
    rw [eta_q_eq_cexp, eta_q_eq_cexp, show 2 * π * I * ((m : ℂ) + 1) * (z + n) =
      2 * π * I * (m + 1) * z + ((m + 1) * n : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold ModularForm.eta
  simp only [hq, Function.Periodic.qParam]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- `η(-z̄)` is the complex conjugate of `η(z)`. -/
theorem eta_neg_conj (z : ℂ) :
    ModularForm.eta (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (ModularForm.eta z) := by
  have hq (m : ℕ) : eta_q m (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (eta_q m z) := by
    rw [eta_q_eq_cexp, eta_q_eq_cexp, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_add, map_natCast, map_one, map_ofNat, conj_I, conj_ofReal]
    ring
  unfold ModularForm.eta
  rw [map_mul]
  congr 1
  · simp only [Function.Periodic.qParam]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_div₀, map_ofNat, conj_I, conj_ofReal]
    ring
  · simp only [hq]
    rw [show (fun n ↦ 1 - (starRingEnd ℂ) (eta_q n z)) =
      fun n ↦ (starRingEnd ℂ) (1 - eta_q n z) from funext fun n ↦ by rw [map_sub, map_one]]
    exact (Function.LeftInverse.map_tprod (g := starRingEnd ℂ) (g' := starRingEnd ℂ) _
      continuous_conj continuous_conj conj_conj).symm

/-- The square of a square root. -/
theorem cpow_half_sq (d : ℂ) : (d ^ (1 / 2 : ℂ)) ^ 2 = d := by
  have h := Complex.cpow_nat_inv_pow d two_ne_zero
  rwa [Nat.cast_ofNat, ← one_div] at h

end ComplementaryLemmas.SumOfTwoCubes

/-- `β_1² = -1/12` for every `r` (`η` does not vanish on `ℍ`): the constant is `√-12`.
Catalogue: nt-con-the-algebraic-numbers-p-and-p. -/
theorem sumOfTwoCubesBeta_one (r : ℤ) : sumOfTwoCubesBeta 1 r ^ 2 = -1 / 12 := by
  unfold sumOfTwoCubesBeta
  have hz : ((r : ℂ) + √3 * I) / 2 ∈ UpperHalfPlane.upperHalfPlaneSet := by
    show 0 < (((r : ℂ) + √3 * I) / 2).im
    simp only [div_ofNat_im, add_im, intCast_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im,
      I_re, mul_zero, add_zero, zero_add, Real.sqrt_pos, Nat.ofNat_pos, div_pos_iff_of_pos_left]
  have hη := ModularForm.eta_ne_zero hz
  simp only [Nat.cast_one, Real.one_rpow, ofReal_one, one_mul, div_one, Nat.one_mod, if_true]
  rw [mul_div_assoc, div_self hη, mul_one, div_pow, ComplementaryLemmas.SumOfTwoCubes.cpow_half_sq]
  norm_num

namespace ComplementaryLemmas.SumOfTwoCubes

/-- `β_27² = (3/12) (η(27 z₁) / η(z₁ / 27))²`: the root in the prefactor is the sixth root
(`⁶√27 = √3`), the constant for `27 ≡ 3 (mod 4)` is `√12`, and the quotient is `η(p z₁)` over
`η(z₁ / p)`, not the reverse.
Catalogue: nt-con-the-algebraic-numbers-p-and-p. -/
theorem sumOfTwoCubesBeta_twentySeven (r : ℤ) :
    sumOfTwoCubesBeta 27 r ^ 2 = 3 / 12 * (ModularForm.eta (27 * ((r + √3 * I) / 2)) /
      ModularForm.eta ((r + √3 * I) / 2 / 27)) ^ 2 := by
  unfold sumOfTwoCubesBeta
  have h : (((27 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) ^ 2 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((27 : ℕ) : ℝ) = 3 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hC : ((((27 : ℕ) : ℝ) ^ (1 / 6 : ℝ) : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, h, ofReal_ofNat]
  dsimp only
  rw [if_neg (by norm_num), mul_div_assoc, mul_pow, div_pow, cpow_half_sq, hC, Nat.cast_ofNat]

/-- `β_p` depends on `r` modulo `2p` only, when `p` is prime to `6`. So for a prime `p > 3` the
condition `r² ≡ -3 (mod 4p)` leaves two values, for `r` and `-r`.
Catalogue: nt-con-the-algebraic-numbers-p-and-p. -/
theorem sumOfTwoCubesBeta_add_two_mul (p : ℕ) (hp : p.Coprime 6) (r : ℤ) :
    sumOfTwoCubesBeta p (r + 2 * p) = sumOfTwoCubesBeta p r := by
  have h0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h ↦ by subst h; norm_num at hp
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (p : ℤ) ^ 2 = 1 + 24 * k := by
    have h2 : p % 2 = 1 :=
      Nat.odd_iff.1 (Nat.coprime_two_right.1 (hp.coprime_dvd_right (by norm_num)))
    have h3 : p % 3 ≠ 0 := fun h ↦ by
      have := (hp.coprime_dvd_right (show 3 ∣ 6 by norm_num))
      exact absurd (Nat.Coprime.eq_one_of_dvd this.symm (Nat.dvd_of_mod_eq_zero h)) (by norm_num)
    have h : p ^ 2 % 24 = 1 := by
      have h24 : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
      rw [Nat.pow_mod]
      have e2 : p % 24 % 2 = 1 := by omega
      have e3 : p % 24 % 3 ≠ 0 := by omega
      generalize p % 24 = a at *
      interval_cases a <;> simp_all
    exact ⟨(p ^ 2 / 24 : ℕ), by have := Nat.div_add_mod (p ^ 2) 24; zify at this h ⊢; omega⟩
  unfold sumOfTwoCubesBeta
  dsimp only
  have e1 : (p : ℂ) * (((r + 2 * p : ℤ) + √3 * I) / 2) =
      p * ((r + √3 * I) / 2) + ((p ^ 2 : ℤ) : ℂ) := by push_cast; ring
  have e2 : (((r + 2 * p : ℤ) : ℂ) + √3 * I) / 2 / p = (r + √3 * I) / 2 / p + (1 : ℤ) := by
    push_cast; field_simp; ring
  rw [e1, e2, eta_add_int, eta_add_int, hk]
  have e3 : cexp (π * I * ((1 + 24 * k : ℤ) : ℂ) / 12) = cexp (π * I * (1 : ℤ) / 12) := by
    rw [show π * I * ((1 + 24 * k : ℤ) : ℂ) / 12 = π * I * (1 : ℤ) / 12 + k * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e3, mul_left_comm, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

/-- The two values of `β_p²` that the condition `r² ≡ -3 (mod 4p)` leaves are complex conjugates.
Catalogue: nt-con-the-algebraic-numbers-p-and-p. -/
theorem sumOfTwoCubesBeta_neg (p : ℕ) (r : ℤ) :
    sumOfTwoCubesBeta p (-r) ^ 2 = (starRingEnd ℂ) (sumOfTwoCubesBeta p r ^ 2) := by
  have e : ((-r : ℤ) + √3 * I) / 2 = -(starRingEnd ℂ) ((r + √3 * I) / 2 : ℂ) := by
    simp only [map_div₀, map_add, map_mul, map_intCast, conj_ofReal, conj_I, map_ofNat]
    push_cast
    ring
  have e1 (w : ℂ) : (p : ℂ) * -(starRingEnd ℂ) w = -(starRingEnd ℂ) (p * w) := by
    rw [map_mul, map_natCast, mul_neg]
  have e2 (w : ℂ) : -(starRingEnd ℂ) w / (p : ℂ) = -(starRingEnd ℂ) (w / p) := by
    rw [map_div₀, map_natCast, neg_div]
  unfold sumOfTwoCubesBeta
  dsimp only
  rw [e, e1, e2, eta_neg_conj, eta_neg_conj]
  simp only [div_pow, mul_pow, map_div₀, map_mul, map_pow, cpow_half_sq, conj_ofReal]
  congr 3
  split_ifs
  · simp only [map_neg, map_ofNat]
  · simp only [map_ofNat]

end ComplementaryLemmas.SumOfTwoCubes

/-- Degenerate case `p = 0`: the prefactors `∛0 / 54` and `⁶√0 / √12` vanish, so `α_0 = 0` and
`β_0 = 0` for every `r`.
Catalogue: nt-con-the-algebraic-numbers-p-and-p. -/
theorem sumOfTwoCubesAlpha_beta_zero (r : ℤ) :
    sumOfTwoCubesAlpha 0 = 0 ∧ sumOfTwoCubesBeta 0 r = 0 := by
  unfold sumOfTwoCubesAlpha sumOfTwoCubesBeta
  simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0),
    Real.zero_rpow (by norm_num : (1 / 6 : ℝ) ≠ 0), ofReal_zero, zero_div, zero_mul, and_self]

/-- `(1, 1)` on `x³ + y³ = 2` is the point `(12, 0)` of `E_2(ℚ)`.
Catalogue: nt-def-sylvester-s-sum-of-two-cubes-curve. -/
theorem sumOfTwoCubesPoint_one_one : ∃ h : (sumOfTwoCubes 2).toAffine.Nonsingular 12 0,
    sumOfTwoCubesPoint (n := 2) 1 1 (by norm_num) (by norm_num) = .some 12 0 h := by
  have h : (sumOfTwoCubes 2).toAffine.Nonsingular 12 0 := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]; norm_num [sumOfTwoCubes]
  refine ⟨h, ?_⟩
  simp only [sumOfTwoCubesPoint, Affine.Point.some.injEq]
  norm_num

/-- `(1, 2)` on `x³ + y³ = 9` is the point `(36, -108)` of `E_9(ℚ)` (fixes the sign of `Y`).
Catalogue: nt-def-sylvester-s-sum-of-two-cubes-curve. -/
theorem sumOfTwoCubesPoint_one_two : ∃ h : (sumOfTwoCubes 9).toAffine.Nonsingular 36 (-108),
    sumOfTwoCubesPoint (n := 9) 1 2 (by norm_num) (by norm_num) = .some 36 (-108) h := by
  have h : (sumOfTwoCubes 9).toAffine.Nonsingular 36 (-108) := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]; norm_num [sumOfTwoCubes]
  refine ⟨h, ?_⟩
  simp only [sumOfTwoCubesPoint, Affine.Point.some.injEq]
  norm_num

/-- `Δ(E_n) = -2^{12} 3^9 n^4`; in particular `E_0` is singular and `E_n` is elliptic for `n ≠ 0`.
Catalogue: nt-def-sylvester-s-sum-of-two-cubes-curve. -/
theorem sumOfTwoCubes_Δ (n : ℚ) : (sumOfTwoCubes n).Δ = -(2 ^ 12 * 3 ^ 9) * n ^ 4 := by
  simp only [WeierstrassCurve.Δ, b₂, sumOfTwoCubes, neg_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, neg_zero, b₈, mul_neg, zero_mul, sub_self,
    b₄, b₆, zero_add, even_two, Even.neg_pow, zero_sub, neg_inj]
  ring

/-- An entire continuation of a Dirichlet series is unique (identity theorem).
Catalogue: nt-def-the-normalised-central-value-s-p-for-e-p-p-1-mod-9. -/
theorem LSeries.EntireExtension.toFun_unique {f : ℕ → ℂ} {σ : ℝ}
    (L L' : LSeries.EntireExtension f σ) : L.toFun = L'.toFun := by
  funext z
  have hopen : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (fun z _ ↦ L.differentiable.analyticAt z) (fun z _ ↦ L'.differentiable.analyticAt z)
    isPreconnected_univ (Set.mem_univ ((σ + 1 : ℝ) : ℂ)) ?_ (Set.mem_univ z)
  filter_upwards [hopen.mem_nhds (by simp : σ < ((σ + 1 : ℝ) : ℂ).re)] with s hs
  rw [L.eq_LSeries s hs, L'.eq_LSeries s hs]

/-- Entire continuations of the same Dirichlet series from two abscissae `σ`, `σ'` coincide
(identity theorem on `Re s > max σ σ'`).
Catalogue: nt-def-the-normalised-central-value-a-m-for-2m-1-of-q-7. -/
theorem LSeries.EntireExtension.toFun_eq {f : ℕ → ℂ} {σ σ' : ℝ}
    (L : LSeries.EntireExtension f σ) (L' : LSeries.EntireExtension f σ') :
    L.toFun = L'.toFun := by
  funext z
  have hopen : IsOpen {s : ℂ | max σ σ' < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (fun z _ ↦ L.differentiable.analyticAt z) (fun z _ ↦ L'.differentiable.analyticAt z)
    isPreconnected_univ (Set.mem_univ ((max σ σ' + 1 : ℝ) : ℂ)) ?_ (Set.mem_univ z)
  filter_upwards [hopen.mem_nhds (by simp : max σ σ' < ((max σ σ' + 1 : ℝ) : ℂ).re)] with s hs
  rw [L.eq_LSeries s (lt_of_le_of_lt (le_max_left _ _) hs),
    L'.eq_LSeries s (lt_of_le_of_lt (le_max_right _ _) hs)]

/-- `ε = (·/7)` is not the trivial character: `ε(3) = -1`. -/
theorem legendreSeven_ne_one : legendreSeven ≠ 1 := by
  intro h
  have h3 := legendreSeven_values.2.2.2.1
  rw [h, MulChar.one_apply (IsUnit.of_mul_eq_one (a := (3 : ZMod 7)) 5 (by decide))] at h3
  norm_num at h3

/-- A genuine entire continuation: the Dirichlet `L`-function `L(s, ε)`, `ε = (·/7)`, continues
`Σ ε(n) n^{-s}` from `Re s > 1` to an entire function (`ε` is non-trivial), via Mathlib's
`DirichletCharacter.LFunction`. -/
noncomputable def legendreSevenEntireExtension :
    LSeries.EntireExtension (fun n ↦ legendreSeven n) 1 where
  toFun := DirichletCharacter.LFunction legendreSeven
  differentiable := DirichletCharacter.differentiable_LFunction legendreSeven_ne_one
  eq_LSeries _ hs := DirichletCharacter.LFunction_eq_LSeries _ (by exact_mod_cast hs)

/-- `S_p` does not depend on the chosen continuation of `L(E_p, s)`. A corollary of
`LSeries.EntireExtension.toFun_unique`: the carrier is a subsingleton, so this
holds for every function of `L`.
Catalogue: nt-def-the-normalised-central-value-s-p-for-e-p-p-1-mod-9. -/
theorem sumOfTwoCubesCentralValue_indep (p : ℕ)
    (L L' : LSeries.EntireExtension (fun n ↦ ((sumOfTwoCubes p).LFunction n : ℂ)) (3 / 2)) :
    sumOfTwoCubesCentralValue p L = sumOfTwoCubesCentralValue p L' := by
  rw [sumOfTwoCubesCentralValue, sumOfTwoCubesCentralValue, L.toFun_unique L']

/-- Degenerate case `p = 0`: the factor `∛0` vanishes, so `S_0 = 0` for every continuation.
Catalogue: nt-def-the-normalised-central-value-s-p-for-e-p-p-1-mod-9. -/
theorem sumOfTwoCubesCentralValue_zero
    (L : LSeries.EntireExtension (fun n ↦ ((sumOfTwoCubes (0 : ℕ)).LFunction n : ℂ)) (3 / 2)) :
    sumOfTwoCubesCentralValue 0 L = 0 := by
  unfold sumOfTwoCubesCentralValue
  simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), ofReal_zero,
    zero_div, zero_mul]

/-- `S_8 = (2 / (9Ω)) L(E_8, 1)`, `Ω = Γ(1/3)³/(2π√3)`: the root in the prefactor is the cube
root (`∛8 = 2`), in the numerator, and the period `9Ω` is in the denominator.
Catalogue: nt-def-the-normalised-central-value-s-p-for-e-p-p-1-mod-9. -/
theorem sumOfTwoCubesCentralValue_eight
    (L : LSeries.EntireExtension (fun n ↦ ((sumOfTwoCubes (8 : ℕ)).LFunction n : ℂ)) (3 / 2)) :
    sumOfTwoCubesCentralValue 8 L =
      2 / (9 * (Real.Gamma (1 / 3) ^ 3 / (2 * π * √3) : ℝ)) * L.toFun 1 := by
  unfold sumOfTwoCubesCentralValue
  have h : ((8 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show ((8 : ℕ) : ℝ) = 2 ^ 3 by norm_num, one_div,
      show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  rw [h]
  push_cast
  ring

/-- For `p ≠ 0`, `S_p = 0` exactly when `L(E_p, 1) = 0`: the normalising factor `∛p / (9Ω)` is
non-zero.
Catalogue: nt-def-the-normalised-central-value-s-p-for-e-p-p-1-mod-9. -/
theorem sumOfTwoCubesCentralValue_eq_zero_iff (p : ℕ) (hp : p ≠ 0)
    (L : LSeries.EntireExtension (fun n ↦ ((sumOfTwoCubes p).LFunction n : ℂ)) (3 / 2)) :
    sumOfTwoCubesCentralValue p L = 0 ↔ L.toFun 1 = 0 := by
  unfold sumOfTwoCubesCentralValue
  have hΓ := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)
  have h : (0 : ℝ) < (p : ℝ) ^ (1 / 3 : ℝ) / (9 * (Real.Gamma (1 / 3) ^ 3 / (2 * π * √3))) :=
    div_pos (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hp) _) (by positivity)
  rw [mul_eq_zero, or_iff_right]
  exact_mod_cast h.ne'

/-- Restatement (not a sanity check): the defining relation `L(E_p, 1) = (3Ω'/∛p) S_p`,
`Ω' = √3 Γ(1/3)³/(2π)`, for `p ≠ 0`.
Catalogue: nt-def-the-normalised-central-value-s-p-for-e-p-p-1-mod-9. -/
theorem sumOfTwoCubesCentralValue_spec (p : ℕ) (hp : p ≠ 0)
    (L : LSeries.EntireExtension (fun n ↦ ((sumOfTwoCubes p).LFunction n : ℂ)) (3 / 2)) :
    L.toFun 1 = 3 * (√3 * Real.Gamma (1 / 3) ^ 3 / (2 * π) : ℝ) / ((p : ℝ) ^ (1 / 3 : ℝ) : ℝ) *
      sumOfTwoCubesCentralValue p L := by
  unfold sumOfTwoCubesCentralValue
  have hΓ := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)
  have h1 : (((p : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hp) _).ne'
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4 : ((√3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √3).ne'
  have h5 : ((Real.Gamma (1 / 3) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hΓ.ne'
  have h6 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  linear_combination (-3 * L.toFun 1) * h3

/-- The first coefficient of `L(ψ₁, s)` is `1`: of the generators `±1` of `(1)` only `1` is a
square mod `√-7` (`-1` is a non-residue mod `7`).
Catalogue: nt-def-the-normalised-central-value-a-m-for-2m-1-of-q-7. -/
theorem sqrtNegSevenLCoeff_one_one : sqrtNegSevenLCoeff 1 1 = 1 := by
  unfold sqrtNegSevenLCoeff
  have hS : {l : 𝓞₇ | QuadraticAlgebra.norm l = ((1 : ℕ) : ℤ) ∧ ¬ (⟨-1, 2⟩ : 𝓞₇) ∣ l ∧
      ∃ s : 𝓞₇, (⟨-1, 2⟩ : 𝓞₇) ∣ l - s ^ 2} = {1} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, -, s, hs⟩
      simp only [QuadraticAlgebra.norm_def, Nat.cast_one] at hn
      have hy1 : -1 < y := by nlinarith [sq_nonneg (2 * x + y)]
      have hy2 : y < 1 := by nlinarith [sq_nonneg (2 * x + y)]
      obtain rfl : y = 0 := by omega
      have hx : (x - 1) * (x + 1) = 0 := by linear_combination hn
      rcases mul_eq_zero.1 hx with hx | hx
      · obtain rfl : x = 1 := by linarith
        rfl
      · obtain rfl : x = -1 := by linarith
        obtain ⟨k, hk⟩ := dvd_sqrtNegSeven hs
        simp [pow_two] at hk
        exact (neg_one_not_sq_mod_seven (u := s.re) (v := s.im) (k := k)
          (by linear_combination hk)).elim
    · intro h
      rw [h]
      refine ⟨by simp, fun hd ↦ ?_, 1, by simp⟩
      obtain ⟨k, hk⟩ := dvd_sqrtNegSeven hd
      simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at hk
      omega
  show ∑ᶠ (l : 𝓞₇) (_ : l ∈ {l : 𝓞₇ | QuadraticAlgebra.norm l = ((1 : ℕ) : ℤ) ∧
      ¬ (⟨-1, 2⟩ : 𝓞₇) ∣ l ∧ ∃ s : 𝓞₇, (⟨-1, 2⟩ : 𝓞₇) ∣ l - s ^ 2}),
      ((l.re : ℂ) + l.im * ((1 + √7 * I) / 2)) ^ 1 = 1
  rw [hS, finsum_mem_singleton]
  simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- `3` is inert in `ℚ(√-7)`: no element has norm `3` (`4N(x + yθ) = (2x + y)² + 7y²`, and `12` is
not a square mod `7`), so the coefficient at `3` of `L(ψ_d, s)` is `0` for every `d`.
Catalogue: nt-def-the-normalised-central-value-a-m-for-2m-1-of-q-7. -/
theorem sqrtNegSevenLCoeff_three (d : ℕ) : sqrtNegSevenLCoeff d 3 = 0 := by
  classical
  unfold sqrtNegSevenLCoeff
  refine finsum_eq_zero_of_forall_eq_zero fun l ↦ ?_
  rw [finsum_eq_if, if_neg]
  rintro ⟨hn, -, -⟩
  rw [QuadraticAlgebra.norm_def] at hn
  have key : (2 * l.re + l.im) ^ 2 + 7 * l.im ^ 2 = 12 := by
    push_cast at hn; linear_combination 4 * hn
  have h := congrArg (Int.cast : ℤ → ZMod 7) key
  push_cast at h
  revert h
  generalize (l.re : ZMod 7) = x
  generalize (l.im : ZMod 7) = y
  revert x y
  decide

/-- Degenerate case: the only element of norm `0` is `0`, which `√-7` divides, so the
coefficient at `0` of `L(ψ_d, s)` is `0` for every `d`.
Catalogue: nt-def-the-normalised-central-value-a-m-for-2m-1-of-q-7. -/
theorem sqrtNegSevenLCoeff_zero (d : ℕ) : sqrtNegSevenLCoeff d 0 = 0 := by
  classical
  unfold sqrtNegSevenLCoeff
  refine finsum_eq_zero_of_forall_eq_zero fun l ↦ ?_
  rw [finsum_eq_if, if_neg]
  rintro ⟨hn, hd, -⟩
  refine hd ?_
  rw [QuadraticAlgebra.norm_def, Nat.cast_zero] at hn
  have hi : l.im = 0 := by nlinarith [sq_nonneg (2 * l.re + l.im), sq_nonneg l.im]
  have hr : l.re = 0 := by nlinarith [sq_nonneg (2 * l.re + l.im), sq_nonneg l.im]
  have hl : l = 0 := by
    ext <;> simp only [hr, hi, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
  rw [hl]
  exact dvd_zero _

/-- `A_m` does not depend on the abscissa: continuations of `L(ψ_{2m-1}, s)` from `σ` and from
`σ'` (carriers of different types) give the same value.
Catalogue: nt-def-the-normalised-central-value-a-m-for-2m-1-of-q-7. -/
theorem sqrtNegSevenCentralValue_indep (m : ℕ) {σ σ' : ℝ}
    (L : LSeries.EntireExtension (sqrtNegSevenLCoeff (2 * m - 1)) σ)
    (L' : LSeries.EntireExtension (sqrtNegSevenLCoeff (2 * m - 1)) σ') :
    sqrtNegSevenCentralValue m L = sqrtNegSevenCentralValue m L' := by
  rw [sqrtNegSevenCentralValue, sqrtNegSevenCentralValue, L.toFun_eq L']

/-- `A_3 = L(ψ₅, 3) / ((2π/√7)³ Ω_K⁵)`: at `m = 3` the factorial is `(m-1)! = 2`, which cancels
the `2`, and the exponents are `m = 3` on `2π/√7` and `2m - 1 = 5` on `Ω_K`.
Catalogue: nt-def-the-normalised-central-value-a-m-for-2m-1-of-q-7. -/
theorem sqrtNegSevenCentralValue_three {σ : ℝ}
    (L : LSeries.EntireExtension (sqrtNegSevenLCoeff (2 * 3 - 1)) σ) :
    sqrtNegSevenCentralValue 3 L = L.toFun 3 / ((2 * π / √7) ^ 3 *
      ((Real.Gamma (1 / 7) * Real.Gamma (2 / 7) * Real.Gamma (4 / 7) / (4 * π ^ 2) : ℝ) : ℂ) ^
        5) := by
  unfold sqrtNegSevenCentralValue
  norm_num [Nat.factorial]
  ring

/-- Restatement (not a sanity check): the defining relation
`L(ψ_{2m-1}, m) = (2A_m/(m-1)!) (2π/√7)^m Ω_K^{2m-1}` with `Ω_K = Γ(1/7)Γ(2/7)Γ(4/7)/(4π²)`,
for a continuation from any abscissa `σ`.
Catalogue: nt-def-the-normalised-central-value-a-m-for-2m-1-of-q-7. -/
theorem sqrtNegSevenCentralValue_spec (m : ℕ) {σ : ℝ}
    (L : LSeries.EntireExtension (sqrtNegSevenLCoeff (2 * m - 1)) σ) :
    L.toFun m = 2 * sqrtNegSevenCentralValue m L / (m - 1).factorial * (2 * π / √7) ^ m *
      ((Real.Gamma (1 / 7) * Real.Gamma (2 / 7) * Real.Gamma (4 / 7) / (4 * π ^ 2) : ℝ) : ℂ) ^
        (2 * m - 1) := by
  unfold sqrtNegSevenCentralValue
  have hΓ : 0 < Real.Gamma (1 / 7) * Real.Gamma (2 / 7) * Real.Gamma (4 / 7) / (4 * π ^ 2) :=
    div_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))) (Real.Gamma_pos_of_pos (by norm_num))) (by positivity)
  have h1 : ((Real.Gamma (1 / 7) * Real.Gamma (2 / 7) * Real.Gamma (4 / 7) / (4 * π ^ 2) : ℝ) : ℂ)
      ≠ 0 := by exact_mod_cast hΓ.ne'
  have h2 : ((m - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : (2 * π / √7 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * π / √7 := by positivity
    exact_mod_cast this.ne'
  field_simp

/-- `ψ₁((3)) = 0`: no generator of `(3)` is `≡ 1 (mod 3)`.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve. -/
theorem grossencharacter_span_three : EisensteinInt.grossencharacter (Ideal.span {3}) = 0 := by
  unfold EisensteinInt.grossencharacter
  rw [dif_neg]
  rintro ⟨l, hl, h3⟩
  have hl3 : (3 : 𝓔) ∣ l := Ideal.mem_span_singleton.1 (hl ▸ Ideal.mem_span_singleton_self l)
  obtain ⟨w, hw⟩ := sub_sub_cancel l 1 ▸ dvd_sub hl3 h3
  have := congrArg QuadraticAlgebra.re hw
  simp [QuadraticAlgebra.re_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at this
  omega

/-- `ψ₁((1)) = 1`: the only unit `≡ 1 (mod 3)` is `1`.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve. -/
theorem grossencharacter_top : EisensteinInt.grossencharacter ⊤ = 1 := by
  unfold EisensteinInt.grossencharacter
  have hex : ∃ l : 𝓔, (⊤ : Ideal 𝓔) = Ideal.span {l} ∧ (3 : 𝓔) ∣ l - 1 :=
    ⟨1, Ideal.span_singleton_one.symm, by simp⟩
  rw [dif_pos hex]
  obtain ⟨hl, w, hw⟩ := hex.choose_spec
  set l := hex.choose
  obtain ⟨m, hm⟩ := (Ideal.span_singleton_eq_top.1 hl.symm).exists_right_inv
  have hN := congrArg QuadraticAlgebra.norm hm
  rw [map_mul, QuadraticAlgebra.norm_one] at hN
  have hre : l.re = 1 + 3 * w.re := by
    have := congrArg QuadraticAlgebra.re hw
    simp [QuadraticAlgebra.re_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at this
    linarith
  have him : l.im = 3 * w.im := by
    have := congrArg QuadraticAlgebra.im hw
    simp [QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at this
    linarith
  have hpos : ∀ z : 𝓔, 0 ≤ QuadraticAlgebra.norm z := fun z ↦ by
    rw [QuadraticAlgebra.norm_def]
    nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]
  have hl1 : QuadraticAlgebra.norm l = 1 := Int.eq_one_of_mul_eq_one_right (hpos l) hN
  rw [QuadraticAlgebra.norm_def, hre, him] at hl1
  have ha1 : w.re ≤ 0 := by
    nlinarith [sq_nonneg (6 * w.im - 1 - 3 * w.re), sq_nonneg (w.re - 1)]
  have ha2 : 0 ≤ w.re := by
    nlinarith [sq_nonneg (6 * w.im - 1 - 3 * w.re), sq_nonneg (w.re + 1)]
  have ha : w.re = 0 := le_antisymm ha1 ha2
  rw [ha] at hl1
  have hb : 3 * (w.im * (3 * w.im - 1)) = 0 := by linear_combination hl1
  have hb0 : w.im = 0 := by
    rcases mul_eq_zero.1 hb with h | h
    · omega
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · omega
  ext
  · rw [hre, ha]; simp [QuadraticAlgebra.re_one]
  · rw [him, hb0]; simp [QuadraticAlgebra.im_one]

/-- `χ_p((p)) = 0` for `p ≥ 2`: the twist vanishes off ideals prime to `p`.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve. -/
theorem cubicTwist_span_self (p : ℕ) (hp : 2 ≤ p) :
    EisensteinInt.cubicTwist p (Ideal.span {(p : 𝓔)}) = 0 := by
  unfold EisensteinInt.cubicTwist
  rw [dif_neg]
  rintro ⟨ζ, -, l, hl, hcop, -⟩
  have hpl : (p : 𝓔) ∣ l := Ideal.mem_span_singleton.1 (hl ▸ Ideal.mem_span_singleton_self l)
  obtain ⟨w, hw⟩ := isUnit_iff_dvd_one.1 (isCoprime_self.1 (hcop.of_isCoprime_of_dvd_left hpl))
  have := congrArg QuadraticAlgebra.re hw
  simp [QuadraticAlgebra.re_one, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast] at this
  have h1 := Int.eq_one_of_mul_eq_one_right (by positivity) this.symm
  omega

/-- `χ_19((1 + 3ω)) = ω` at the split prime `1 + 3ω` of norm `7` (here `⟨x, y⟩ = x + yω`):
`(1 + 3ω)⁶ ω - (1 + 3ω̄)⁶ = 19 (17 - 17ω)`. This fixes the direction `(λ̄/λ)^{(p-1)/3}` (the
reverse `(λ/λ̄)^{(p-1)/3}` gives `ω²`) and that the value is a non-trivial cube root of unity.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve. -/
theorem cubicTwist_nineteen_one_add_three_omega :
    EisensteinInt.cubicTwist 19 (Ideal.span {⟨1, 3⟩}) = ⟨0, 1⟩ := by
  have hω : ((19 : ℕ) : 𝓔) ∣ (⟨1, 3⟩ : 𝓔) ^ ((19 - 1) / 3) * ⟨0, 1⟩ -
      star ⟨1, 3⟩ ^ ((19 - 1) / 3) := ⟨⟨17, -17⟩, by decide⟩
  have hcop : IsCoprime (⟨1, 3⟩ : 𝓔) ((19 : ℕ) : 𝓔) := ⟨11 * star ⟨1, 3⟩, -4, by decide⟩
  unfold EisensteinInt.cubicTwist
  rw [dif_pos ⟨⟨0, 1⟩, by decide, ⟨1, 3⟩, rfl, hcop, hω⟩]
  generalize_proofs hex
  obtain ⟨hζ, l, hl, -, hdiv⟩ := hex.choose_spec
  set ζ := hex.choose
  obtain ⟨c, hc⟩ : (⟨1, 3⟩ : 𝓔) ∣ l :=
    Ideal.mem_span_singleton.1 (hl ▸ Ideal.mem_span_singleton_self l)
  obtain ⟨d, hd⟩ : l ∣ (⟨1, 3⟩ : 𝓔) :=
    Ideal.mem_span_singleton.1 (hl.symm ▸ Ideal.mem_span_singleton_self _)
  have hNc : QuadraticAlgebra.norm c = 1 := by
    have h := congrArg QuadraticAlgebra.norm (hc ▸ hd)
    rw [map_mul, map_mul, show QuadraticAlgebra.norm (⟨1, 3⟩ : 𝓔) = 7 by decide] at h
    exact Int.eq_one_of_mul_eq_one_right (eisenstein_norm_nonneg c)
      (by linarith [show QuadraticAlgebra.norm c * QuadraticAlgebra.norm d = 1 by linarith])
  have hc6 : c ^ 6 = 1 := eisenstein_pow_six hNc
  have hsc6 : star c ^ 6 = 1 := eisenstein_pow_six (by rw [QuadraticAlgebra.norm_star, hNc])
  rw [hc, star_mul, mul_pow, mul_pow, hc6, hsc6, mul_one, one_mul] at hdiv
  have h19 : ((19 : ℕ) : 𝓔) ∣ (⟨1, 3⟩ : 𝓔) ^ ((19 - 1) / 3) * (ζ - ⟨0, 1⟩) := by
    rw [mul_sub]
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hdiv hω
  obtain ⟨w, hw⟩ := (hcop.symm.pow_right).dvd_of_dvd_mul_left h19
  have hNζ : QuadraticAlgebra.norm ζ = 1 := by
    have h := congrArg QuadraticAlgebra.norm hζ
    rw [map_pow, QuadraticAlgebra.norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (eisenstein_norm_nonneg ζ) (by norm_num)).1 h
  obtain ⟨h1, h2, h3, h4⟩ := eisenstein_bounds hNζ
  have hre := congrArg QuadraticAlgebra.re hw
  have him := congrArg QuadraticAlgebra.im hw
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast] at hre him
  ext
  · simp only; omega
  · simp only; omega

end
