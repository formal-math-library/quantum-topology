import Canon.Models.QuantumSl2H.Header
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Ring.GeomSum

noncomputable section

open PowerSeries

namespace UhSl2

namespace Scalar

variable {R : Type*} [CommRing R]

/-- The series with coefficient `c k` at `h^{2k}` and `0` at odd powers of `h`. -/
def evenSer (c : ℕ → R) : R⟦X⟧ := mk fun n => if Even n then c (n / 2) else 0

theorem coeff_evenSer_even (c : ℕ → R) (k : ℕ) : coeff (2 * k) (evenSer c) = c k := by
  rw [evenSer, coeff_mk, if_pos (even_two_mul k), Nat.mul_div_cancel_left k two_pos]

theorem coeff_evenSer_odd (c : ℕ → R) (k : ℕ) : coeff (2 * k + 1) (evenSer c) = 0 := by
  rw [evenSer, coeff_mk, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))]

theorem X_mul_divX (p : R⟦X⟧) (h : constantCoeff p = 0) : X * divX p = p := by
  ext n
  rcases n with _ | n
  · simp [h]
  · rw [coeff_succ_X_mul, divX, coeff_mk]

variable [Algebra ℚ R]

local notation "am" => algebraMap ℚ R

/-- `exp(a h) ∈ R⟦h⟧`. -/
def ex (a : R) : R⟦X⟧ := rescale a (exp R)

theorem coeff_ex (a : R) (n : ℕ) : coeff n (ex a) = a ^ n * am (1 / n.factorial) := by
  simp [ex, coeff_rescale, coeff_exp]

theorem ex_mul_ex (a b : R) : ex a * ex b = ex (a + b) := exp_mul_exp_eq_exp_add a b

/-- `2 cosh(h √m / 8) = Σₖ 2 mᵏ h^{2k} / (64ᵏ (2k)!)`. -/
def ch (m : R) : R⟦X⟧ := evenSer fun k => am (2 / (64 ^ k * (2 * k).factorial)) * m ^ k

/-- The series `Σₖ h^{2k} 2/(64ᵏ (2k + 2)!) Σ_{i ≤ k} mⁱ w^{k-i}`, that is
`64 (ch m - ch w)/(h² (m - w))`; it is `σ(u + v) σ(u - v)` at `m = u²`, `w = v²`. -/
def dq (m w : R) : R⟦X⟧ := evenSer fun k =>
  am (2 / (64 ^ k * (2 * k + 2).factorial)) * ∑ i ∈ Finset.range (k + 1), m ^ i * w ^ (k - i)

theorem ch_sq (y : R) : ch (y ^ 2) = ex (am 8⁻¹ * y) + ex (-(am 8⁻¹ * y)) := by
  ext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ch, coeff_evenSer_even, map_add, coeff_ex, coeff_ex, Even.neg_pow (even_two_mul k),
      ← pow_mul, mul_pow, ← map_pow,
      show (2 : ℚ) / (64 ^ k * (2 * k).factorial) = 8⁻¹ ^ (2 * k) * (1 / (2 * k).factorial) * 2
        by rw [pow_mul, show (8⁻¹ : ℚ) ^ 2 = 64⁻¹ by norm_num, inv_pow]; field_simp]
    simp only [map_mul, map_ofNat]
    ring
  · rw [ch, coeff_evenSer_odd, map_add, coeff_ex, coeff_ex, Odd.neg_pow (odd_two_mul_add_one k)]
    ring

theorem X_sq_mul_dq (m w : R) : X ^ 2 * (C (m - w) * dq m w) = C 64 * (ch m - ch w) := by
  ext n
  rcases n with _ | _ | n
  · simp [ch, evenSer, coeff_X_pow_mul']
  · simp [ch, evenSer, coeff_X_pow_mul']
  rw [show n + 1 + 1 = n + 2 by ring, coeff_X_pow_mul, coeff_C_mul, coeff_C_mul, map_sub]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hg := geom_sum₂_mul m w (k + 1)
    simp only [Nat.add_sub_cancel] at hg
    have hf : ((2 * k + 2).factorial : ℚ) ≠ 0 := by positivity
    rw [dq, ch, ch, show 2 * k + 2 = 2 * (k + 1) by ring, coeff_evenSer_even,
      coeff_evenSer_even, coeff_evenSer_even, mul_left_comm, mul_comm (m - w), hg,
      show 2 * (k + 1) = 2 * k + 2 by ring,
      show (2 : ℚ) / (64 ^ k * (2 * k + 2).factorial) =
        64 * (2 / (64 ^ (k + 1) * (2 * k + 2).factorial)) by rw [pow_succ]; field_simp]
    simp only [map_mul, map_ofNat]
    ring
  · rw [dq, ch, ch, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, coeff_evenSer_odd,
      coeff_evenSer_odd, coeff_evenSer_odd]
    ring

theorem map_expQ (c : ℚ) : map am (expQ c) = ex (am c) := by
  ext n
  rw [coeff_map, coeff_ex, expQ, coeff_mk, div_eq_mul_one_div, map_mul, map_pow]

theorem map_divX (p : ℚ⟦X⟧) : map am (divX p) = divX (map am p) := by
  ext n
  simp [divX]

/-- `2 sinh(x h / 8) = exp(x h/8) - exp(-x h/8)`. -/
def sh (x : R) : R⟦X⟧ := ex (am 8⁻¹ * x) - ex (-(am 8⁻¹ * x))

theorem map_vDiff : map am vDiff = sh (1 : R) := by
  rw [vDiff, map_sub, map_expQ, map_expQ, sh, mul_one, show (-1 / 8 : ℚ) = -8⁻¹ by norm_num,
    one_div, map_neg]

theorem constantCoeff_sh (x : R) : constantCoeff (sh x) = 0 := by
  rw [sh, map_sub, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_ex, coeff_ex]
  simp

theorem constantCoeff_divX_vDiff : constantCoeff (divX vDiff) = 4⁻¹ := by
  simp [divX, vDiff, expQ]
  norm_num

/-- `cosh(a + b) - cosh(a - b) = 2 sinh a sinh b` at `a = x h/8`, `b = h/8`. -/
theorem ch_sub_ch (x : R) : ch ((x + 1) ^ 2) - ch ((x - 1) ^ 2) = sh x * sh 1 := by
  rw [sh, sh, sub_mul, mul_sub, mul_sub, ex_mul_ex, ex_mul_ex, ex_mul_ex, ex_mul_ex, ch_sq, ch_sq,
    show am 8⁻¹ * x + am 8⁻¹ * 1 = am 8⁻¹ * (x + 1) by ring,
    show am 8⁻¹ * x + -(am 8⁻¹ * 1) = am 8⁻¹ * (x - 1) by ring,
    show -(am 8⁻¹ * x) + am 8⁻¹ * 1 = -(am 8⁻¹ * (x - 1)) by ring,
    show -(am 8⁻¹ * x) + -(am 8⁻¹ * 1) = -(am 8⁻¹ * (x + 1)) by ring]
  ring

/-- `h² ((m - W₋) dq(m, W₋) - (m - W₊) dq(m, W₊)) = 64 sh(x) sh(1)`, `W± = (x ± 1)²`. -/
theorem X_sq_mul_dq_sub (m x : R) :
    X ^ 2 * (C (m - (x - 1) ^ 2) * dq m ((x - 1) ^ 2) -
      C (m - (x + 1) ^ 2) * dq m ((x + 1) ^ 2)) = C 64 * (sh x * sh 1) := by
  rw [mul_sub, X_sq_mul_dq, X_sq_mul_dq, ← ch_sub_ch]
  ring

/-- `(m - w) dq(m, w) + w dq(w, 0) = m dq(m, 0)`. -/
theorem dq_casimir (m w : R) : C (m - w) * dq m w + C w * dq w 0 = C m * dq m 0 := by
  apply X_pow_mul_cancel (k := 2)
  have h1 := X_sq_mul_dq m w
  have h2 := X_sq_mul_dq w 0
  have h3 := X_sq_mul_dq m 0
  rw [sub_zero] at h2 h3
  linear_combination h1 + h2 - h3

end Scalar

open Scalar

variable {R : Type*} [CommRing R] [Algebra ℚ R]

local notation "am" => algebraMap ℚ R

/-- `σ(2) = sinh(h/8)/(h/8) = 4 (v - v⁻¹)/h ∈ ℚ⟦h⟧`, with `σ(x) = sinh(hx/16)/(hx/16)`. -/
def sig2 : ℚ⟦X⟧ := 4 * divX vDiff

theorem constantCoeff_sig2 : constantCoeff sig2 = 1 := by
  rw [sig2, map_mul, constantCoeff_divX_vDiff, map_ofNat]
  norm_num

/-- `sinh(x h/8)/sinh(h/8) ∈ R⟦h⟧`, as `(h⁻¹ sinh(x h/8)) (h⁻¹ sinh(h/8))⁻¹`. -/
def cq (x : R) : R⟦X⟧ := map am (divX vDiff)⁻¹ * divX (sh x)

/-- The deforming factor `Φ(x, μ) = σ(λ + x) σ(λ - x + 2)/σ(2)² = dq(μ, (x - 1)²)/σ(2)²`,
with `μ = (λ + 1)²`: a series in `h` with coefficients in `ℚ[x, μ]`. -/
def phi (x m : R) : R⟦X⟧ := map am (sig2⁻¹ ^ 2) * dq m ((x - 1) ^ 2)

/-- `(μ - (x-1)²) Φ(x) - (μ - (x+1)²) Φ(x+2) = 4 sinh(x h/8)/sinh(h/8)`; this is
`4 (Ψ(x) - Ψ(x + 2))` for `Ψ = A Φ`, `A(x) = (λ + x)(λ - x + 2)/4 = (μ - (x-1)²)/4`,
so that `Ψ(x) - Ψ(x + 2) = sinh(x h/8)/sinh(h/8)`. -/
theorem phi_sub_phi (x m : R) :
    C (m - (x - 1) ^ 2) * phi x m - C (m - (x + 1) ^ 2) * phi (x + 2) m = 4 * cq x := by
  apply X_pow_mul_cancel (k := 2)
  have hm := X_sq_mul_dq_sub m x
  have hs : X * divX (sh x) = sh x := X_mul_divX _ (constantCoeff_sh x)
  have h1 : X * map am (divX vDiff) = sh 1 := by
    rw [map_divX, X_mul_divX _ (by rw [map_vDiff]; exact constantCoeff_sh 1), map_vDiff]
  have hd : map am (divX vDiff) * map am (divX vDiff)⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_divX_vDiff]; norm_num),
      map_one]
  have hu : map am sig2 * map am sig2⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_sig2]; norm_num), map_one]
  have h4 : map am sig2 = 4 * map am (divX vDiff) := by rw [sig2, map_mul, map_ofNat]
  rw [phi, phi, show x + 2 - 1 = x + 1 by ring, cq, map_pow]
  rw [h4] at hu
  have h64 : (C 64 : R⟦X⟧) = 64 := map_ofNat C 64
  rw [h64] at hm
  set d := map am (divX vDiff)
  set di := map am (divX vDiff)⁻¹
  set ui := map am sig2⁻¹
  linear_combination ui ^ 2 * hm - 4 * X * di * hs - 64 * ui ^ 2 * sh x * h1 +
    X * sh x * (16 * ui * hu - 16 * ui * hd + 4 * di * hu)

end UhSl2
