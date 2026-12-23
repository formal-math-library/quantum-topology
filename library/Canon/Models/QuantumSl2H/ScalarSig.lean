import Canon.Models.QuantumSl2H.ScalarCore
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section

open PowerSeries

namespace UhSl2

namespace Scalar

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

local notation "am" => algebraMap ℚ R

/-- `σ(y) = sinh(h y/16)/(h y/16) = Σₖ y^{2k} h^{2k}/(16^{2k} (2k+1)!)`. -/
def sig (y : R) : R⟦X⟧ :=
  evenSer fun k => am (1 / (16 ^ (2 * k) * (2 * k + 1).factorial)) * y ^ (2 * k)

theorem map_evenSer (f : R →ₐ[ℚ] S) (c : ℕ → R) :
    map (f : R →+* S) (evenSer c) = evenSer fun k => f (c k) := by
  ext n
  simp only [evenSer, coeff_map, coeff_mk]
  split_ifs <;> simp

theorem map_sig (f : R →ₐ[ℚ] S) (y : R) : map (f : R →+* S) (sig y) = sig (f y) := by
  simp [sig, map_evenSer]

theorem map_dq (f : R →ₐ[ℚ] S) (m w : R) :
    map (f : R →+* S) (dq m w) = dq (f m) (f w) := by
  simp [dq, map_evenSer]

theorem X_mul_sig (y : R) :
    X * (C y * sig y) = C 8 * (ex (am 16⁻¹ * y) - ex (-(am 16⁻¹ * y))) := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_X_mul, coeff_C_mul, map_sub, coeff_ex, coeff_ex]
    simp
  rw [coeff_succ_X_mul, coeff_C_mul, coeff_C_mul, map_sub, coeff_ex, coeff_ex]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [sig, coeff_evenSer_even, Odd.neg_pow (by exact odd_two_mul_add_one k), mul_pow,
      ← map_pow, show (8 : R) = am 8 from (map_ofNat am 8).symm,
      show (1 / (16 ^ (2 * k) * (2 * k + 1).factorial) : ℚ) =
        8 * (16⁻¹ ^ (2 * k + 1) * (1 / (2 * k + 1).factorial)) * 2 by
          rw [pow_succ, inv_pow]; field_simp; ring]
    simp only [map_mul, map_ofNat]
    ring
  · rw [sig, coeff_evenSer_odd,
      Even.neg_pow (by exact ⟨k + 1, by ring⟩)]
    ring

theorem ex_sub_mul_ex_sub (a b : R) : (ex a - ex (-a)) * (ex b - ex (-b)) =
    ex (a + b) - ex (a + -b) - (ex (-a + b) - ex (-a + -b)) := by
  rw [sub_mul, mul_sub, mul_sub, ex_mul_ex, ex_mul_ex, ex_mul_ex, ex_mul_ex]

/-- `h² (u² - w²) σ(u + w) σ(u - w) = 64 (ch(u²) - ch(w²))`. -/
theorem X_sq_mul_sig_mul_sig (u w : R) :
    X ^ 2 * (C (u ^ 2 - w ^ 2) * (sig (u + w) * sig (u - w))) =
      C 64 * (ch (u ^ 2) - ch (w ^ 2)) := by
  have h1 := X_mul_sig (u + w)
  have h2 := X_mul_sig (u - w)
  have e : (16⁻¹ : ℚ) = 8⁻¹ * 2⁻¹ := by norm_num
  have h16 : am 16⁻¹ * 2 = am 8⁻¹ := by
    rw [e, map_mul, mul_assoc, ← map_ofNat am 2, ← map_mul, inv_mul_cancel₀ (by norm_num),
      map_one, mul_one]
  have p : (ex (am 16⁻¹ * (u + w)) - ex (-(am 16⁻¹ * (u + w)))) *
      (ex (am 16⁻¹ * (u - w)) - ex (-(am 16⁻¹ * (u - w)))) = ch (u ^ 2) - ch (w ^ 2) := by
    rw [ex_sub_mul_ex_sub, ch_sq, ch_sq,
      show am 16⁻¹ * (u + w) + am 16⁻¹ * (u - w) = am 8⁻¹ * u by rw [← h16]; ring,
      show am 16⁻¹ * (u + w) + -(am 16⁻¹ * (u - w)) = am 8⁻¹ * w by rw [← h16]; ring,
      show -(am 16⁻¹ * (u + w)) + am 16⁻¹ * (u - w) = -(am 8⁻¹ * w) by rw [← h16]; ring,
      show -(am 16⁻¹ * (u + w)) + -(am 16⁻¹ * (u - w)) = -(am 8⁻¹ * u) by rw [← h16]; ring]
    ring
  have h64 : (C 64 : R⟦X⟧) = C 8 * C 8 := by rw [← map_mul]; norm_num
  rw [← p, h64, show u ^ 2 - w ^ 2 = (u + w) * (u - w) by ring, map_mul]
  linear_combination (X * (C (u - w) * sig (u - w))) * h1 +
    (C 8 * (ex (am 16⁻¹ * (u + w)) - ex (-(am 16⁻¹ * (u + w))))) * h2

/-- The universal case of `sig_mul_sig`, in the domain `ℚ[u, w]⟦h⟧`. -/
theorem sig_mul_sig_univ :
    sig (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) *
        sig (MvPolynomial.X 0 - MvPolynomial.X 1) =
      dq (MvPolynomial.X 0 ^ 2) (MvPolynomial.X 1 ^ 2) := by
  set u : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  set w : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  have hX : (X ^ 2 : (MvPolynomial (Fin 2) ℚ)⟦X⟧) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hC : (C (u ^ 2 - w ^ 2) : (MvPolynomial (Fin 2) ℚ)⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    rw [constantCoeff_C, map_zero] at h'
    have := congrArg (MvPolynomial.eval ![1, 0]) h'
    simp [u, w] at this
  apply mul_left_cancel₀ (mul_ne_zero hX hC)
  rw [mul_assoc, X_sq_mul_sig_mul_sig, mul_assoc, X_sq_mul_dq]

/-- `σ(u + w) σ(u - w) = dq(u², w²)`. -/
theorem sig_mul_sig (u w : R) : sig (u + w) * sig (u - w) = dq (u ^ 2) (w ^ 2) := by
  let f : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] R := MvPolynomial.aeval ![u, w]
  have := congrArg (map (f : MvPolynomial (Fin 2) ℚ →+* R)) sig_mul_sig_univ
  rw [map_mul, map_sig, map_sig, map_dq] at this
  simpa [f] using this

end Scalar

open Scalar

variable {R : Type*} [CommRing R] [Algebra ℚ R]

local notation "am" => algebraMap ℚ R

theorem map_sig2 : map am sig2 = sig (2 : R) := by
  have h1 := X_mul_sig (2 : R)
  have h16 : am 16⁻¹ * 2 = am 8⁻¹ * 1 := by
    rw [show (16⁻¹ : ℚ) = 8⁻¹ * 2⁻¹ by norm_num, map_mul, mul_assoc, ← map_ofNat am 2,
      ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  rw [h16, ← sh] at h1
  have h2 : X * map am (divX vDiff) = sh 1 := by
    rw [map_divX, X_mul_divX _ (by rw [map_vDiff]; exact constantCoeff_sh 1), map_vDiff]
  have h4 : map am sig2 = 4 * map am (divX vDiff) := by rw [sig2, map_mul, map_ofNat]
  have hc : C (am 2⁻¹) * C 2 = (1 : R⟦X⟧) := by
    rw [← map_mul, ← map_ofNat am 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, map_one]
  have h8 : (C 8 : R⟦X⟧) = 8 := map_ofNat C 8
  have h2' : (C 2 : R⟦X⟧) = 2 := map_ofNat C 2
  apply X_mul_cancel
  rw [h8] at h1
  linear_combination X * h4 + 4 * h2 + X * sig 2 * hc - C (am 2⁻¹) * h1 - 4 * sh 1 * hc +
    4 * sh 1 * C (am 2⁻¹) * h2'

/-- `Φ(x) = σ(λ + x) σ(λ - x + 2)/σ(2)²`. -/
def phiL (x l : R) : R⟦X⟧ := map am (sig2⁻¹ ^ 2) * (sig (l + x) * sig (l - x + 2))

/-- `Φ` depends on `λ` only through `μ = (λ + 1)²`. -/
theorem phiL_eq (x l : R) : phiL x l = phi x ((l + 1) ^ 2) := by
  rw [phiL, phi, ← sig_mul_sig, show l + 1 + (x - 1) = l + x by ring,
    show l + 1 - (x - 1) = l - x + 2 by ring]

/-- `Φ` is invariant under `λ ↦ -λ - 2`. -/
theorem phiL_neg (x l : R) : phiL x (-l - 2) = phiL x l := by
  rw [phiL_eq, phiL_eq, show (-l - 2 + 1) ^ 2 = (l + 1) ^ 2 by ring]

theorem C_inv_four_mul : C (am 4⁻¹) * 4 = (1 : R⟦X⟧) := by
  rw [← map_ofNat C 4, ← map_mul, ← map_ofNat am 4, ← map_mul, inv_mul_cancel₀ (by norm_num),
    map_one, map_one]

/-- `Ψ(x) - Ψ(x + 2) = sinh(x h/8)/sinh(h/8)` for `Ψ = A Φ`,
`A(x) = (λ + x)(λ - x + 2)/4`. -/
theorem psi_sub_psi (x l : R) :
    C (am 4⁻¹ * ((l + x) * (l - x + 2))) * phiL x l -
      C (am 4⁻¹ * ((l + (x + 2)) * (l - (x + 2) + 2))) * phiL (x + 2) l = cq x := by
  have h := phi_sub_phi x ((l + 1) ^ 2)
  rw [phiL_eq, phiL_eq, show (l + x) * (l - x + 2) = (l + 1) ^ 2 - (x - 1) ^ 2 by ring,
    show (l + (x + 2)) * (l - (x + 2) + 2) = (l + 1) ^ 2 - (x + 1) ^ 2 by ring, map_mul, map_mul]
  linear_combination C (am 4⁻¹) * h + cq x * C_inv_four_mul (R := R)

theorem constantCoeff_dq (m w : R) : constantCoeff (dq m w) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 2 * 0 by rfl, dq, coeff_evenSer_even]
  norm_num

theorem constantCoeff_map_sig2_inv : constantCoeff (map am (sig2⁻¹ ^ 2)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    map_pow, constantCoeff_inv, constantCoeff_sig2]
  simp

/-- `Φ ≡ 1` mod `h`. -/
theorem constantCoeff_phi (x m : R) : constantCoeff (phi x m) = 1 := by
  rw [phi, map_mul, constantCoeff_map_sig2_inv, constantCoeff_dq, one_mul]

/-- `Φ` is a unit of `R⟦h⟧`. -/
theorem isUnit_phi (x m : R) : IsUnit (phi x m) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_phi]
  exact isUnit_one

/-- `(sinh(h y/16)/sinh(h/8))² = y² σ(y)²/(4 σ(2)²)`, as `y² dq(y², 0)/(4 σ(2)²)`. -/
def sq (y : R) : R⟦X⟧ := C (am 4⁻¹ * y ^ 2) * (map am (sig2⁻¹ ^ 2) * dq (y ^ 2) 0)

theorem sq_eq_sig (y : R) :
    sq y = C (am 4⁻¹ * y ^ 2) * (map am (sig2⁻¹ ^ 2) * sig y ^ 2) := by
  rw [sq, pow_two (sig y), show sig y * sig y = sig (y + 0) * sig (y - 0) by simp,
    sig_mul_sig]
  simp

/-- `G(μ) = μ σ(λ + 1)²/(4 σ(2)²)`, as `μ dq(μ, 0)/(4 σ(2)²)`: the eigenvalue of the quantum
Casimir. -/
def gSer (m : R) : R⟦X⟧ := C (am 4⁻¹ * m) * (map am (sig2⁻¹ ^ 2) * dq m 0)

theorem gSer_eq_sig (l : R) : gSer ((l + 1) ^ 2) =
    C (am 4⁻¹ * (l + 1) ^ 2) * (map am (sig2⁻¹ ^ 2) * sig (l + 1) ^ 2) := by
  rw [gSer, ← sq, sq_eq_sig]

/-- `G ≡ μ/4` mod `h`. -/
theorem constantCoeff_gSer (m : R) : constantCoeff (gSer m) = am 4⁻¹ * m := by
  rw [gSer, map_mul, constantCoeff_C, map_mul, constantCoeff_map_sig2_inv, constantCoeff_dq,
    mul_one, mul_one]

/-- The scalar quantum Casimir: `A(x + 2) Φ(x + 2) + (sinh(h(x+1)/16)/sinh(h/8))² = G(μ)`,
with `A(x + 2) = (μ - (x + 1)²)/4`. -/
theorem casimir_scalar (x m : R) :
    C (am 4⁻¹ * (m - (x + 1) ^ 2)) * phi (x + 2) m + sq (x + 1) = gSer m := by
  have h := dq_casimir m ((x + 1) ^ 2)
  rw [phi, sq, gSer, show x + 2 - 1 = x + 1 by ring, map_mul, map_mul, map_mul]
  linear_combination (C (am 4⁻¹) * map am (sig2⁻¹ ^ 2)) * h

end UhSl2
