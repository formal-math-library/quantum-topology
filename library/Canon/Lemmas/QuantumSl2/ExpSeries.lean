import Mathlib.Algebra.Algebra.Hom
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Exponential series with coefficients in a rational algebra

For an element `w` of an algebra over `ℚ`, not necessarily commutative, and a rational number
`s`, the power series `∑ (sᵏ / k!) wᵏ Xᵏ` is the exponential of `s w X`.  This file has its
addition rule, its image under an algebra map, and the value of the difference quotient
`(exp (s w X) - exp (-s w X)) / X` when the odd powers of `w` all equal `w`.
-/

namespace PowerSeries

variable {W : Type*} [Ring W] [Algebra ℚ W]

/-- Multiplying the power series with coefficients `(s ^ k / k!) • w ^ k` by the one with
coefficients `(t ^ k / k!) • w ^ k` gives the one with coefficients `((s + t) ^ k / k!) • w ^ k`. -/
theorem mk_exp_mul_mk_exp (w : W) (s t : ℚ) :
    ((mk fun k => (s ^ k / k.factorial : ℚ) • w ^ k) * mk fun k => (t ^ k / k.factorial : ℚ) • w ^ k) =
      mk fun k => ((s + t) ^ k / k.factorial : ℚ) • w ^ k := by
  ext k
  have h := congrArg (coeff k) (exp_mul_exp_eq_exp_add (A := ℚ) s t)
  rw [coeff_mul] at h
  simp only [coeff_rescale, coeff_exp, Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [coeff_mul]
  simp only [coeff_mk]
  rw [show (s + t) ^ k / (k.factorial : ℚ) = (s + t) ^ k * (1 / (k.factorial : ℚ)) by ring, ← h,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.1 hp]
  congr 1
  ring

/-- The power series with coefficients `(0 ^ k / k!) • w ^ k` is `1`. -/
theorem mk_exp_zero (w : W) : (mk fun k => ((0 : ℚ) ^ k / k.factorial : ℚ) • w ^ k) = 1 := by
  ext k
  rw [coeff_mk, coeff_one]
  rcases k with _ | k
  · simp
  · simp

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- A homomorphism `ρ` of `ℚ`-algebras, applied to the coefficients, sends the power series with
coefficients `(s ^ k / k!) • w ^ k` to the one with coefficients `(s ^ k / k!) • ρ w ^ k`. -/
theorem map_mk_exp (ρ : W →ₐ[ℚ] A) (w : W) (s : ℚ) :
    map (ρ : W →+* A) (mk fun k => (s ^ k / k.factorial : ℚ) • w ^ k) =
      mk fun k => (s ^ k / k.factorial : ℚ) • ρ w ^ k := by
  ext k
  rw [coeff_map, coeff_mk, coeff_mk, RingHom.coe_coe, map_smul, map_pow]

/-- Applying a homomorphism `ρ` of `ℚ`-algebras to the coefficients of the product of a rational
power series `c` with a power series `a` gives the product of `c` with the image of `a`. -/
theorem map_map_algebraMap_mul (ρ : W →ₐ[ℚ] A) (c : ℚ⟦X⟧) (a : W⟦X⟧) :
    map (ρ : W →+* A) (map (algebraMap ℚ W) c * a) =
      map (algebraMap ℚ A) c * map (ρ : W →+* A) a := by
  rw [map_mul]
  congr 1
  ext k
  rw [coeff_map, coeff_map, coeff_map, RingHom.coe_coe, AlgHom.commutes]

/-- The constant coefficient of the image of `u⁻¹ a`, for a scalar series `u`. -/
theorem constantCoeff_map_algebraMap_inv_mul (ρ : W →ₐ[ℚ] A) (u : ℚ⟦X⟧) (a : W⟦X⟧) :
    constantCoeff (map (ρ : W →+* A) (map (algebraMap ℚ W) u⁻¹ * a)) =
      (constantCoeff u)⁻¹ • ρ (constantCoeff a) := by
  rw [map_map_algebraMap_mul, map_mul, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_map, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, ← Algebra.smul_def, RingHom.coe_coe]

/-- When every odd power of `M` is `M`, the series `exp (s M X) - exp (-s M X)` is `M` times
the scalar series `exp (s X) - exp (-s X)`; this is the statement after division by `X`. -/
theorem mk_coeff_succ_exp_sub_exp (M : A) (hM : ∀ j : ℕ, M ^ (2 * j + 1) = M) (s t : ℚ)
    (hst : t = -s) :
    (mk fun k => coeff (k + 1) ((mk fun k => (s ^ k / k.factorial : ℚ) • M ^ k) -
        mk fun k => (t ^ k / k.factorial : ℚ) • M ^ k)) =
      map (algebraMap ℚ A) (mk fun k => (s ^ (k + 1) - t ^ (k + 1)) / (k + 1).factorial) *
        C M := by
  subst hst
  ext k
  rw [coeff_mk, map_sub, coeff_mk, coeff_mk, coeff_mul_C, coeff_map, coeff_mk,
    ← Algebra.smul_def, ← sub_smul]
  rcases Nat.even_or_odd (k + 1) with h | h
  · rw [Even.neg_pow h, sub_self, zero_smul, sub_self, zero_div, zero_smul]
  · obtain ⟨j, hj⟩ := h
    rw [hj, hM j]
    congr 1
    ring

end PowerSeries
