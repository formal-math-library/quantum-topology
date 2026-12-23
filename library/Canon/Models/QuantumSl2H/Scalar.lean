import Canon.Models.QuantumSl2H.ScalarInv

noncomputable section

open PowerSeries

namespace UhSl2

open Scalar

variable {R : Type*} [CommRing R] [Algebra ℚ R]

local notation "am" => algebraMap ℚ R

theorem four_mul_inv_four : (4 : R) * am 4⁻¹ = 1 := by
  rw [← map_ofNat am 4, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]

/-- The identity in terms of the Casimir `c` (`μ = 4c + 1`): with `ef = fe + H` and
`fe = c - H(H + 2)/4`, `(c - x(x+2)/4 + x) Φ(x) - (c - x(x+2)/4) Φ(x + 2) =
sinh(hx/8)/sinh(h/8)`. -/
theorem phi_sub_phi_casimir (x c : R) :
    C (c - am 4⁻¹ * (x * (x + 2)) + x) * phi x (4 * c + 1) -
      C (c - am 4⁻¹ * (x * (x + 2))) * phi (x + 2) (4 * c + 1) = cq x := by
  have h4 := four_mul_inv_four (R := R)
  have h := phi_sub_phi x (4 * c + 1)
  rw [show 4 * c + 1 - (x - 1) ^ 2 = 4 * (c - am 4⁻¹ * (x * (x + 2)) + x) by
      linear_combination (x * (x + 2)) * h4,
    show 4 * c + 1 - (x + 1) ^ 2 = 4 * (c - am 4⁻¹ * (x * (x + 2))) by
      linear_combination (x * (x + 2)) * h4, map_mul, map_mul, map_ofNat C 4] at h
  linear_combination C (am 4⁻¹) * h - (C (c - am 4⁻¹ * (x * (x + 2)) + x) * phi x (4 * c + 1) -
    C (c - am 4⁻¹ * (x * (x + 2))) * phi (x + 2) (4 * c + 1) - cq x) * C_inv_four_mul (R := R)

/-- The scalar quantum Casimir in terms of `c`: `(c - x(x+2)/4) Φ(x + 2) +
(sinh(h(x+1)/16)/sinh(h/8))² = G(4c + 1)`. -/
theorem casimir_scalar_c (x c : R) :
    C (c - am 4⁻¹ * (x * (x + 2))) * phi (x + 2) (4 * c + 1) + sq (x + 1) =
      gSer (4 * c + 1) := by
  have h4 : am 4⁻¹ * 4 = 1 := by rw [mul_comm]; exact four_mul_inv_four
  rw [← casimir_scalar x (4 * c + 1),
    show am 4⁻¹ * (4 * c + 1 - (x + 1) ^ 2) = c - am 4⁻¹ * (x * (x + 2)) by
      linear_combination c * h4]

/-- `sinh(hx/8)/sinh(h/8)` is sent to `(K - K⁻¹)/(v - v⁻¹)` by a map `R → U(sl₂)` with
`x ↦ H`. -/
theorem map_cq (i : R →ₐ[ℚ] U) (x : R) (hx : i x = UniversalEnvelopingAlgebra.ι ℚ hL) :
    map (i : R →+* U) (cq x) = cartanQuotient := by
  have hdiv : ∀ p : R⟦X⟧, map (i : R →+* U) (divX p) = divX (map (i : R →+* U) p) :=
    fun p => by ext n; simp [divX]
  have hex : ∀ c : ℚ, map (i : R →+* U) (ex (am c * x)) = expH c := fun c => by
    ext n
    rw [coeff_map, coeff_ex, expH, coeff_mk]
    simp only [AlgHom.coe_toRingHom, map_mul, map_pow, AlgHom.commutes, hx]
    rw [← Algebra.smul_def, smul_pow, ← Algebra.commutes, ← Algebra.smul_def, smul_smul]
    congr 1
    ring
  rw [cq, map_mul, hdiv, sh, map_sub, show -(am 8⁻¹ * x) = am (-8⁻¹) * x by rw [map_neg, neg_mul],
    hex, hex, cartanQuotient, Algebra.smul_def, show (8⁻¹ : ℚ) = 1 / 8 by norm_num,
    show (-(1 / 8) : ℚ) = -1 / 8 by norm_num]
  congr 1
  change _ = map (algebraMap ℚ U) _
  rw [← RingHom.comp_apply (map (i : R →+* U)), ← map_comp, AlgHom.comp_algebraMap]

end UhSl2
