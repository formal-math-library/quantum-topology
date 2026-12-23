import Canon.BraidRep.Homological.GenericVerma
import Canon.Lemmas.BraidRep.GenericVerma.Action
import Canon.Lemmas.YangBaxter.GenericVerma

/-!
# The scalars of the generic Verma module

The proof of the Yang–Baxter equation for the generic Verma module uses scalars `raiseScalar q s m`.
In the official module with the basis `v₀, v₁, …`, the product `F E` multiplies `v_m` by
`raiseScalar q s m / (q - q⁻¹)²`, however the basis vectors are scaled.

## Main result

* `Published3.Links.RaiseScalar.rep_F_mul_E_single`
-/

namespace Published3.Links.RaiseScalar

open QuantumGroup QuantumGroup.GenericVerma YangBaxter

variable {k : Type*} [Field k] (q s : kˣ)

/-- **The scalars of the proof belong to the official module**: `(q - q⁻¹)² F E` multiplies the
basis vector `v_m` by `raiseScalar q s m`. -/
theorem rep_F_mul_E_single (m : ℕ) :
    ((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2 •
        rep q s (Uq.F k q _ 0 * Uq.E k q _ 0) (Finsupp.single m 1) =
      raiseScalar q s m • Finsupp.single m 1 := by
  rw [map_mul, Module.End.mul_apply]
  obtain _ | m := m
  · rw [rep_E_single_zero, map_zero, smul_zero]
    simp [raiseScalar]
  · have h := sub_inv_mul_qInt q ((m + 1 : ℕ) : ℤ)
    rw [rep_E_single_succ, rep_F_single, smul_smul, raiseScalar, ← h, lowerCoeff]
    refine congrArg (· • _) ?_
    rw [show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, Nat.cast_succ]
    by_cases hd : (q : k) - ((q⁻¹ : kˣ) : k) = 0
    · simp only [hd, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    · field_simp

end Published3.Links.RaiseScalar
