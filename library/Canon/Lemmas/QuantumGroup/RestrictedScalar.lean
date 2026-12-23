/-
The relations of the restricted quantum group determine their scalars where the divided powers
do not vanish.
-/
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# Scalars in the relations of the restricted quantum group

In the restricted quantum group at a unit `ζ`, `K_μ E_i^(r) = (ζ ^ ⟨μ, α_i⟩) ^ r E_i^(r) K_μ`.
Over a field, if `E_i^(r)` is not zero then no other scalar satisfies this relation, and the
power `E_i ^ r = [r]! E_i^(r)` is not zero where the quantum factorial is not zero.
-/

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- If `E_i^(r)` is not zero, neither is `E_i^(r) K_μ`, because `K_μ` is invertible. -/
theorem E_mul_K_ne_zero (B : Type*) [CommRing B] (ζ : Bˣ) (i : I) (r : ℕ) (μ : Λ)
    (hE : E R B ζ i r ≠ 0) : E R B ζ i r * K R B ζ μ ≠ 0 := by
  intro h
  refine hE ?_
  have h1 := congrArg (· * K R B ζ (-μ)) h
  simp only [mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one, zero_mul] at h1
  exact h1

variable {F : Type*} [Field F] (ζ : Fˣ)

/-- Over a field, if `E_i^(r)` is not zero and `K_μ E_i^(r) = c E_i^(r) K_μ`, then `c` is the
scalar `(ζ ^ ⟨μ, α_i⟩) ^ r` of the relation. -/
theorem eq_of_K_mul_E_eq_smul (i : I) (r : ℕ) (μ : Λ) (c : F) (hE : E R F ζ i r ≠ 0)
    (h : K R F ζ μ * E R F ζ i r = c • (E R F ζ i r * K R F ζ μ)) :
    c = ((ζ ^ R.pairing i μ : Fˣ) : F) ^ r := by
  rw [K_mul_E] at h
  have h1 : algebraMap F (RestrictedUq R F ζ) (((ζ ^ R.pairing i μ : Fˣ) : F) ^ r - c) *
      (E R F ζ i r * K R F ζ μ) = 0 := by
    rw [map_sub, sub_mul, ← Algebra.smul_def, ← Algebra.smul_def, h, sub_self]
  by_contra hne
  have hne' : ((ζ ^ R.pairing i μ : Fˣ) : F) ^ r - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h2 := congrArg (algebraMap F (RestrictedUq R F ζ)
    (((ζ ^ R.pairing i μ : Fˣ) : F) ^ r - c)⁻¹ * ·) h1
  simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul, mul_zero] at h2
  exact E_mul_K_ne_zero R F ζ i r μ hE h2

/-- Over a field, if `E_i^(r)` is not zero, the power `E_i ^ r` is not zero where the quantum
factorial `[r]!` at `ζ ^ d_i` is not zero. -/
theorem E_one_pow_ne_zero (i : I) (r : ℕ) (hE : E R F ζ i r ≠ 0)
    (h : qFactorial (ζ ^ C.d i) r ≠ 0) : E R F ζ i 1 ^ r ≠ 0 := by
  rw [E_one_pow, Algebra.smul_def]
  intro h0
  have h2 := congrArg (algebraMap F (RestrictedUq R F ζ) (qFactorial (ζ ^ C.d i) r)⁻¹ * ·) h0
  simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ h, map_one, one_mul, mul_zero] at h2
  exact hE h2

end RestrictedUq

end QuantumGroup
