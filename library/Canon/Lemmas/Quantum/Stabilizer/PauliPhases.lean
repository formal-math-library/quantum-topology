import Canon.Lemmas.Quantum.PauliProduct

/-!
# Phases of products of Pauli strings

The operators `i ^ a • X(x) Z(z)`, for a natural number `a` and bit patterns `x` and `z`, contain
the identity and are closed under products and adjoints, and each of them is unitary. These facts
make them a group, the Pauli group of the register.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sign is an even power of `i`. -/
theorem exists_bitSign_eq_I_pow (t : ZMod 2) : ∃ a : ℕ, bitSign t = Complex.I ^ a := by
  rcases bit_eq_zero_or_one t with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨2, by simp [bitSign_one]⟩

/-- The product of two operators `i ^ a • X(x) Z(z)` is again of this form, with the bit patterns
added. -/
theorem exists_I_pow_smul_pauliString_mul (a a' : ℕ) (x z x' z' : ι → ZMod 2) :
    ∃ b : ℕ, (Complex.I ^ a • (pauliXString x * pauliZString z)) *
        (Complex.I ^ a' • (pauliXString x' * pauliZString z')) =
      Complex.I ^ b • (pauliXString (x + x') * pauliZString (z + z')) := by
  obtain ⟨s, hs⟩ := exists_bitSign_eq_I_pow (z ⬝ᵥ x')
  refine ⟨a + a' + s, ?_⟩
  change (Complex.I ^ a • pauliString x z) * (Complex.I ^ a' • pauliString x' z') =
    Complex.I ^ (a + a' + s) • pauliString (x + x') (z + z')
  rw [smul_mul_smul_comm, pauliString_mul, hs, smul_smul, pow_add, pow_add]

/-- The adjoint of an operator `i ^ a • X(x) Z(z)` is of this form, with the same bit patterns. -/
theorem exists_star_I_pow_smul_pauliString (a : ℕ) (x z : ι → ZMod 2) :
    ∃ b : ℕ, star (Complex.I ^ a • (pauliXString x * pauliZString z)) =
      Complex.I ^ b • (pauliXString x * pauliZString z) := by
  obtain ⟨s, hs⟩ := exists_bitSign_eq_I_pow (z ⬝ᵥ x)
  refine ⟨3 * a + s, ?_⟩
  have hI : star (Complex.I ^ a) = Complex.I ^ (3 * a) := by
    rw [star_pow, pow_mul]
    congr 1
    simp [pow_succ]
  rw [star_smul, star_mul, star_pauliXString, star_pauliZString, pauliZString_mul_pauliXString, hI,
    smul_smul, pow_add, ← hs]
  rfl

/-- A product of an `x`-string and a `z`-string is unitary. -/
theorem pauliXString_mul_pauliZString_mem_unitary (x z : ι → ZMod 2) :
    pauliXString x * pauliZString z ∈
      unitary (EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) := by
  refine mul_mem ?_ ?_
  · rw [Unitary.mem_iff, star_pauliXString, pauliXString_mul_self]
    exact ⟨rfl, rfl⟩
  · rw [Unitary.mem_iff, star_pauliZString, pauliZString_mul_self]
    exact ⟨rfl, rfl⟩

end Quantum
