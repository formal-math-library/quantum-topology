/-
The pairing of a root with the Weyl vector.
-/
import Canon.Lemmas.RootSystem.PositiveRoots

/-!
# The pairing of a root with the Weyl vector

The pairing of a root of a datum of finite type with the Weyl vector is not zero.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- For a root `β` of a datum of finite type the pairing `(β, ρ)` with the Weyl vector is not
zero: it is the sum of the numbers `β i * d i`, which all have the sign of `β`. -/
theorem IsFiniteType.form_rho_ne_zero (hC : C.IsFiniteType) {β : I → ℤ} (hβ : β ∈ C.roots) :
    C.form β C.rho ≠ 0 := by
  rcases hC.nonneg_or_nonpos_of_mem_roots hβ with h | h
  · exact (C.form_pos h (ne_zero_of_mem_roots hβ) fun _ => Int.one_pos).ne'
  · have h1 : 0 < C.form (-β) C.rho :=
      C.form_pos (neg_nonneg.2 h) (neg_ne_zero.2 (ne_zero_of_mem_roots hβ)) fun _ => Int.one_pos
    rw [form_neg_left] at h1
    omega

end QuantumGroup.CartanDatum
