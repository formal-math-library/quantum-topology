/-
The commutators of the Chevalley generators of `D_q(𝔟)`.
-/
import Canon.QuantumGroup.BorelDouble.Chevalley
import Canon.Lemmas.QuantumGroup.BorelDouble.Triangular

/-!
# The commutators of the Chevalley generators

* `QuantumGroup.BorelDouble.chevalleyE_mul_chevalleyF_sub`:
  `[E i, F j] = δ i j (K i - K' i) / (q - q⁻¹)`.
-/

namespace QuantumGroup.BorelDouble

variable {k : Type*} [Field k] (q : kˣ) {n : ℕ}

/-- The Chevalley generators of the double of a quantum Borel subalgebra have the usual commutators
`[E i, F j] = δ i j (K i - K' i) / (q - q⁻¹)`. -/
theorem chevalleyE_mul_chevalleyF_sub (i j : Fin n) :
    chevalleyE k q n i * chevalleyF k q n j - chevalleyF k q n j * chevalleyE k q n i =
      if i = j then ((q : k) - (q⁻¹ : kˣ))⁻¹ • (K k q n i - K' k q n i) else 0 := by
  simp only [chevalleyE, chevalleyF, smul_mul_smul_comm, ← smul_sub]
  split_ifs with h
  · subst h
    have hEF := mk_eq_of_rel (.E_F (k := k) (q := q) i)
    simp only [map_sub, map_mul, map_smul] at hEF
    have hq := mul_self_mul_inv ((q : k) - (q⁻¹ : kˣ))⁻¹
    rw [inv_inv] at hq
    rw [E, F, hEF, smul_smul, hq, K, K']
  · have hEF := mk_eq_of_rel (.E_F_ne (k := k) (q := q) i j h)
    rw [map_mul, map_mul] at hEF
    rw [E, F, hEF, sub_self, smul_zero]

end QuantumGroup.BorelDouble
