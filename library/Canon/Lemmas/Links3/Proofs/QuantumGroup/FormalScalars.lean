import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumGroup
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Relations
import Canon.Published3.RootSystem.CorootGram

/-!
# Scalars of the quantum group over formal power series

The Gram matrix of the coroots and the inverses of the quantum factorials, from which the R-matrix
and the divided powers of `Canon.FormalQuantumGroup` are formed, are the official ones.

## Main results

* `gramMatrix_eq_corootGram`: the Gram matrix of the simple coroots of a Cartan datum.
* `invFactorial_mul_qFactorial_eq_one`: the inverses of the quantum factorials.
-/

namespace Published3.Links.FormalQuantumGroup

open QuantumGroup Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]

/-- **The Gram matrix of the coroots.**  For the Cartan matrix and the symmetrizers of a Cartan
datum it is the official Gram matrix of the simple coroots. -/
theorem gramMatrix_eq_corootGram {C : CartanDatum I} {d : I → kˣ} (hd : ∀ i, (d i : k) = C.d i) :
    gramMatrix C.toOther.a d = (corootGram C).map (algebraMap ℚ k) := by
  ext i j
  have hi : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hj : (C.d j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos j).ne'
  have hs : (C.cartan i j : ℚ) / C.d j = C.cartan j i / C.d i := by
    rw [div_eq_div_iff hj hi, mul_comm, mul_comm (C.cartan j i : ℚ)]
    exact_mod_cast C.symm i j
  change (C.cartan j i : k) * ((d i)⁻¹ : kˣ) = algebraMap ℚ k ((C.cartan i j : ℚ) / C.d j)
  rw [Units.mul_inv_eq_iff_eq_mul, hs, hd, ← map_natCast (algebraMap ℚ k), ← map_mul,
    div_mul_cancel₀ _ hi, map_intCast]

/-- **The inverse of the quantum factorial.**  It is the inverse of the official quantum factorial
at the parameter `q_i`. -/
theorem invFactorial_mul_qFactorial_eq_one (d : I → kˣ) (i : I) (n : ℕ) :
    invFactorial d i n * QuantumGroup.qFactorial (q d i) n = 1 := by
  rw [← otherQFactorial_eq, invFactorial_mul_qFactorial]

end Published3.Links.FormalQuantumGroup
