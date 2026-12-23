import Canon.Other.Proofs.Lemmas.QuantumGroup.HopfRelations

/-!
# Exchanging the generators of a quantum group

The elements `F i`, `E i`, `K (-γ)` satisfy the defining relations of the quantum group at `E i`,
`F i`, `K γ`.
-/

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {k : Type*} [Field k] {q : kˣ}

/-- The exchanged generators satisfy the defining relations. -/
theorem cartanInvolution_rel ⦃a b : QuantumGroup R q⦄
    (h : R.QuantumGroupRel q (F (R := R) (q := q)) E (fun γ => K (-γ)) a b) : a = b := by
  cases h with
  | K_zero => simp
  | K_add γ δ => rw [K_mul_K, neg_add]
  | K_mul_E γ i => rw [K_mul_F, map_neg, mul_neg, neg_neg]
  | K_mul_F γ i => rw [K_mul_E, map_neg, mul_neg]
  | E_mul_F_self i =>
    rw [← neg_sub, E_mul_F_self, Ki_eq, neg_neg, ← smul_neg, neg_sub]
  | E_mul_F_ne i j h => exact (E_mul_F_of_ne h.symm).symm
  | serre_E i j h => exact quantumSerre_F h
  | serre_F i j h => exact quantumSerre_E h

end Canon.QuantumGroup
