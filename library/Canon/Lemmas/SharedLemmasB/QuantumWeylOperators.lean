import Canon.Lemmas.FurtherTheory.QuantumWeyl.LusztigOperator
import Canon.Lemmas.QuantumGroup.LusztigOperator

/-!
# Two of Lusztig's four operators

On an integrable module of a quantum group at a parameter that is no root of unity, Lusztig has
four operators for each index `i`: `T'_{i,e}` and `T''_{i,e}` for `e = 1, -1`, with `T'_{i,e}`
inverse to `T''_{i,-e}`. The generator `T''_{i,-1}` of the quantum Weyl group and the operator
`T'_{i,-1}` differ on the vectors of weight `m` for the index `i` by the factor `(-q_i)^(-m)`.
-/

namespace SharedLemmasB.QuantumWeylOperators

open QuantumGroup QuantumGroup.Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {R : LatticeDatum C Λ} {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

/-- On the vectors with `K_i x = q_i^m x` the operator `T''_{i,-1}` is `(-q_i)^(-m)` times the
operator `T'_{i,-1}`. -/
theorem quantumWeylT_apply_eq_smul_lusztigTInv (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {m : ℤ} {x : M}
    (hx : K k q R (R.root i) • x = (((q ^ C.d i) ^ m : kˣ) : k) • x) :
    quantumWeylT q R M i x = (((-(q ^ C.d i)) ^ (-m) : kˣ) : k) • lusztigTInv q R M i x := by
  let ψ : ℤ → Module.End k M := fun m => (((-(q ^ C.d i)) ^ (-m) : kˣ) : k) • LinearMap.id
  have key : ∀ x, quantumWeylT q R M i x =
      lusztigTInv q R M i (weightwise q R M (fun wt => ψ (wt (R.root i) / (C.d i : ℤ))) x) := by
    refine string_induction_of_iSup_weightSpace hq hsup i hE hF (by simp)
      (fun x y hx hy => by simp only [map_add, hx, hy]) fun N j η hj hEη hKη => ?_
    have hs : ((-(q ^ C.d i)) ^ (-((N : ℤ) - 2 * j)) : kˣ) = (-1) ^ N *
        (q ^ C.d i) ^ (-((N : ℤ) - 2 * j)) := by
      have h1 : Even (2 * ((j : ℤ) - N)) := even_two_mul _
      rw [← neg_one_mul, mul_zpow,
        show ((-1 : kˣ)) ^ (-((N : ℤ) - 2 * j)) = (-1) ^ (2 * ((j : ℤ) - N) + N) by ring_nf,
        zpow_add, h1.neg_one_zpow, one_mul, zpow_natCast]
    rw [FurtherTheory.QuantumWeyl.quantumWeylT_dividedPower_smul hq i hsup hE hF hj hEη hKη,
      weightwise_apply_of_K_root_smul hq hsup i ψ (K_root_smul_dividedPower_F_smul i hKη j),
      LinearMap.smul_apply, LinearMap.map_smul, LinearMap.id_apply,
      lusztigTInv_dividedPower_smul hq hsup i hE hF hj hEη hKη, smul_smul, hs]
    congr 1
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_mul_mul_comm,
      ← pow_add, ← Units.val_mul, ← zpow_add, neg_add]
  rw [key, weightwise_apply_of_K_root_smul hq hsup i ψ hx, LinearMap.smul_apply, map_smul,
    LinearMap.id_apply]

end SharedLemmasB.QuantumWeylOperators
