import Canon.Other.Proofs.QuantumGroup.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Serre
import Canon.Other.Proofs.Lemmas.QuantumGroup.HopfRelations

/-!
# The relations behind the antiautomorphism of contravariant forms

The elements `q_i⁻¹ K_i⁻¹ F_i`, `q_i⁻¹ K_i E_i` and `K_γ` satisfy the defining relations of the
quantum group in the opposite algebra.
-/

noncomputable section

open MulOpposite

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {k : Type*} [Field k] {q : kˣ}

/-- `q_i⁻¹ K_i⁻¹ F_i` rewritten with the `F` on the left. -/
private lemma qi_inv_smul_K_neg_mul_F (i : I) :
    (((q ^ D.d i)⁻¹ : kˣ) : k) • ((K (-R.root i) : QuantumGroup R q) * F i) =
      F i * (((q ^ D.d i : kˣ) : k) • K (-R.root i)) := by
  rw [K_neg_root_mul_F, D.a_self, smul_smul, mul_smul_comm, ← Units.val_mul, ← zpow_neg_one,
    ← zpow_add, show (-1 : ℤ) + 2 = 1 by norm_num, zpow_one]

/-- `q_i⁻¹ K_i E_i` rewritten with the `E` on the left. -/
private lemma qi_inv_smul_Ki_mul_E (i : I) :
    (((q ^ D.d i)⁻¹ : kˣ) : k) • ((Ki i : QuantumGroup R q) * E i) =
      E i * (((q ^ D.d i : kˣ) : k) • Ki i) := by
  rw [Ki_mul_E, D.a_self, smul_smul, mul_smul_comm, ← Units.val_mul, ← zpow_neg_one,
    ← zpow_add, show (-1 : ℤ) + 2 = 1 by norm_num, zpow_one]

/-- The elements prescribed for the antiautomorphism satisfy the defining relations in the
opposite algebra. -/
theorem contravariant_rel ⦃a b : (QuantumGroup R q)ᵐᵒᵖ⦄
    (h : R.QuantumGroupRel q
      (fun i => op ((((q ^ D.d i)⁻¹ : kˣ) : k) • ((K (-R.root i) : QuantumGroup R q) * F i)))
      (fun i => op ((((q ^ D.d i)⁻¹ : kˣ) : k) • ((Ki i : QuantumGroup R q) * E i)))
      (fun γ => op (K γ : QuantumGroup R q)) a b) : a = b := by
  cases h with
  | K_zero => simp
  | K_add γ δ => simp [← op_mul, K_mul_K, add_comm]
  | K_mul_E γ i =>
    simp only [← op_mul, ← op_smul, op_inj, smul_mul_assoc, mul_smul_comm]
    rw [smul_comm]
    congr 1
    rw [← mul_assoc (K γ), K_comm γ, mul_assoc (K (-R.root i)) (K γ), K_mul_F γ, mul_smul_comm,
      smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul,
      mul_assoc]
  | K_mul_F γ i =>
    simp only [← op_mul, ← op_smul, op_inj, smul_mul_assoc, mul_smul_comm, Ki_eq]
    rw [smul_comm]
    congr 1
    rw [← mul_assoc (K γ), K_comm γ, mul_assoc (K (R.root i)) (K γ), K_mul_E γ, mul_smul_comm,
      smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul,
      mul_assoc]
  | E_mul_F_self i =>
    simp only [qi_inv_smul_K_neg_mul_F, qi_inv_smul_Ki_mul_E, ← op_mul, ← op_sub, ← op_smul,
      op_inj, mul_smul_comm, smul_mul_assoc, smul_smul]
    have h₁ : (E i : QuantumGroup R q) * Ki i * (F i * K (-R.root i)) =
        (((q ^ D.d i) ^ (-2 : ℤ) : kˣ) : k) • (E i * F i) := by
      rw [mul_assoc, ← mul_assoc (Ki i), Ki_mul_F, smul_mul_assoc, mul_smul_comm, D.a_self,
        mul_assoc (F i), Ki_mul_K_neg, mul_one]
    have h₂ : (F i : QuantumGroup R q) * K (-R.root i) * (E i * Ki i) =
        (((q ^ D.d i) ^ (-2 : ℤ) : kˣ) : k) • (F i * E i) := by
      rw [mul_assoc, ← mul_assoc (K (-R.root i)), K_neg_root_mul_E, smul_mul_assoc,
        mul_smul_comm, D.a_self, mul_assoc (E i), K_neg_mul_Ki, mul_one]
    have hc : ((q ^ D.d i : kˣ) : k) * ((q ^ D.d i : kˣ) : k) *
        (((q ^ D.d i) ^ (-2 : ℤ) : kˣ) : k) = 1 := by
      rw [← Units.val_mul, ← Units.val_mul, zpow_neg, zpow_two, mul_inv_cancel, Units.val_one]
    rw [h₁, h₂, smul_smul, smul_smul, hc, one_smul, one_smul, E_mul_F_self, Ki_eq]
  | E_mul_F_ne i j hij =>
    simp only [← op_mul, op_inj, smul_mul_assoc, mul_smul_comm, qi_inv_smul_K_neg_mul_F,
      qi_inv_smul_Ki_mul_E, smul_smul]
    rw [mul_comm ((q ^ D.d j : kˣ) : k)]
    congr 1
    calc (E j : QuantumGroup R q) * Ki j * (F i * K (-R.root i))
        = (((q ^ D.d j) ^ (-D.a j i) : kˣ) : k) • (E j * F i * (Ki j * K (-R.root i))) := by
          rw [mul_assoc, ← mul_assoc (Ki j), Ki_mul_F, smul_mul_assoc, mul_smul_comm]
          simp only [mul_assoc]
      _ = (((q ^ D.d i) ^ (-D.a i j) : kˣ) : k) • (F i * E j * (K (-R.root i) * Ki j)) := by
          rw [E_mul_F_of_ne (Ne.symm hij), unit_pow_zpow, unit_pow_zpow, mul_neg, mul_neg,
            D.symmetrizable i j, Ki_eq, K_comm]
      _ = F i * K (-R.root i) * (E j * Ki j) := by
          rw [mul_assoc (F i) (K (-R.root i)), ← mul_assoc (K (-R.root i)) (E j),
            K_neg_root_mul_E, smul_mul_assoc, mul_smul_comm]
          simp only [mul_assoc]
  | serre_E i j hij =>
    simp only [qi_inv_smul_K_neg_mul_F]
    refine serre_op_mul (quantumSerre_F hij) (u := (((q ^ D.d i) ^ D.a i i : kˣ) : k))
      (w := (((q ^ D.d i) ^ D.a i j : kˣ) : k)) ?_ ?_ ?_ ?_
    · simp only [smul_mul_assoc, mul_smul_comm, K_neg_root_mul_F]
      rw [smul_comm]
    · simp only [smul_mul_assoc, mul_smul_comm, K_neg_root_mul_F]
      rw [smul_comm]
    · simp only [smul_mul_assoc, mul_smul_comm, K_neg_root_mul_F, unit_pow_zpow,
        D.symmetrizable i j]
      rw [smul_comm]
    · simp only [smul_mul_assoc, mul_smul_comm, K_comm (-R.root i), smul_smul]
      rw [mul_comm]
  | serre_F i j hij =>
    simp only [qi_inv_smul_Ki_mul_E]
    refine serre_op_mul (quantumSerre_E hij) (u := (((q ^ D.d i) ^ D.a i i : kˣ) : k))
      (w := (((q ^ D.d i) ^ D.a i j : kˣ) : k)) ?_ ?_ ?_ ?_
    · simp only [smul_mul_assoc, mul_smul_comm, Ki_mul_E]
      rw [smul_comm]
    · simp only [smul_mul_assoc, mul_smul_comm, Ki_mul_E]
      rw [smul_comm]
    · simp only [smul_mul_assoc, mul_smul_comm, Ki_mul_E, unit_pow_zpow, D.symmetrizable i j]
      rw [smul_comm]
    · simp only [smul_mul_assoc, mul_smul_comm, Ki_eq, K_comm (R.root i), smul_smul]
      rw [mul_comm]

end Canon.QuantumGroup

end
