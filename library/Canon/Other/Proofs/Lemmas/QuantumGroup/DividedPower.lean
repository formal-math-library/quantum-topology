import Canon.Other.Proofs.QuantumGroup.DividedPower
import Canon.Other.Proofs.QuantumGroup.Hopf
import Canon.Other.Proofs.Lemmas.QuantumGroup.QCommutingPower
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Module

/-!
# Identities of divided powers

Coproduct and antipode of divided powers, the commutation formula between `E^(m)` and `F^(n)`
and the consequence that a subring with all divided powers and all `K γ` contains the binomial
elements `[K; c; t]`.
-/

noncomputable section

open TensorProduct LaurentPolynomial

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {k : Type*} [Field k] {q : kˣ} (i : I)

lemma K_zsmul_mul_E (n : ℤ) : (K (n • R.root i) : QuantumGroup R q) * E i =
    (((q ^ D.d i) ^ (2 * n) : kˣ) : k) • (E i * K (n • R.root i)) := by
  rw [K_mul_E, map_smul, R.coroot_root, D.a_self, ← zpow_natCast, ← zpow_mul, smul_eq_mul]
  congr 3
  ring

lemma K_zsmul_mul_F (n : ℤ) : (K (n • R.root i) : QuantumGroup R q) * F i =
    (((q ^ D.d i) ^ (-2 * n) : kˣ) : k) • (F i * K (n • R.root i)) := by
  rw [K_mul_F, map_smul, R.coroot_root, D.a_self, ← zpow_natCast, ← zpow_mul, smul_eq_mul]
  congr 3
  ring

lemma E_mul_K_zsmul (n : ℤ) : (E i : QuantumGroup R q) * K (n • R.root i) =
    (((q ^ D.d i) ^ (-2 * n) : kˣ) : k) • (K (n • R.root i) * E i) := by
  rw [K_zsmul_mul_E, smul_smul, ← Units.val_mul, ← zpow_add]
  simp

lemma Ki_pow (n : ℕ) : (Ki i : QuantumGroup R q) ^ n = K ((n : ℤ) • R.root i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Ki_eq, K_mul_K]; congr 1; push_cast; module

lemma K_neg_pow (n : ℕ) : (K (-R.root i) : QuantumGroup R q) ^ n = K ((-(n : ℤ)) • R.root i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, K_mul_K]; congr 1; push_cast; module

/-- All positive powers of `q_i` differ from one. -/
def ParameterIsGeneric (q : kˣ) (i : I) (D : CartanDatum I) : Prop :=
  ∀ n : ℤ, n ≠ 0 → (q ^ D.d i) ^ n ≠ 1

variable {i} (hq : ParameterIsGeneric q i D)
include hq

lemma qGap_ne_zero {n : ℤ} (hn : n ≠ 0) :
    (((q ^ D.d i) ^ n : kˣ) : k) - (((q ^ D.d i) ^ (-n) : kˣ) : k) ≠ 0 := fun h => by
  refine hq (2 * n) (by omega) ?_
  rw [show 2 * n = n + n by ring, zpow_add]
  nth_rw 2 [Units.ext (sub_eq_zero.1 h)]
  rw [← zpow_add, add_neg_cancel, zpow_zero]

lemma qNat_ne_zero (n : ℕ) : qNat (q ^ D.d i) (n + 1) ≠ 0 := fun h => by
  have := sub_inv_mul_qNat (q ^ D.d i) (n + 1)
  rw [h, mul_zero] at this
  exact qGap_ne_zero hq (by omega) this.symm

lemma qFactorial_ne_zero : ∀ n : ℕ, qFactorial (q ^ D.d i) n ≠ 0
  | 0 => by simp [qFactorial_zero]
  | n + 1 => by
    rw [qFactorial_succ]
    exact mul_ne_zero (qFactorial_ne_zero n) (qNat_ne_zero hq n)

omit hq

lemma parameterIsGeneric_qVar (i : I) : ParameterIsGeneric qVar i D := fun n hn h => by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_zero qVar] at h
  rcases mul_eq_zero.1 (qVar_zpow_injective h) with h' | h'
  · exact (D.d_pos i).ne' (by exact_mod_cast h')
  · exact hn h'

lemma comul_dividedE (n : ℕ) :
    Coalgebra.comul (R := RatFunc ℚ) (dividedE i n : QuantumGroup R qVar) =
      ∑ j ∈ Finset.range (n + 1),
        (((qVar ^ D.d i) ^ (-((j : ℤ) * ((n : ℤ) - j))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((dividedE i j : QuantumGroup R qVar) ⊗ₜ[RatFunc ℚ]
          (K ((j : ℤ) • R.root i) * dividedE i (n - j))) := by
  have h : ((1 : QuantumGroup R qVar) ⊗ₜ[RatFunc ℚ] (E i : QuantumGroup R qVar)) *
      (E i ⊗ₜ[RatFunc ℚ] Ki i) =
      (((qVar ^ D.d i) ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((E i ⊗ₜ[RatFunc ℚ] Ki i) * (1 ⊗ₜ[RatFunc ℚ] E i)) := by
    have e := E_mul_K_zsmul (R := R) (q := qVar) i 1
    rw [one_smul, mul_one] at e
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Ki_eq, e, tmul_smul]
  rw [dividedE, map_smul, ← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply,
    comul_E, inv_qFactorial_smul_add_pow _ h n fun m _ =>
      qFactorial_ne_zero (parameterIsGeneric_qVar (D := D) i) m]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [dividedE, Algebra.TensorProduct.tmul_pow, Ki_pow, smul_tmul', tmul_smul]

lemma comul_dividedF (n : ℕ) :
    Coalgebra.comul (R := RatFunc ℚ) (dividedF i n : QuantumGroup R qVar) =
      ∑ j ∈ Finset.range (n + 1),
        (((qVar ^ D.d i) ^ ((j : ℤ) * ((n : ℤ) - j)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((dividedF i j * K ((-((n - j : ℕ) : ℤ)) • R.root i) : QuantumGroup R qVar) ⊗ₜ[RatFunc ℚ]
          dividedF i (n - j)) := by
  have h : ((K (-R.root i) : QuantumGroup R qVar) ⊗ₜ[RatFunc ℚ] (F i : QuantumGroup R qVar)) *
      (F i ⊗ₜ[RatFunc ℚ] 1) =
      ((((qVar ^ D.d i)⁻¹) ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((F i ⊗ₜ[RatFunc ℚ] 1) * (K (-R.root i) ⊗ₜ[RatFunc ℚ] F i)) := by
    have e := K_zsmul_mul_F (R := R) (q := qVar) i (-1)
    rw [neg_one_smul] at e
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, e, smul_tmul', inv_zpow',
      neg_neg]
    norm_num
  have hf : ∀ m, qFactorial (qVar ^ D.d i)⁻¹ m ≠ 0 := fun m => by
    rw [qFactorial_inv]; exact qFactorial_ne_zero (parameterIsGeneric_qVar (D := D) i) m
  rw [dividedF, map_smul, ← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply,
    comul_F, ← qFactorial_inv, inv_qFactorial_smul_add_pow _ h n fun m _ => hf m]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [dividedF, qFactorial_inv, Algebra.TensorProduct.tmul_pow, K_neg_pow, smul_tmul', tmul_smul,
    inv_zpow']

lemma E_mul_K_neg_pow : ∀ n : ℕ, ((E i : QuantumGroup R qVar) * K (-R.root i)) ^ n =
    (((qVar ^ D.d i) ^ (-((n : ℤ) * ((n : ℤ) - 1))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      (E i ^ n * K ((-(n : ℤ)) • R.root i))
  | 0 => by simp
  | n + 1 => by
    have e := K_zsmul_mul_E (R := R) (q := qVar) i (-(n : ℤ))
    rw [pow_succ, E_mul_K_neg_pow n, smul_mul_assoc, mul_assoc (E i ^ n), ← mul_assoc (K _),
      e, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add, mul_assoc (E i),
      K_mul_K, ← mul_assoc, ← pow_succ]
    congr 1
    · congr 2; push_cast; ring
    · congr 2; push_cast; module

lemma Ki_mul_F_pow : ∀ n : ℕ, ((Ki i : QuantumGroup R qVar) * F i) ^ n =
    (((qVar ^ D.d i) ^ ((n : ℤ) * ((n : ℤ) - 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      (K ((n : ℤ) • R.root i) * F i ^ n)
  | 0 => by simp
  | n + 1 => by
    have e : (F i : QuantumGroup R qVar) * K ((n : ℤ) • R.root i) =
        (((qVar ^ D.d i) ^ (2 * (n : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          (K ((n : ℤ) • R.root i) * F i) := by
      rw [K_zsmul_mul_F, smul_smul, ← Units.val_mul, ← zpow_add]
      simp
    rw [pow_succ', Ki_mul_F_pow n, mul_smul_comm, mul_assoc (Ki i), ← mul_assoc (F i),
      e, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add,
      mul_assoc (K ((n : ℤ) • R.root i)), ← mul_assoc (Ki i), Ki_eq, K_mul_K, ← pow_succ']
    congr 1
    · congr 2; push_cast; ring
    · congr 2; push_cast; module

lemma antipode_dividedE (n : ℕ) : HopfAlgebra.antipode (RatFunc ℚ)
    (dividedE i n : QuantumGroup R qVar) =
    ((-1 : RatFunc ℚ) ^ n *
      (((qVar ^ D.d i) ^ (-((n : ℤ) * ((n : ℤ) - 1))) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
      (dividedE i n * K ((-(n : ℤ)) • R.root i)) := by
  have h : HopfAlgebra.antipode (RatFunc ℚ) ((E i : QuantumGroup R qVar) ^ n) =
      (-(E i * K (-R.root i))) ^ n := by
    change (antipodeHom R qVar (E i ^ n)).unop = _
    rw [map_pow, MulOpposite.unop_pow, show (antipodeHom R qVar (E i)).unop =
      HopfAlgebra.antipode (RatFunc ℚ) (E i : QuantumGroup R qVar) from rfl, antipode_E]
  rw [dividedE, map_smul, h, neg_pow, E_mul_K_neg_pow]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  rcases Nat.even_or_odd n with hn | hn <;> simp [hn.neg_one_pow] <;> ring_nf

lemma antipode_dividedF (n : ℕ) : HopfAlgebra.antipode (RatFunc ℚ)
    (dividedF i n : QuantumGroup R qVar) =
    ((-1 : RatFunc ℚ) ^ n *
      (((qVar ^ D.d i) ^ ((n : ℤ) * ((n : ℤ) - 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
      (K ((n : ℤ) • R.root i) * dividedF i n) := by
  have h : HopfAlgebra.antipode (RatFunc ℚ) ((F i : QuantumGroup R qVar) ^ n) =
      (-(Ki i * F i)) ^ n := by
    change (antipodeHom R qVar (F i ^ n)).unop = _
    rw [map_pow, MulOpposite.unop_pow, show (antipodeHom R qVar (F i)).unop =
      HopfAlgebra.antipode (RatFunc ℚ) (F i : QuantumGroup R qVar) from rfl, antipode_F]
  rw [dividedF, map_smul, h, neg_pow, Ki_mul_F_pow]
  simp only [mul_smul_comm, smul_smul]
  rcases Nat.even_or_odd n with hn | hn <;> simp [hn.neg_one_pow] <;> ring_nf

/-- `p^a T - p^(-a) T⁻¹`. -/
private def bracket (p : (RatFunc ℚ)ˣ) (a : ℤ) : (RatFunc ℚ)[T;T⁻¹] :=
  LaurentPolynomial.C ((p ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) * T 1 -
    LaurentPolynomial.C ((p ^ (-a) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * T (-1)

private def gap (p : (RatFunc ℚ)ˣ) (a : ℤ) : RatFunc ℚ :=
  ((p ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((p ^ (-a) : (RatFunc ℚ)ˣ) : RatFunc ℚ)

/-- The binomial element as a Laurent polynomial in the variable `T = K_i`. -/
private def binomPoly (p : (RatFunc ℚ)ˣ) (c : ℤ) (t : ℕ) : (RatFunc ℚ)[T;T⁻¹] :=
  ∏ s ∈ Finset.range t, LaurentPolynomial.C (gap p ((s : ℤ) + 1))⁻¹ * bracket p (c - s)

variable (R) (i) in
/-- Substitution of `K_i` for the variable. -/
private def atKi : (RatFunc ℚ)[T;T⁻¹] →ₐ[RatFunc ℚ] QuantumGroup R qVar :=
  AddMonoidAlgebra.lift (RatFunc ℚ) (QuantumGroup R qVar) ℤ
    { toFun := fun n => K (n.toAdd • R.root i)
      map_one' := by simp
      map_mul' := fun m n => by simp [K_mul_K, add_smul] }

private lemma atKi_T (n : ℤ) : atKi R i (T n) = K (n • R.root i) := by
  rw [atKi, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul]
  rfl

private lemma atKi_C (a : RatFunc ℚ) :
    atKi R i (LaurentPolynomial.C a) = algebraMap (RatFunc ℚ) _ a := by
  rw [show LaurentPolynomial.C a = a • (1 : (RatFunc ℚ)[T;T⁻¹])
      by simp [LaurentPolynomial.smul_eq_C_mul],
    map_smul, map_one, Algebra.algebraMap_eq_smul_one]

private lemma atKi_bracket (a : ℤ) : atKi R i (bracket (qVar ^ D.d i) a) =
    (((qVar ^ D.d i) ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) • Ki i -
      (((qVar ^ D.d i) ^ (-a) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • K (-R.root i) := by
  simp [bracket, atKi_T, atKi_C, Ki_eq, Algebra.smul_def]

lemma kBinom_succ (c : ℤ) (t : ℕ) : (kBinom i c (t + 1) : QuantumGroup R qVar) = kBinom i c t *
    ((((qVar ^ D.d i) ^ ((t : ℤ) + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((qVar ^ D.d i) ^ (-((t : ℤ) + 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ •
        ((((qVar ^ D.d i) ^ (c - t) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • Ki i -
          (((qVar ^ D.d i) ^ ((t : ℤ) - c) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • K (-R.root i)) := rfl

private lemma kBinom_eq (c : ℤ) : ∀ t : ℕ,
    (kBinom i c t : QuantumGroup R qVar) = atKi R i (binomPoly (qVar ^ D.d i) c t)
  | 0 => by simp [kBinom, binomPoly]
  | t + 1 => by
    rw [kBinom_succ, kBinom_eq c t, binomPoly, binomPoly, Finset.prod_range_succ, map_mul, map_mul,
      atKi_bracket, atKi_C, ← Algebra.smul_def, gap, neg_sub]

private lemma binomPoly_succ_top (p : (RatFunc ℚ)ˣ) (c : ℤ) : ∀ t : ℕ, binomPoly p c (t + 1) =
    LaurentPolynomial.C (gap p ((t : ℤ) + 1))⁻¹ * bracket p c * binomPoly p (c - 1) t
  | 0 => by simp [binomPoly]
  | t + 1 => by
    rw [binomPoly, Finset.prod_range_succ, ← binomPoly, binomPoly_succ_top p c t, binomPoly,
      binomPoly, Finset.prod_range_succ _ t]
    push_cast
    rw [show c - ((t : ℤ) + 1) = c - 1 - t by ring]
    ring

lemma E_mul_kBinom (c : ℤ) : ∀ t : ℕ,
    (E i : QuantumGroup R qVar) * kBinom i c t = kBinom i (c - 2) t * E i
  | 0 => by simp [kBinom]
  | t + 1 => by
    have h₁ := E_mul_K_zsmul (R := R) (q := qVar) i 1
    have h₂ := E_mul_K_zsmul (R := R) (q := qVar) i (-1)
    rw [one_smul] at h₁
    rw [neg_one_smul] at h₂
    rw [kBinom_succ, kBinom_succ, ← mul_assoc, E_mul_kBinom c t, mul_assoc, mul_assoc]
    congr 1
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Ki_eq, h₁, h₂, smul_smul,
      ← Units.val_mul, ← zpow_add]
    congr 4 <;> ring

lemma kBinom_mul_F (c : ℤ) : ∀ t : ℕ,
    (kBinom i c t : QuantumGroup R qVar) * F i = F i * kBinom i (c - 2) t
  | 0 => by simp [kBinom]
  | t + 1 => by
    have h₁ := K_zsmul_mul_F (R := R) (q := qVar) i 1
    have h₂ := K_zsmul_mul_F (R := R) (q := qVar) i (-1)
    rw [one_smul] at h₁
    rw [neg_one_smul] at h₂
    rw [kBinom_succ, kBinom_succ, mul_assoc]
    simp only [smul_mul_assoc, sub_mul, Ki_eq, h₁, h₂, smul_smul, ← Units.val_mul, ← zpow_add]
    rw [← mul_assoc (F i), ← kBinom_mul_F c t, mul_assoc]
    congr 1
    simp only [mul_smul_comm, mul_sub]
    congr 5 <;> ring

lemma E_mul_F_pow : ∀ n : ℕ, (E i : QuantumGroup R qVar) * F i ^ (n + 1) =
    F i ^ (n + 1) * E i + qNat (qVar ^ D.d i) (n + 1) • (F i ^ n * kBinom i (-n) 1)
  | 0 => by
    rw [pow_one, pow_zero, one_mul, qNat_one, one_smul, kBinom_succ, kBinom, one_mul,
      ← sub_eq_iff_eq_add', E_mul_F_self]
    simp
  | n + 1 => by
    have key : (kBinom i 0 1 : QuantumGroup R qVar) +
        qNat (qVar ^ D.d i) (n + 1) • kBinom i (-n - 2) 1 =
        qNat (qVar ^ D.d i) (n + 2) • kBinom i (-((n : ℤ) + 1)) 1 := by
      simp only [kBinom_eq, ← map_smul, ← map_add]
      congr 1
      set p := qVar ^ D.d i with hp
      have h1 := sub_inv_mul_qNat p (n + 1)
      have h2 := sub_inv_mul_qNat p (n + 2)
      have hd : (p : (RatFunc ℚ)) - ((p⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := by
        have h := qGap_ne_zero (parameterIsGeneric_qVar (D := D) i) (one_ne_zero (α := ℤ))
        rwa [zpow_one, zpow_neg, zpow_one] at h
      simp only [binomPoly, Finset.prod_range_one, LaurentPolynomial.smul_eq_C_mul, bracket,
        Nat.cast_zero, zero_add, sub_zero]
      have eA : (1 : RatFunc ℚ) + qNat p (n + 1) *
          ((p ^ (-(n : ℤ) - 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
          qNat p (n + 2) * ((p ^ (-((n : ℤ) + 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
        refine mul_left_cancel₀ hd ?_
        rw [mul_add, ← mul_assoc, ← mul_assoc, h1, h2]
        simp only [sub_mul, ← Units.val_mul, ← zpow_add]
        push_cast
        ring_nf
        simp [zpow_neg]
        ring_nf
      have eB : (1 : RatFunc ℚ) + qNat p (n + 1) *
          ((p ^ ((n : ℤ) + 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
          qNat p (n + 2) * ((p ^ ((n : ℤ) + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
        refine mul_left_cancel₀ hd ?_
        rw [mul_add, ← mul_assoc, ← mul_assoc, h1, h2]
        simp only [sub_mul, ← Units.val_mul, ← zpow_add]
        push_cast
        ring_nf
        simp [zpow_neg]
        ring_nf
      rw [show -(-(n : ℤ) - 2) = n + 2 by ring, neg_neg, neg_zero, zpow_zero, Units.val_one,
        map_one]
      have eA' := congrArg LaurentPolynomial.C eA
      have eB' := congrArg LaurentPolynomial.C eB
      simp only [map_add, map_mul, map_one] at eA' eB'
      linear_combination (LaurentPolynomial.C (gap p 1)⁻¹ * T 1) * eA' -
        (LaurentPolynomial.C (gap p 1)⁻¹ * T (-1)) * eB'
    have hc : (kBinom i (-(n : ℤ)) 1 : QuantumGroup R qVar) * F i =
        F i * kBinom i (-(n : ℤ) - 2) 1 := kBinom_mul_F _ _
    have h1 := E_mul_F_pow 0
    rw [pow_one, pow_zero, one_mul, qNat_one, one_smul, Nat.cast_zero, neg_zero] at h1
    calc (E i : QuantumGroup R qVar) * F i ^ (n + 2)
        = (E i * F i ^ (n + 1)) * F i := by rw [pow_succ _ (n + 1), mul_assoc]
      _ = F i ^ (n + 1) * (E i * F i) +
            qNat (qVar ^ D.d i) (n + 1) • (F i ^ n * (kBinom i (-n) 1 * F i)) := by
          rw [E_mul_F_pow n, add_mul, smul_mul_assoc, mul_assoc, mul_assoc]
      _ = F i ^ (n + 1) * (F i * E i) + F i ^ (n + 1) * (kBinom i 0 1 +
            qNat (qVar ^ D.d i) (n + 1) • kBinom i (-n - 2) 1) := by
          rw [h1, mul_add, hc, ← mul_assoc (F i ^ n), ← pow_succ, mul_add, mul_smul_comm,
            add_assoc]
      _ = _ := by
          rw [key, mul_smul_comm, ← mul_assoc, ← pow_succ]
          push_cast
          rfl

lemma E_mul_dividedF (n : ℕ) : (E i : QuantumGroup R qVar) * dividedF i (n + 1) =
    dividedF i (n + 1) * E i + dividedF i n * kBinom i (-n) 1 := by
  rw [dividedF, dividedF, mul_smul_comm, E_mul_F_pow, smul_add, smul_mul_assoc, smul_mul_assoc,
    smul_smul, qFactorial_succ, mul_inv_rev, mul_right_comm,
    inv_mul_cancel₀ (qNat_ne_zero (parameterIsGeneric_qVar (D := D) i) n), one_mul]

lemma E_mul_dividedE (n : ℕ) : (E i : QuantumGroup R qVar) * dividedE i n =
    qNat (qVar ^ D.d i) (n + 1) • dividedE i (n + 1) := by
  rw [dividedE, dividedE, mul_smul_comm, smul_smul, qFactorial_succ, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (qNat_ne_zero (parameterIsGeneric_qVar (D := D) i) n), one_mul, ← pow_succ']

/-- The commutation formula `E^(m) F^(n) = ∑ F^(n-j) [K; 2j-m-n; j] E^(m-j)`, `j ≤ min m n`. -/
lemma dividedE_mul_dividedF : ∀ m n : ℕ,
    (dividedE i m : QuantumGroup R qVar) * dividedF i n = ∑ j ∈ Finset.range (min m n + 1),
      dividedF i (n - j) * kBinom i (2 * (j : ℤ) - m - n) j * dividedE i (m - j)
  | 0, n => by simp [dividedE, kBinom, qFactorial_zero]
  | m + 1, n => by
    set p := qVar ^ D.d i with hp
    let Z : ℕ → QuantumGroup R qVar := fun j => kBinom i (2 * (j : ℤ) - m - n) j
    let A : ℕ → QuantumGroup R qVar := fun j => qNat p (m + 1 - j) •
      (dividedF i (n - j) * kBinom i (2 * (j : ℤ) - m - n - 2) j * dividedE i (m + 1 - j))
    let B : ℕ → QuantumGroup R qVar := fun j =>
      dividedF i (n - (j + 1)) * (kBinom i ((j : ℤ) + 1 - n) 1 * Z j) * dividedE i (m - j)
    have hstep : ∀ j : ℕ, j ≤ m → j < n →
        (E i : QuantumGroup R qVar) * (dividedF i (n - j) * Z j * dividedE i (m - j)) =
          A j + B j := by
      intro j hj' hjn
      obtain ⟨r, hr⟩ : ∃ r, n - j = r + 1 := ⟨n - j - 1, by omega⟩
      have e2 : m + 1 - j = m - j + 1 := by omega
      have e3 : n - (j + 1) = r := by omega
      have e4 : -((r : ℤ)) = (j : ℤ) + 1 - n := by omega
      simp only [A, B, Z, hr, e2, e3, ← e4]
      rw [← mul_assoc, ← mul_assoc, E_mul_dividedF, add_mul, add_mul]
      congr 1
      · rw [mul_assoc (dividedF i (r + 1)) (E i), E_mul_kBinom, mul_assoc, mul_assoc,
          E_mul_dividedE, mul_smul_comm, mul_smul_comm, ← mul_assoc]
      · rw [mul_assoc (dividedF i r)]
    -- The expansion of `E` times the formula for `m`, gathered for the two cases `m < n`, `n ≤ m`.
    set M := min (m + 1) n with hM
    have hsum : (E i : QuantumGroup R qVar) * ∑ j ∈ Finset.range (min m n + 1),
        dividedF i (n - j) * Z j * dividedE i (m - j) =
          ∑ j ∈ Finset.range (M + 1), A j + ∑ j ∈ Finset.range M, B j := by
      rw [Finset.mul_sum]
      rcases lt_or_ge m n with h | h
      · rw [min_eq_left h.le, show M = m + 1 from min_eq_left (Nat.succ_le_of_lt h),
          Finset.sum_range_succ A (m + 1),
          show A (m + 1) = 0 by simp [A, qNat_zero], add_zero, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj =>
          hstep j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
            ((Finset.mem_range.1 hj).trans_le (Nat.succ_le_of_lt h))
      · rw [min_eq_right h, show M = n from min_eq_right (by omega),
          Finset.sum_range_succ _ n, Finset.sum_range_succ A n, add_right_comm,
          ← Finset.sum_add_distrib]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj =>
          hstep j ((Finset.mem_range.1 hj).le.trans h) (Finset.mem_range.1 hj)) ?_
        simp only [A, Z, Nat.sub_self, show dividedF i 0 = (1 : QuantumGroup R qVar) by
          simp [dividedF, qFactorial_zero], one_mul]
        rw [← mul_assoc, E_mul_kBinom, mul_assoc, E_mul_dividedE, mul_smul_comm,
          show m - n + 1 = m + 1 - n by omega]
    have hrec : ∀ j : ℕ, j ≤ m →
        qNat p (m - j) • kBinom (R := R) i (2 * ((j : ℤ) + 1) - m - n - 2) (j + 1) +
          kBinom i ((j : ℤ) + 1 - n) 1 * Z j =
        qNat p (m + 1) • kBinom i (2 * ((j : ℤ) + 1) - (m + 1) - n) (j + 1) := by
      intro j hj
      simp only [Z, kBinom_eq, ← map_smul, ← map_add, ← map_mul]
      congr 1
      set c : ℤ := 2 * (j : ℤ) + 1 - m - n with hc
      rw [show 2 * ((j : ℤ) + 1) - m - n - 2 = c - 1 by omega,
        show 2 * (j : ℤ) - m - n = c - 1 by omega,
        show 2 * ((j : ℤ) + 1) - (m + 1) - n = c by omega]
      have hR : binomPoly p c (j + 1) =
          LaurentPolynomial.C (gap p ((j : ℤ) + 1))⁻¹ * bracket p c * binomPoly p (c - 1) j :=
        binomPoly_succ_top p c j
      have hL : binomPoly p (c - 1) (j + 1) = binomPoly p (c - 1) j *
          (LaurentPolynomial.C (gap p ((j : ℤ) + 1))⁻¹ * bracket p (c - 1 - j)) :=
        Finset.prod_range_succ _ j
      have h1 : binomPoly p ((j : ℤ) + 1 - n) 1 =
          LaurentPolynomial.C (gap p 1)⁻¹ * bracket p ((j : ℤ) + 1 - n) := by
        simp [binomPoly]
      rw [← hp, hR, hL, h1, LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.smul_eq_C_mul]
      have g1 : gap p 1 ≠ 0 := qGap_ne_zero (parameterIsGeneric_qVar (D := D) i) one_ne_zero
      have gj : gap p ((j : ℤ) + 1) ≠ 0 :=
        qGap_ne_zero (parameterIsGeneric_qVar (D := D) i) (by omega)
      have hN : ∀ a : ℕ, qNat p a = gap p a * (gap p 1)⁻¹ := fun a => by
        rw [eq_mul_inv_iff_mul_eq₀ g1, mul_comm, gap, gap, ← sub_inv_mul_qNat]
        simp
      have e : ∀ s : ℤ, s = 1 ∨ s = -1 →
          gap p ((m - j : ℕ) : ℤ) * ((p ^ (s * (c - 1 - j)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) +
            gap p ((j : ℤ) + 1) * ((p ^ (s * ((j : ℤ) + 1 - n)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
          gap p ((m : ℤ) + 1) * ((p ^ (s * c) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
        intro s hs
        simp only [gap, Nat.cast_sub hj, sub_mul, ← Units.val_mul, ← zpow_add, hc]
        rcases hs with rfl | rfl <;> push_cast <;> ring_nf
      have eA := congrArg (fun x => LaurentPolynomial.C ((gap p 1)⁻¹ * (gap p ((j : ℤ) + 1))⁻¹ * x))
        (e 1 (Or.inl rfl))
      have eB := congrArg (fun x => LaurentPolynomial.C ((gap p 1)⁻¹ * (gap p ((j : ℤ) + 1))⁻¹ * x))
        (e (-1) (Or.inr rfl))
      have hu : LaurentPolynomial.C (gap p ((j : ℤ) + 1))⁻¹ *
          LaurentPolynomial.C (gap p ((j : ℤ) + 1)) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ gj, map_one]
      simp only [one_mul, neg_one_mul, map_add, map_mul] at eA eB
      rw [hN, hN]
      simp only [bracket, map_mul, Nat.cast_succ]
      linear_combination (binomPoly p (c - 1) j * T 1) * eA -
        (binomPoly p (c - 1) j * T (-1)) * eB -
        (LaurentPolynomial.C (gap p 1)⁻¹ * binomPoly p (c - 1) j *
          (LaurentPolynomial.C ((p ^ ((j : ℤ) + 1 - n) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * T 1 -
            LaurentPolynomial.C ((p ^ (-((j : ℤ) + 1 - n)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * T (-1)))
              * hu
    refine smul_right_injective (QuantumGroup R qVar)
      (qNat_ne_zero (parameterIsGeneric_qVar (D := D) i) m) ?_
    change qNat p (m + 1) • _ = qNat p (m + 1) • _
    rw [← smul_mul_assoc, ← E_mul_dividedE, mul_assoc,
      dividedE_mul_dividedF m n, hsum, Finset.sum_range_succ' A, Finset.smul_sum,
      Finset.sum_range_succ' _ M, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.1 ((Finset.mem_range.1 hj).trans_le (min_le_left _ _))
    simp only [A, B, Nat.succ_sub_succ, Nat.cast_succ]
    rw [← smul_mul_assoc (qNat p (m + 1)), ← mul_smul_comm (qNat p (m + 1)), ← hrec j hj']
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

variable (R) in
/-- A subring with all divided powers of `E_i`, `F_i`, all `K γ`, and closed under the powers of
`q_i`, contains all binomial elements of `K_i`. -/
lemma kBinom_mem (S : Subring (QuantumGroup R qVar)) (hE : ∀ r, dividedE i r ∈ S)
    (hF : ∀ r, dividedF i r ∈ S) (hK : ∀ γ, K γ ∈ S)
    (hs : ∀ (a : ℤ), ∀ x ∈ S, (((qVar ^ D.d i) ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) • x ∈ S) :
    ∀ (t : ℕ) (c : ℤ), kBinom i c t ∈ S := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | t
    · exact fun c => S.one_mem
    set p := qVar ^ D.d i with hp
    have h0 : kBinom i 0 (t + 1) ∈ S := by
      have h := dividedE_mul_dividedF (R := R) (i := i) (t + 1) (t + 1)
      rw [min_self, Finset.sum_range_succ,
          show (2 : ℤ) * ((t + 1 : ℕ) : ℤ) - (t + 1 : ℕ) - (t + 1 : ℕ) = 0 by
        ring, Nat.sub_self] at h
      simp only [dividedF, dividedE, qFactorial_zero, inv_one, one_smul, pow_zero, one_mul,
        mul_one] at h
      rw [eq_sub_of_add_eq' h.symm]
      exact S.sub_mem (S.mul_mem (hE _) (hF _)) (S.sum_mem fun j hj =>
        S.mul_mem (S.mul_mem (hF _) (ih j (Finset.mem_range.1 hj) _)) (hE _))
    have hrec : ∀ c, kBinom (R := R) i (c + 1) (t + 1) =
        ((p ^ ((t : ℤ) + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • kBinom i c (t + 1) +
          ((p ^ ((t : ℤ) - c) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (K (-R.root i) * kBinom i c t) := by
      intro c
      have hT : (K (-R.root i) : QuantumGroup R qVar) = atKi R i (T (-1)) := by simp [atKi_T]
      simp only [kBinom_eq, hT, ← map_smul, ← map_mul, ← map_add]
      congr 1
      rw [binomPoly_succ_top, add_sub_cancel_right, binomPoly, binomPoly,
        Finset.prod_range_succ _ t, ← binomPoly, ← hp, LaurentPolynomial.smul_eq_C_mul,
        LaurentPolynomial.smul_eq_C_mul]
      have hg : gap p ((t : ℤ) + 1) ≠ 0 :=
        qGap_ne_zero (parameterIsGeneric_qVar (D := D) i) (by omega)
      have hu : LaurentPolynomial.C (gap p ((t : ℤ) + 1))⁻¹ *
          LaurentPolynomial.C (gap p ((t : ℤ) + 1)) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hg, map_one]
      have eA : ((p ^ (c + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
          ((p ^ ((t : ℤ) + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
            ((p ^ (c - t) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; ring
      have eB : gap p ((t : ℤ) + 1) * ((p ^ ((t : ℤ) - c) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
          ((p ^ ((t : ℤ) + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
            ((p ^ (-(c - t)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
            ((p ^ (-(c + 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
        simp only [gap, sub_mul, ← Units.val_mul, ← zpow_add]
        congr 3 <;> ring
      have eA' := congrArg LaurentPolynomial.C eA
      have eB' := congrArg LaurentPolynomial.C eB
      simp only [map_mul, map_sub] at eA' eB'
      simp only [bracket]
      linear_combination
        (binomPoly p c t * LaurentPolynomial.C (gap p ((t : ℤ) + 1))⁻¹ * T 1) * eA' -
          (binomPoly p c t * LaurentPolynomial.C (gap p ((t : ℤ) + 1))⁻¹ * T (-1)) * eB' +
          (binomPoly p c t * LaurentPolynomial.C ((p ^ ((t : ℤ) - c) : (RatFunc ℚ)ˣ) : RatFunc ℚ)
            * T (-1)) * hu
    intro c
    induction c using Int.induction_on with
    | zero => exact h0
    | succ n hn =>
      rw [hrec]
      exact S.add_mem (hs _ _ hn) (hs _ _ (S.mul_mem (hK _) (ih t (Nat.lt_succ_self t) _)))
    | pred n hn =>
      have h := hrec (-(n : ℤ) - 1)
      rw [sub_add_cancel] at h
      have e : kBinom (R := R) i (-(n : ℤ) - 1) (t + 1) =
          ((p ^ (-((t : ℤ) + 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (kBinom i (-(n : ℤ)) (t + 1) -
            ((p ^ ((t : ℤ) - (-(n : ℤ) - 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
              (K (-R.root i) * kBinom i (-(n : ℤ) - 1) t)) := by
        rw [h, add_sub_cancel_right, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
          zpow_zero, Units.val_one, one_smul]
      rw [e]
      exact hs _ _ (S.sub_mem hn (hs _ _ (S.mul_mem (hK _) (ih t (Nat.lt_succ_self t) _))))

end Canon.QuantumGroup
