import Canon.Models.QuantumSl2.QuantumIntegers

noncomputable section

open TensorProduct Finset

namespace UqSl2

universe u

variable {k : Type u} [Field k]

def divE (q : kˣ) (n : ℕ) : U q := (qFact q n)⁻¹ • gen .E ^ n

def divF (q : kˣ) (n : ℕ) : U q := (qFact q n)⁻¹ • gen .F ^ n

variable {q : kˣ}

namespace DivPow

theorem pow_mul_of_mul_eq {R : Type*} [Ring R] [Algebra k R] {a b : R} {c : k}
    (h : a * b = c • (b * a)) (m : ℕ) : a ^ m * b = c ^ m • (b * a ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ, ← pow_succ']

theorem mul_pow_of_mul_eq {R : Type*} [Ring R] [Algebra k R] {a b : R} {c : k}
    (h : a * b = c • (b * a)) (m : ℕ) : a * b ^ m = c ^ m • (b ^ m * a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ, pow_succ']

theorem K_E : (gen .K * gen .E : U q) = (q : k) ^ 2 • (gen .E * gen .K) := by
  rw [K_mul_E, Units.val_pow_eq_pow_val]

theorem Kinv_E : (gen .Kinv * gen .E : U q) = (q : k)⁻¹ ^ 2 • (gen .E * gen .Kinv) := by
  rw [E_mul_Kinv, Units.val_pow_eq_pow_val, smul_smul, ← mul_pow,
    inv_mul_cancel₀ q.ne_zero, one_pow, one_smul]

theorem K_F : (gen .K * gen .F : U q) = (q : k)⁻¹ ^ 2 • (gen .F * gen .K) := by
  rw [K_mul_F, Units.val_zpow_eq_zpow_val, zpow_neg, inv_pow, zpow_ofNat]

theorem F_K : (gen .F * gen .K : U q) = (q : k) ^ 2 • (gen .K * gen .F) := by
  rw [K_F, smul_smul, ← mul_pow, mul_inv_cancel₀ q.ne_zero, one_pow, one_smul]

theorem Kinv_F : (gen .Kinv * gen .F : U q) = (q : k) ^ 2 • (gen .F * gen .Kinv) := by
  rw [Kinv_mul_F, Units.val_pow_eq_pow_val]

theorem comul_eq (x : U q) : Coalgebra.comul (R := k) x = comulAlgHom q x := rfl

theorem counit_eq (x : U q) : Coalgebra.counit (R := k) x = counitAlgHom x := rfl

theorem antipode_eq (x : U q) : HopfAlgebra.antipode k x = antipodeLin q x := rfl

theorem antipodeLin_pow (x : U q) (n : ℕ) : antipodeLin q (x ^ n) = antipodeLin q x ^ n := by
  induction n with
  | zero => simp [antipodeLin_one]
  | succ n ih => rw [pow_succ, antipodeLin_mul, ih, pow_succ']

end DivPow

open DivPow

theorem comul_E_pow_sum (n : ℕ) :
    Coalgebra.comul (R := k) (gen .E ^ n : U q) = ∑ p ∈ antidiagonal n,
      ((q : k)⁻¹ ^ (p.1 * p.2) * qBinom q p.1 p.2) •
        ((gen .E ^ p.1) ⊗ₜ[k] (gen .K ^ p.1 * gen .E ^ p.2)) := by
  have h : (gen .E ⊗ₜ[k] gen .K : U q ⊗[k] U q) * (1 ⊗ₜ gen .E) =
      (q : k) ^ 2 • ((1 ⊗ₜ gen .E) * (gen .E ⊗ₜ gen .K)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, K_E, tmul_smul]
  rw [comul_eq, map_pow]
  simp only [comulAlgHom, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, comulGen]
  refine (add_pow_of_mul_eq (R := U q ⊗[k] U q) h n).trans (Finset.sum_congr rfl fun p _ => ?_)
  simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow,
    mul_one]

theorem comul_F_pow_sum (n : ℕ) :
    Coalgebra.comul (R := k) (gen .F ^ n : U q) = ∑ p ∈ antidiagonal n,
      ((q : k)⁻¹ ^ (p.1 * p.2) * qBinom q p.1 p.2) •
        ((gen .Kinv ^ p.1 * gen .F ^ p.2) ⊗ₜ[k] (gen .F ^ p.1)) := by
  have h : (gen .Kinv ⊗ₜ[k] gen .F : U q ⊗[k] U q) * (gen .F ⊗ₜ 1) =
      (q : k) ^ 2 • ((gen .F ⊗ₜ 1) * (gen .Kinv ⊗ₜ gen .F)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Kinv_F, smul_tmul']
  rw [comul_eq, map_pow]
  simp only [comulAlgHom, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, comulGen]
  rw [add_comm]
  refine (add_pow_of_mul_eq (R := U q ⊗[k] U q) h n).trans (Finset.sum_congr rfl fun p _ => ?_)
  simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow,
    mul_one]

namespace DivPow

theorem qFact_ne_zero_of_mem {n : ℕ} (hn : qFact q n ≠ 0) {p : ℕ × ℕ}
    (hp : p ∈ antidiagonal n) : qFact q p.1 ≠ 0 ∧ qFact q p.2 ≠ 0 := by
  rw [mem_antidiagonal] at hp
  have h := qBinom_mul_qFact (q := q) p.1 p.2
  rw [hp] at h
  refine ⟨fun h1 => hn ?_, fun h2 => hn ?_⟩ <;> simp [← h, *]

end DivPow

theorem comul_divE {n : ℕ} (hn : qFact q n ≠ 0) :
    Coalgebra.comul (R := k) (divE q n) = ∑ p ∈ antidiagonal n,
      (q : k)⁻¹ ^ (p.1 * p.2) • (divE q p.1 ⊗ₜ[k] (gen .K ^ p.1 * divE q p.2)) := by
  rw [divE, map_smul, comul_E_pow_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := qFact_ne_zero_of_mem hn hp
  have h := qBinom_mul_qFact (q := q) p.1 p.2
  rw [mem_antidiagonal.mp hp] at h
  rw [divE, divE, mul_smul_comm, tmul_smul, ← smul_tmul', smul_smul, smul_smul, smul_smul]
  have hG : qBinom q p.1 p.2 ≠ 0 := fun h0 => hn (by rw [← h, h0]; ring)
  congr 1
  rw [← h]
  field_simp

theorem comul_divF {n : ℕ} (hn : qFact q n ≠ 0) :
    Coalgebra.comul (R := k) (divF q n) = ∑ p ∈ antidiagonal n,
      (q : k)⁻¹ ^ (p.1 * p.2) • ((gen .Kinv ^ p.1 * divF q p.2) ⊗ₜ[k] divF q p.1) := by
  rw [divF, map_smul, comul_F_pow_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := qFact_ne_zero_of_mem hn hp
  have h := qBinom_mul_qFact (q := q) p.1 p.2
  rw [mem_antidiagonal.mp hp] at h
  rw [divF, divF, mul_smul_comm, tmul_smul, ← smul_tmul', smul_smul, smul_smul, smul_smul]
  have hG : qBinom q p.1 p.2 ≠ 0 := fun h0 => hn (by rw [← h, h0]; ring)
  congr 1
  rw [← h]
  field_simp

theorem counit_divE (n : ℕ) :
    Coalgebra.counit (R := k) (divE q n) = if n = 0 then 1 else 0 := by
  rw [counit_eq, divE, map_smul, map_pow]
  rcases n with _ | n <;> simp [counitAlgHom, counitGen, qFact]

theorem counit_divF (n : ℕ) :
    Coalgebra.counit (R := k) (divF q n) = if n = 0 then 1 else 0 := by
  rw [counit_eq, divF, map_smul, map_pow]
  rcases n with _ | n <;> simp [counitAlgHom, counitGen, qFact]

namespace DivPow

theorem exp_succ (n : ℕ) : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
  rcases n with _ | n
  · rfl
  · simp only [Nat.add_sub_cancel]; ring

end DivPow

theorem E_Kinv_pow (n : ℕ) :
    (gen .E * gen .Kinv : U q) ^ n = (q : k)⁻¹ ^ (n * (n - 1)) • (gen .E ^ n * gen .Kinv ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, mul_assoc, ← mul_assoc (gen .Kinv ^ n),
      pow_mul_of_mul_eq (Kinv_E (q := q)) n, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← pow_mul, ← pow_add, exp_succ, pow_succ (gen .E : U q), pow_succ (gen .Kinv : U q)]
    simp only [mul_assoc]

theorem K_F_pow (n : ℕ) :
    (gen .K * gen .F : U q) ^ n = (q : k) ^ (n * (n - 1)) • (gen .K ^ n * gen .F ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, mul_smul_comm, mul_assoc, ← mul_assoc (gen .F),
      mul_pow_of_mul_eq (F_K (q := q)) n, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← pow_mul, ← pow_add, exp_succ, pow_succ' (gen .K : U q), pow_succ' (gen .F : U q)]
    simp only [mul_assoc]

theorem antipode_divE (n : ℕ) :
    HopfAlgebra.antipode k (divE q n) =
      ((-1) ^ n * (q : k)⁻¹ ^ (n * (n - 1))) • (divE q n * gen .Kinv ^ n) := by
  rw [antipode_eq, divE, map_smul, antipodeLin_pow, antipodeLin_gen]
  simp only [antipodeGen, MulOpposite.unop_op]
  rw [← neg_one_smul k (gen .E * gen .Kinv : U q), smul_pow, E_Kinv_pow, smul_smul,
    smul_mul_assoc, smul_smul, smul_smul]
  congr 1; ring

theorem antipode_divF (n : ℕ) :
    HopfAlgebra.antipode k (divF q n) =
      ((-1) ^ n * (q : k) ^ (n * (n - 1))) • (gen .K ^ n * divF q n) := by
  rw [antipode_eq, divF, map_smul, antipodeLin_pow, antipodeLin_gen]
  simp only [antipodeGen, MulOpposite.unop_op]
  rw [← neg_one_smul k (gen .K * gen .F : U q), smul_pow, K_F_pow, smul_smul,
    mul_smul_comm, smul_smul, smul_smul]
  congr 1; ring

theorem K_mul_divE (n : ℕ) : gen .K * divE q n = (q : k) ^ (2 * n) • (divE q n * gen .K) := by
  rw [divE, mul_smul_comm, mul_pow_of_mul_eq K_E, smul_mul_assoc, smul_comm, ← pow_mul]

theorem K_mul_divF (n : ℕ) : gen .K * divF q n = (q : k)⁻¹ ^ (2 * n) • (divF q n * gen .K) := by
  rw [divF, mul_smul_comm, mul_pow_of_mul_eq K_F, smul_mul_assoc, smul_comm, ← pow_mul]

theorem divE_mul_divE {a b : ℕ} (h : qFact q (a + b) ≠ 0) :
    divE q a * divE q b = qBinom q a b • divE q (a + b) := by
  obtain ⟨h1, h2⟩ := qFact_ne_zero_of_mem h (p := (a, b)) (mem_antidiagonal.mpr rfl)
  have hm := qBinom_mul_qFact (q := q) a b
  have hG : qBinom q a b ≠ 0 := fun h0 => h (by rw [← hm, h0]; ring)
  simp only at h1 h2
  rw [divE, divE, divE, smul_mul_smul_comm, ← pow_add, smul_smul]
  congr 1
  rw [← hm]
  field_simp

theorem divF_mul_divF {a b : ℕ} (h : qFact q (a + b) ≠ 0) :
    divF q a * divF q b = qBinom q a b • divF q (a + b) := by
  obtain ⟨h1, h2⟩ := qFact_ne_zero_of_mem h (p := (a, b)) (mem_antidiagonal.mpr rfl)
  have hm := qBinom_mul_qFact (q := q) a b
  have hG : qBinom q a b ≠ 0 := fun h0 => h (by rw [← hm, h0]; ring)
  simp only at h1 h2
  rw [divF, divF, divF, smul_mul_smul_comm, ← pow_add, smul_smul]
  congr 1
  rw [← hm]
  field_simp

theorem divE_ne_zero (hq : (q : k) ^ 2 ≠ 1) {n : ℕ} (hn : qFact q n ≠ 0) : divE q n ≠ 0 := by
  have : (gen .E ^ n : U q) = pbwBasis hq (0, 0, n) := by simp [pbwBasis_apply, pbw]
  rw [divE, this]
  exact smul_ne_zero (inv_ne_zero hn) ((pbwBasis hq).ne_zero _)

theorem divF_ne_zero (hq : (q : k) ^ 2 ≠ 1) {n : ℕ} (hn : qFact q n ≠ 0) : divF q n ≠ 0 := by
  have : (gen .F ^ n : U q) = pbwBasis hq (n, 0, 0) := by simp [pbwBasis_apply, pbw]
  rw [divF, this]
  exact smul_ne_zero (inv_ne_zero hn) ((pbwBasis hq).ne_zero _)

end UqSl2
