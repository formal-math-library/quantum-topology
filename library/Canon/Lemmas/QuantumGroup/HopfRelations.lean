/-
The Hopf structure maps of the quantum group respect its defining relations.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Hopf structure maps of `U_q(𝔤)` respect the defining relations

The coproduct and the antipode of `QuantumGroup.Uq k q R` are defined on generators by

* `E_i ↦ E_i ⊗ K_i + 1 ⊗ E_i`, `F_i ↦ F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, `K_μ ↦ K_μ ⊗ K_μ`;
* `E_i ↦ -E_i K_i⁻¹`, `F_i ↦ -K_i F_i`, `K_μ ↦ K_μ⁻¹ = K_(-μ)`.

This file names these values (`Uq.comulE`, `Uq.comulF`, `Uq.comulK` in the tensor square,
`Uq.antipodeE`, `Uq.antipodeF`, `Uq.antipodeK` in the opposite algebra) and proves that they
satisfy the Drinfeld–Jimbo relations, which is what the universal property `Uq.lift` asks for.
The quantum Serre relations are the only hard ones: they follow from the description of the
Serre element as an iterated twisted commutator (`QuantumGroup.qSerre_add_add`,
`QuantumGroup.qSerre_mul_right_eq_zero`, `QuantumGroup.qSerre_op_eq_zero`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The value of the coproduct on `E i`: `E_i ⊗ K_i + 1 ⊗ E_i`. -/
noncomputable def comulE (i : I) : Uq k q R ⊗[k] Uq k q R :=
  E k q R i ⊗ₜ[k] K k q R (R.root i) + 1 ⊗ₜ[k] E k q R i

/-- The value of the coproduct on `F i`: `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
noncomputable def comulF (i : I) : Uq k q R ⊗[k] Uq k q R :=
  F k q R i ⊗ₜ[k] 1 + K k q R (-R.root i) ⊗ₜ[k] F k q R i

/-- The value of the coproduct on `K μ`: `K_μ ⊗ K_μ`. -/
noncomputable def comulK (μ : Λ) : Uq k q R ⊗[k] Uq k q R :=
  K k q R μ ⊗ₜ[k] K k q R μ

/-- The value of the antipode on `E i`, in the opposite algebra: `-E_i K_i⁻¹`. -/
noncomputable def antipodeE (i : I) : (Uq k q R)ᵐᵒᵖ :=
  MulOpposite.op (-(E k q R i * K k q R (-R.root i)))

/-- The value of the antipode on `F i`, in the opposite algebra: `-K_i F_i`. -/
noncomputable def antipodeF (i : I) : (Uq k q R)ᵐᵒᵖ :=
  MulOpposite.op (-(K k q R (R.root i) * F k q R i))

/-- The value of the antipode on `K μ`, in the opposite algebra: `K_(-μ)`. -/
noncomputable def antipodeK (μ : Λ) : (Uq k q R)ᵐᵒᵖ :=
  MulOpposite.op (K k q R (-μ))

variable {k q R}

/-- The coproduct value on `K_0` is the unit of the tensor square. -/
theorem comulK_zero : comulK k q R 0 = 1 := by
  simp [comulK, Algebra.TensorProduct.one_def]

/-- The coproduct values on the `K_μ` multiply as the `K_μ` do. -/
theorem comulK_mul_comulK (μ ν : Λ) :
    comulK k q R μ * comulK k q R ν = comulK k q R (μ + ν) := by
  simp [comulK, Algebra.TensorProduct.tmul_mul_tmul, K_mul_K]

/-- The coproduct values satisfy the relation `K_μ E_i = q^(pairing i μ) E_i K_μ`. -/
theorem comulK_mul_comulE (μ : Λ) (i : I) :
    comulK k q R μ * comulE k q R i =
      ((q ^ R.pairing i μ : kˣ) : k) • (comulE k q R i * comulK k q R μ) := by
  simp only [comulK, comulE, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
    K_comm μ (R.root i), one_mul, mul_one, smul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]

/-- The coproduct values satisfy the relation `K_μ F_i = q^(-pairing i μ) F_i K_μ`. -/
theorem comulK_mul_comulF (μ : Λ) (i : I) :
    comulK k q R μ * comulF k q R i =
      ((q ^ (-R.pairing i μ) : kˣ) : k) • (comulF k q R i * comulK k q R μ) := by
  simp only [comulK, comulF, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_F,
    K_comm μ (-R.root i), one_mul, mul_one, smul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]

/-- The pairing of the `i`-th root with itself is `2 d_i`. -/
theorem pairing_root_self (i : I) : R.pairing i (R.root i) = 2 * (C.d i : ℤ) := by
  rw [R.pairing_root, C.cartan_diag]; ring

/-- The pairing of the roots is symmetric. -/
theorem pairing_root_comm (i j : I) : R.pairing j (R.root i) = R.pairing i (R.root j) := by
  rw [R.pairing_root, R.pairing_root, C.symm]

/-- `K_i²` is a polynomial in `E_i` and `F_i K_i`, when `q_i ≠ q_i⁻¹`:
`K_i² = 1 + (q_i - q_i⁻¹) (E_i (F_i K_i) - q_i⁻² (F_i K_i) E_i)`. -/
theorem K_root_sq_eq (i : I)
    (hv : ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0) :
    K k q R (R.root i) ^ 2 =
      1 + (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) •
        (E k q R i * (F k q R i * K k q R (R.root i)) -
          ((q ^ (-(2 * (C.d i : ℤ))) : kˣ) : k) •
            (F k q R i * K k q R (R.root i) * E k q R i)) := by
  have h1 : F k q R i * K k q R (R.root i) * E k q R i =
      ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k) • (F k q R i * E k q R i * K k q R (R.root i)) := by
    rw [mul_assoc, K_mul_E, pairing_root_self, mul_smul_comm, mul_assoc]
  rw [h1, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul, ← mul_assoc, ← sub_mul, E_mul_F_sub, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hv,
    one_smul, sub_mul, K_neg_mul_K, ← pow_two]
  abel

/-- The coproduct values satisfy the relation
`E_i F_i - F_i E_i = (q_i - q_i⁻¹)⁻¹ (K_i - K_i⁻¹)`. -/
theorem comulE_mul_comulF_sub (i : I) :
    comulE k q R i * comulF k q R i - comulF k q R i * comulE k q R i =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (comulK k q R (R.root i) - comulK k q R (-R.root i)) := by
  have h1 : E k q R i * K k q R (-R.root i) =
      ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k) • (K k q R (-R.root i) * E k q R i) := by
    rw [K_mul_E, smul_smul, ← Units.val_mul, ← zpow_add, map_neg, pairing_root_self]
    simp
  have h2 : K k q R (R.root i) * F k q R i =
      ((q ^ (-(2 * (C.d i : ℤ))) : kˣ) : k) • (F k q R i * K k q R (R.root i)) := by
    rw [K_mul_F, pairing_root_self]
  have h3 : (E k q R i * K k q R (-R.root i)) ⊗ₜ[k] (K k q R (R.root i) * F k q R i) =
      (K k q R (-R.root i) * E k q R i) ⊗ₜ[k] (F k q R i * K k q R (R.root i)) := by
    rw [h1, h2, TensorProduct.smul_tmul_smul, ← Units.val_mul, ← zpow_add]
    simp
  have h4 := E_mul_F_sub (k := k) (q := q) (R := R) i
  simp only [comulE, comulF, comulK, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, h3]
  refine Eq.trans
    (b := (E k q R i * F k q R i - F k q R i * E k q R i) ⊗ₜ[k] K k q R (R.root i) +
      K k q R (-R.root i) ⊗ₜ[k] (E k q R i * F k q R i - F k q R i * E k q R i)) ?_ ?_
  · rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
  · rw [h4, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_add,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    congr 1
    abel

/-- The coproduct values of `E_i` and `F_j` commute for `i ≠ j`. -/
theorem comulE_mul_comulF_comm {i j : I} (hij : i ≠ j) :
    comulE k q R i * comulF k q R j = comulF k q R j * comulE k q R i := by
  have h1 : E k q R i * K k q R (-R.root j) =
      ((q ^ (R.pairing i (R.root j)) : kˣ) : k) • (K k q R (-R.root j) * E k q R i) := by
    rw [K_mul_E, smul_smul, ← Units.val_mul, ← zpow_add, map_neg]
    simp
  have h2 : K k q R (R.root i) * F k q R j =
      ((q ^ (-R.pairing i (R.root j)) : kˣ) : k) • (F k q R j * K k q R (R.root i)) := by
    rw [K_mul_F, pairing_root_comm]
  have h3 : (E k q R i * K k q R (-R.root j)) ⊗ₜ[k] (K k q R (R.root i) * F k q R j) =
      (K k q R (-R.root j) * E k q R i) ⊗ₜ[k] (F k q R j * K k q R (R.root i)) := by
    rw [h1, h2, TensorProduct.smul_tmul_smul, ← Units.val_mul, ← zpow_add]
    simp
  simp only [comulE, comulF, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, h3, E_mul_F_comm hij]
  abel

/-- For `i ≠ j` the exponent of the quantum Serre relation is `-a i j + 1`. -/
theorem serreExp_eq {i j : I} (hij : i ≠ j) :
    ∃ m : ℕ, C.serreExp i j = m + 1 ∧ (m : ℤ) = -C.cartan i j := by
  have h := C.cartan_nonpos i j hij
  refine ⟨(-C.cartan i j).toNat, ?_, Int.toNat_of_nonneg (neg_nonneg.mpr h)⟩
  unfold CartanDatum.serreExp
  omega

/-- The coproduct values of the `E_i` satisfy the quantum Serre relations. -/
theorem qSerre_comulE {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (comulE k q R i) (comulE k q R j) = 0 := by
  obtain ⟨m, hm, hm'⟩ := serreExp_eq (C := C) hij
  have hS := qSerre_E (k := k) (q := q) (R := R) hij
  rw [hm] at hS ⊢
  have hxy : (E k q R i ⊗ₜ[k] K k q R (R.root i)) * (1 ⊗ₜ[k] E k q R i) =
      (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) •
        ((1 ⊗ₜ[k] E k q R i) * (E k q R i ⊗ₜ[k] K k q R (R.root i))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      pairing_root_self, TensorProduct.tmul_smul, mul_one, one_mul]
    congr 2
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  have hxw : (E k q R i ⊗ₜ[k] K k q R (R.root i)) * (1 ⊗ₜ[k] E k q R j) =
      (((q ^ C.d i) ^ (-(m : ℤ)) : kˣ) : k) •
        ((1 ⊗ₜ[k] E k q R j) * (E k q R i ⊗ₜ[k] K k q R (R.root i))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      R.pairing_root, TensorProduct.tmul_smul, mul_one, one_mul]
    congr 2
    rw [← zpow_natCast, ← zpow_mul, hm', neg_neg]
  have hyz : (1 ⊗ₜ[k] E k q R i) * (E k q R j ⊗ₜ[k] K k q R (R.root j)) =
      (((q ^ C.d i) ^ (m : ℤ) : kˣ) : k) •
        ((E k q R j ⊗ₜ[k] K k q R (R.root j)) * (1 ⊗ₜ[k] E k q R i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      ← pairing_root_comm, R.pairing_root, TensorProduct.tmul_smul, smul_smul, mul_one, one_mul,
      ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add, hm']
    simp
  unfold comulE
  rw [qSerre_add_add (q ^ C.d i) m hxy hxw hyz]
  have h1 : qSerre k (q ^ C.d i) (m + 1) (E k q R i ⊗ₜ[k] K k q R (R.root i))
      (E k q R j ⊗ₜ[k] K k q R (R.root j)) = 0 := by
    have e1 : E k q R i ⊗ₜ[k] K k q R (R.root i) =
        (Algebra.TensorProduct.includeLeft : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R)
            (E k q R i) *
          ((1 : Uq k q R) ⊗ₜ[k] K k q R (R.root i)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have e2 : E k q R j ⊗ₜ[k] K k q R (R.root j) =
        (Algebra.TensorProduct.includeLeft : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R)
            (E k q R j) *
          ((1 : Uq k q R) ⊗ₜ[k] K k q R (R.root j)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [e1, e2]
    refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ _ ?_ ?_ ?_ ?_ ?_
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, K_comm]
    · rw [← map_qSerre, hS, map_zero]
  have h2 : qSerre k (q ^ C.d i) (m + 1) ((1 : Uq k q R) ⊗ₜ[k] E k q R i)
      ((1 : Uq k q R) ⊗ₜ[k] E k q R j) = 0 := by
    have := map_qSerre (Algebra.TensorProduct.includeRight :
      Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R) (q ^ C.d i) (m + 1) (E k q R i) (E k q R j)
    rw [hS, map_zero] at this
    simpa using this.symm
  rw [h1, h2, add_zero]

/-- The coproduct values of the `F_i` satisfy the quantum Serre relations. -/
theorem qSerre_comulF {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (comulF k q R i) (comulF k q R j) = 0 := by
  obtain ⟨m, hm, hm'⟩ := serreExp_eq (C := C) hij
  have hS := qSerre_F (k := k) (q := q) (R := R) hij
  rw [hm] at hS ⊢
  have hxy : (K k q R (-R.root i) ⊗ₜ[k] F k q R i) * (F k q R i ⊗ₜ[k] 1) =
      (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) •
        ((F k q R i ⊗ₜ[k] 1) * (K k q R (-R.root i) ⊗ₜ[k] F k q R i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_F,
      map_neg, neg_neg, pairing_root_self, TensorProduct.smul_tmul', mul_one, one_mul]
    congr 2
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  have hxw : (K k q R (-R.root i) ⊗ₜ[k] F k q R i) * (F k q R j ⊗ₜ[k] 1) =
      (((q ^ C.d i) ^ (-(m : ℤ)) : kˣ) : k) •
        ((F k q R j ⊗ₜ[k] 1) * (K k q R (-R.root i) ⊗ₜ[k] F k q R i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_F,
      map_neg, neg_neg, R.pairing_root, TensorProduct.smul_tmul', mul_one, one_mul]
    congr 2
    rw [← zpow_natCast, ← zpow_mul, hm', neg_neg]
  have hyz : (F k q R i ⊗ₜ[k] 1) * (K k q R (-R.root j) ⊗ₜ[k] F k q R j) =
      (((q ^ C.d i) ^ (m : ℤ) : kˣ) : k) •
        ((K k q R (-R.root j) ⊗ₜ[k] F k q R j) * (F k q R i ⊗ₜ[k] 1)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_F,
      map_neg, neg_neg, ← pairing_root_comm, R.pairing_root, TensorProduct.smul_tmul', smul_smul,
      mul_one, one_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add, hm']
    simp
  unfold comulF
  rw [add_comm (F k q R i ⊗ₜ[k] 1), add_comm (F k q R j ⊗ₜ[k] 1),
    qSerre_add_add (q ^ C.d i) m hxy hxw hyz]
  have h1 : qSerre k (q ^ C.d i) (m + 1) (K k q R (-R.root i) ⊗ₜ[k] F k q R i)
      (K k q R (-R.root j) ⊗ₜ[k] F k q R j) = 0 := by
    have e1 : K k q R (-R.root i) ⊗ₜ[k] F k q R i =
        (Algebra.TensorProduct.includeRight : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R)
            (F k q R i) *
          (K k q R (-R.root i) ⊗ₜ[k] (1 : Uq k q R)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have e2 : K k q R (-R.root j) ⊗ₜ[k] F k q R j =
        (Algebra.TensorProduct.includeRight : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R)
            (F k q R j) *
          (K k q R (-R.root j) ⊗ₜ[k] (1 : Uq k q R)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [e1, e2]
    refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ _ ?_ ?_ ?_ ?_ ?_
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, K_comm]
    · rw [← map_qSerre, hS, map_zero]
  have h2 : qSerre k (q ^ C.d i) (m + 1) (F k q R i ⊗ₜ[k] (1 : Uq k q R))
      (F k q R j ⊗ₜ[k] (1 : Uq k q R)) = 0 := by
    have := map_qSerre (Algebra.TensorProduct.includeLeft :
      Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R) (q ^ C.d i) (m + 1) (F k q R i) (F k q R j)
    rw [hS, map_zero] at this
    simpa using this.symm
  rw [h1, h2, add_zero]

/-- `K_μ (E_i x) = q ^ (pairing i μ) E_i (K_μ x)`. -/
theorem K_mul_E_assoc (μ : Λ) (i : I) (x : Uq k q R) :
    K k q R μ * (E k q R i * x) =
      ((q ^ R.pairing i μ : kˣ) : k) • (E k q R i * (K k q R μ * x)) := by
  rw [← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc]

/-- `K_μ (F_i x) = q ^ (-pairing i μ) F_i (K_μ x)`. -/
theorem K_mul_F_assoc (μ : Λ) (i : I) (x : Uq k q R) :
    K k q R μ * (F k q R i * x) =
      ((q ^ (-R.pairing i μ) : kˣ) : k) • (F k q R i * (K k q R μ * x)) := by
  rw [← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc]

/-- `K_μ (K_ν x) = K_(μ + ν) x`. -/
theorem K_mul_K_assoc (μ ν : Λ) (x : Uq k q R) :
    K k q R μ * (K k q R ν * x) = K k q R (μ + ν) * x := by
  rw [← mul_assoc, K_mul_K]

/-- The antipode value on `K_0` is the unit. -/
theorem antipodeK_zero : antipodeK k q R 0 = 1 := by
  simp [antipodeK]

/-- The antipode values on the `K_μ` multiply, in the opposite algebra, as the `K_μ` do. -/
theorem antipodeK_mul_antipodeK (μ ν : Λ) :
    antipodeK k q R μ * antipodeK k q R ν = antipodeK k q R (μ + ν) := by
  simp only [antipodeK, ← MulOpposite.op_mul, K_mul_K, neg_add_rev]

/-- The antipode values satisfy, in the opposite algebra, the relation
`K_μ E_i = q^(pairing i μ) E_i K_μ`. -/
theorem antipodeK_mul_antipodeE (μ : Λ) (i : I) :
    antipodeK k q R μ * antipodeE k q R i =
      ((q ^ R.pairing i μ : kˣ) : k) • (antipodeE k q R i * antipodeK k q R μ) := by
  simp only [antipodeK, antipodeE, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
  congr 1
  simp only [mul_assoc, K_mul_K, K_mul_E_assoc,
    smul_smul, neg_mul, mul_neg, smul_neg, ← Units.val_mul, ← zpow_add, map_neg,
    add_neg_cancel, zpow_zero, Units.val_one, one_smul, add_comm (-μ)]

/-- The antipode values satisfy, in the opposite algebra, the relation
`K_μ F_i = q^(-pairing i μ) F_i K_μ`. -/
theorem antipodeK_mul_antipodeF (μ : Λ) (i : I) :
    antipodeK k q R μ * antipodeF k q R i =
      ((q ^ (-R.pairing i μ) : kˣ) : k) • (antipodeF k q R i * antipodeK k q R μ) := by
  simp only [antipodeK, antipodeF, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
  congr 1
  simp only [mul_assoc, K_mul_F, K_mul_K, K_mul_F_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, neg_mul, mul_neg, smul_neg, ← Units.val_mul, ← zpow_add, map_neg,
    add_comm (-μ)]
  congr 4
  abel

/-- The antipode values satisfy, in the opposite algebra, the relation
`E_i F_i - F_i E_i = (q_i - q_i⁻¹)⁻¹ (K_i - K_i⁻¹)`. -/
theorem antipodeE_mul_antipodeF_sub (i : I) :
    antipodeE k q R i * antipodeF k q R i - antipodeF k q R i * antipodeE k q R i =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (antipodeK k q R (R.root i) - antipodeK k q R (-R.root i)) := by
  simp only [antipodeK, antipodeE, antipodeF, ← MulOpposite.op_mul, ← MulOpposite.op_smul,
    ← MulOpposite.op_sub, neg_neg]
  congr 1
  have h1 : K k q R (R.root i) * F k q R i * (E k q R i * K k q R (-R.root i)) =
      F k q R i * E k q R i := by
    simp only [mul_assoc, K_mul_F, K_mul_K, K_mul_E_assoc,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      add_neg_cancel, zpow_zero, Units.val_one, one_smul, K_zero, mul_one]
  have h2 : E k q R i * K k q R (-R.root i) * (K k q R (R.root i) * F k q R i) =
      E k q R i * F k q R i := by
    rw [mul_assoc, ← mul_assoc (K k q R (-R.root i)), K_neg_mul_K, one_mul]
  rw [neg_mul_neg, neg_mul_neg, h1, h2, ← neg_sub, E_mul_F_sub, ← smul_neg, neg_sub]

/-- The antipode values of `E_i` and `F_j` commute for `i ≠ j`. -/
theorem antipodeE_mul_antipodeF_comm {i j : I} (hij : i ≠ j) :
    antipodeE k q R i * antipodeF k q R j = antipodeF k q R j * antipodeE k q R i := by
  simp only [antipodeE, antipodeF, ← MulOpposite.op_mul]
  congr 1
  rw [neg_mul_neg, neg_mul_neg]
  simp only [mul_assoc, K_mul_F, K_mul_K, K_mul_E_assoc, K_mul_F_assoc,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add,
    ← mul_assoc (F k q R j), ← E_mul_F_comm hij, map_neg]
  rw [neg_neg, pairing_root_comm i j, add_comm (-R.root i)]

/-- The antipode values of the `E_i` satisfy, in the opposite algebra, the quantum Serre
relations. -/
theorem qSerre_antipodeE {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (antipodeE k q R i) (antipodeE k q R j) = 0 := by
  have e : ∀ l : I, antipodeE k q R l =
      MulOpposite.op (E k q R l * (-K k q R (-R.root l))) := fun l => by
    rw [antipodeE, mul_neg]
  rw [e i, e j]
  refine qSerre_op_eq_zero _ _ (qSerre_mul_right_eq_zero
    (a := ((q ^ R.pairing i (-R.root i) : kˣ) : k))
    (b := ((q ^ R.pairing j (-R.root i) : kˣ) : k)) _ _ ?_ ?_ ?_ ?_ (qSerre_E hij))
  · rw [neg_mul, K_mul_E, mul_neg, smul_neg]
  · rw [neg_mul, K_mul_E, mul_neg, smul_neg]
  · rw [neg_mul, K_mul_E, mul_neg, smul_neg, map_neg, map_neg, pairing_root_comm]
  · rw [neg_mul_neg, neg_mul_neg, K_comm]

/-- The antipode values of the `F_i` satisfy, in the opposite algebra, the quantum Serre
relations. -/
theorem qSerre_antipodeF {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (antipodeF k q R i) (antipodeF k q R j) = 0 := by
  have e : ∀ l : I, antipodeF k q R l = MulOpposite.op (F k q R l *
      ((-((q ^ (-R.pairing l (R.root l)) : kˣ) : k)) • K k q R (R.root l))) := fun l => by
    rw [antipodeF, K_mul_F, mul_smul_comm, neg_smul]
  rw [e i, e j]
  refine qSerre_op_eq_zero _ _ (qSerre_mul_right_eq_zero
    (a := ((q ^ (-R.pairing i (R.root i)) : kˣ) : k))
    (b := ((q ^ (-R.pairing j (R.root i)) : kˣ) : k)) _ _ ?_ ?_ ?_ ?_ (qSerre_F hij))
  · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm]
  · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm]
  · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm, pairing_root_comm]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, K_comm, mul_comm]

end Uq

end QuantumGroup
