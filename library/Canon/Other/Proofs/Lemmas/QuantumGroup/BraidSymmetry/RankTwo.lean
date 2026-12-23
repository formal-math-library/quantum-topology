import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Symmetries
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Casimir

/-!
# Commutators of iterated q-commutators

For `j ≠ i` with `a i j = -r`, let `x n` and `y n` be the images in `U⁺` and `U⁻` of the `n`-th
q-commutator of `θ_i` with `θ_j`. The commutators of the `x m` with the `y n` are computed for
`n ≤ m ≤ r`; at `n = m = r` this is the commutator of the images of `E j` and `F j` under the
symmetry `T_i`.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

variable (D q) in
/-- The `m`-th power of `q_i`, as a scalar. -/
def qp (i : I) (m : ℤ) : k := (((q ^ D.d i) ^ m : kˣ) : k)

@[simp] lemma qp_zero (i : I) : qp D q i 0 = 1 := by simp [qp]

lemma qp_add (i : I) (m n : ℤ) : qp D q i (m + n) = qp D q i m * qp D q i n := by
  simp [qp, zpow_add]

lemma qp_mul_neg (i : I) (m : ℤ) : qp D q i m * qp D q i (-m) = 1 := by
  rw [← qp_add, add_neg_cancel, qp_zero]

lemma qp_ne_zero (i : I) (m : ℤ) : qp D q i m ≠ 0 := Units.ne_zero _

lemma qp_eq (i : I) (m : ℤ) : qp D q i m = ((q ^ ((D.d i : ℤ) * m) : kˣ) : k) := by
  rw [qp, zpow_mul, zpow_natCast]

variable (D q) in
/-- The scalar `q_i - q_i⁻¹`. -/
def qGap (i : I) : k := ((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ)

lemma qGap_mul_qNat (i : I) (n : ℕ) :
    qGap D q i * qNat (q ^ D.d i) n = qp D q i n - qp D q i (-n) :=
  sub_inv_mul_qNat (q ^ D.d i) n

lemma qGap_qi_ne_zero (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I) : qGap D q i ≠ 0 :=
  qi_sub_inv_ne_zero D hq i

lemma qNat_qi_ne_zero (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I) {n : ℕ} (hn : n ≠ 0) :
    qNat (q ^ D.d i) n ≠ 0 := fun h => by
  have e := qGap_mul_qNat (D := D) (q := q) i n
  rw [h, mul_zero, eq_comm, qp, qp] at e
  have := (sub_zpow_neg_eq_zero_iff (Pos.not_isOfFinOrder_qi D hq i)).1 e
  omega

lemma qFactorial_qi_ne_zero (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I) :
    ∀ n : ℕ, qFactorial (q ^ D.d i) n ≠ 0
  | 0 => by rw [qFactorial_zero]; exact one_ne_zero
  | n + 1 => by
    rw [qFactorial_succ]
    exact mul_ne_zero (qFactorial_qi_ne_zero hq i n) (qNat_qi_ne_zero hq i n.succ_ne_zero)

variable (D q) in
/-- The iterated q-commutator of `θ_i` with `θ_j`. -/
def iterComm (i j : I) (n : ℕ) : Pos D q := (Pos.qComm D q i ^ n) (theta D q j)

@[simp] lemma iterComm_zero (i j : I) : iterComm D q i j 0 = theta D q j := by simp [iterComm]

variable {i j : I} (hji : j ≠ i) {r : ℕ} (hr : D.a i j = -(r : ℤ))

include hji

lemma iterComm_mem (n : ℕ) :
    iterComm D q i j n ∈ Pos.degreePart D q (single i (n : ℤ) + single j 1) :=
  (Pos.qComm_pow_theta hji n).2

lemma rightDeriv_iterComm (n : ℕ) : Pos.rightDeriv D q i (iterComm D q i j n) = 0 :=
  (Pos.commutatorSubalgebra_spec (Algebra.subset_adjoin ⟨j, n, hji, rfl⟩)).1

include hr

omit hji in
lemma form_iter (n : ℕ) : D.form (single i (n : ℤ) + single j 1) (single i 1) =
    (D.d i : ℤ) * (2 * n - r) := by
  rw [map_add, LinearMap.add_apply, D.form_single, D.form_single, CartanDatum.dot_self,
    D.dot_comm j i, CartanDatum.dot, hr]
  ring

lemma twist_iterComm (n : ℕ) : Pos.twist D q (single i 1) (iterComm D q i j n) =
    qp D q i (2 * n - r) • iterComm D q i j n := by
  rw [Pos.twist_of_mem (iterComm_mem hji n), D.form_comm, form_iter hr, qp_eq]

lemma iterComm_succ (n : ℕ) : iterComm D q i j (n + 1) =
    theta D q i * iterComm D q i j n -
      qp D q i (2 * n - r) • (iterComm D q i j n * theta D q i) := by
  rw [iterComm, pow_succ', Module.End.mul_apply, ← iterComm, Pos.qComm_apply,
    twist_iterComm hji hr, smul_mul_assoc]

lemma iterComm_eq_zero : iterComm D q i j (r + 1) = 0 := by
  have e : (1 - D.a i j).toNat = r + 1 := by omega
  rw [iterComm, (Pos.qComm_pow_theta hji _).1, ← e, ← D.quantumSerre_eq_qCommIter q _ hji.symm,
    quantumSerre_theta q hji.symm]

/-- The left skew derivation by `θ_j` kills the commutators of positive length. -/
lemma leftDeriv_iterComm_other (n : ℕ) : Pos.leftDeriv D q j (iterComm D q i j (n + 1)) = 0 := by
  classical
  induction n with
  | zero =>
    rw [iterComm_succ hji hr, iterComm_zero, map_sub, map_smul, Pos.leftDeriv_mul,
      Pos.leftDeriv_mul, Pos.leftDeriv_theta, Pos.leftDeriv_theta]
    simp [hji.symm]
    rw [show D.dot j i = (D.d i : ℤ) * -(r : ℤ) by
      rw [D.dot_comm, CartanDatum.dot, hr], ← Units.val_zpow_eq_zpow_val, ← qp_eq, sub_self]
  | succ n ih =>
    rw [iterComm_succ hji hr (n + 1), map_sub, map_smul, Pos.leftDeriv_mul, Pos.leftDeriv_mul, ih,
      Pos.leftDeriv_theta, if_neg hji.symm]
    simp

/-- The right skew derivation by `θ_j` of a commutator is a power of `θ_i`. -/
lemma rightDeriv_iterComm_other (n : ℕ) : Pos.rightDeriv D q j (iterComm D q i j n) =
    (∏ t ∈ Finset.range n, (1 - qp D q i (2 * ((t : ℤ) - r)))) • theta D q i ^ n := by
  classical
  induction n with
  | zero => simp [Pos.rightDeriv_theta]
  | succ n ih =>
    rw [iterComm_succ hji hr, map_sub, map_smul, Pos.rightDeriv_mul, Pos.rightDeriv_mul, ih,
      Pos.rightDeriv_theta, if_neg hji.symm, Finset.prod_range_succ, Pos.twist_theta,
      D.form_single, show (1 : ℤ) * (1 * D.dot j i) = (D.d i : ℤ) * -(r : ℤ) by
        rw [D.dot_comm, CartanDatum.dot, hr]; ring, ← qp_eq]
    simp only [zero_mul, add_zero, mul_zero, zero_add, mul_smul_comm, smul_mul_assoc,
      ← pow_succ', ← pow_succ, smul_smul, ← sub_smul]
    congr 1
    rw [show (2 : ℤ) * ((n : ℤ) - r) = (2 * (n : ℤ) - r) + -(r : ℤ) by ring, qp_add]
    ring

omit hr in
/-- The skew derivations by other generators kill the commutators. -/
lemma leftDeriv_iterComm_of_ne {l : I} (hli : l ≠ i) (hlj : l ≠ j) (n : ℕ) :
    Pos.leftDeriv D q l (iterComm D q i j n) = 0 ∧
      Pos.rightDeriv D q l (iterComm D q i j n) = 0 := by
  classical
  induction n with
  | zero => simp [Pos.leftDeriv_theta, Pos.rightDeriv_theta, hlj.symm]
  | succ n ih =>
    have hr' : D.a i j = -((-D.a i j).toNat : ℤ) := by
      have := D.a_nonpos hji.symm; omega
    have e := iterComm_succ (q := q) hji hr' n
    rw [e, map_sub, map_smul, map_sub, map_smul, Pos.leftDeriv_mul, Pos.leftDeriv_mul,
      Pos.rightDeriv_mul, Pos.rightDeriv_mul, ih.1, ih.2, Pos.leftDeriv_theta,
      Pos.rightDeriv_theta, if_neg hli.symm]
    simp

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq

/-- The left skew derivation by `θ_i` lowers the length. -/
lemma leftDeriv_iterComm (n : ℕ) : qGap D q i • Pos.leftDeriv D q i (iterComm D q i j (n + 1)) =
    ((qp D q i (n + 1) - qp D q i (-(n + 1))) * (qp D q i ((r : ℤ) - n) - qp D q i ((n : ℤ) - r))
      * qp D q i (2 * n - r)) • iterComm D q i j n := by
  classical
  have hw : theta D q j ∈ Pos.sl2Weight D q hq i r := by
    refine ⟨by simp [Pos.rightDeriv_theta, hji], Module.End.mem_eigenspace_iff.2 ?_⟩
    have e := twist_iterComm (q := q) hji hr 0
    simpa [qp] using e
  have key := (Pos.isQuantumSl2Action_qComm hq i).e_f_pow hw n
  have he : Pos.leftDeriv D q i (theta D q j) = 0 := by simp [Pos.leftDeriv_theta, hji]
  simp only [LinearMap.comp_apply, he, map_zero, smul_zero, zero_add, AlgHom.toLinearMap_apply,
    one_mul] at key
  have key' := congrArg (Pos.twist D q (single i 1)) key
  rw [map_smul, Pos.twist_twist, add_neg_cancel, Pos.twist_zero, map_smul, ← iterComm,
    ← iterComm, twist_iterComm hji hr, smul_smul] at key'
  refine key'.trans ?_
  rw [qp, qp, qp, qp, neg_sub]
  rfl

/-- `F i` past `x (n + 1)`. -/
lemma F_mul_iterComm (n : ℕ) :
    (F i : QuantumGroup D.rootLattice q) * posHom D q (iterComm D q i j (n + 1)) =
      posHom D q (iterComm D q i j (n + 1)) * F i +
        ((qGap D q i)⁻¹ ^ 2 * ((qp D q i (n + 1) - qp D q i (-(n + 1))) *
          (qp D q i ((r : ℤ) - n) - qp D q i ((n : ℤ) - r)))) •
          (posHom D q (iterComm D q i j n) * K (-single i 1)) := by
  have hδ := qGap_qi_ne_zero (D := D) hq i
  have hl := congrArg (fun z => (qGap D q i)⁻¹ • z) (leftDeriv_iterComm hji hr hq n)
  simp only [smul_smul, inv_mul_cancel₀ hδ, one_smul] at hl
  rw [F_mul_posHom, rightDeriv_iterComm hji, map_zero, zero_mul, sub_zero, hl, map_smul,
    mul_smul_comm, K_mul_posHom, Pos.twist_of_mem (iterComm_mem hji n), map_smul, smul_mul_assoc,
    smul_smul, smul_smul, map_neg, LinearMap.neg_apply, D.form_comm, form_iter hr]
  congr 2
  rw [← mul_neg, ← qp_eq]
  rw [show ((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ) = qGap D q i from rfl]
  linear_combination ((qGap D q i)⁻¹ ^ 2 * (qp D q i (n + 1) - qp D q i (-(n + 1))) *
    (qp D q i ((r : ℤ) - n) - qp D q i ((n : ℤ) - r))) * qp_mul_neg (q := q) i (2 * n - r)

omit hji hr in
/-- `F i` past a power of `E i`. -/
lemma F_mul_E_pow (d : ℕ) : (F i : QuantumGroup D.rootLattice q) * E i ^ (d + 1) =
    E i ^ (d + 1) * F i - ((qGap D q i)⁻¹ * qNat (q ^ D.d i) (d + 1)) •
      (E i ^ d * (qp D q i d • K (single i 1) - qp D q i (-d) • K (-single i 1))) := by
  have _ := hq
  induction d with
  | zero =>
    have e := E_mul_F_self (R := D.rootLattice) (q := q) i
    rw [sub_eq_iff_eq_add] at e
    simp [qNat_one, e, qGap, Ki_eq, show D.rootLattice.root i = single i 1 from rfl]
  | succ d ih =>
    have h1 : (K (single i 1) : QuantumGroup D.rootLattice q) * E i =
        qp D q i 2 • (E i * K (single i 1)) := by
      rw [K_mul_E, qp_eq, D.rootLattice_coroot_single, D.a_self, one_mul]
    have h2 : (K (-single i 1) : QuantumGroup D.rootLattice q) * E i =
        qp D q i (-2) • (E i * K (-single i 1)) := by
      rw [K_mul_E, qp_eq, map_neg, D.rootLattice_coroot_single, D.a_self, one_mul]
    have e : (F i : QuantumGroup D.rootLattice q) * E i =
        E i * F i - (qGap D q i)⁻¹ • (K (single i 1) - K (-single i 1)) := by
      rw [qGap, show single i 1 = D.rootLattice.root i from rfl, ← Ki_eq,
        ← E_mul_F_self (R := D.rootLattice) (q := q) i, sub_sub_cancel]
    have n1 : qNat (q ^ D.d i) (d + 1 + 1) * qp D q i (d + 1) =
        qNat (q ^ D.d i) (d + 1) * qp D q i (d + 2) + 1 := by
      rw [qNat_add, qNat_one, add_mul]
      change qp D q i 1 * _ * _ + qp D q i _ * 1 * _ = _
      rw [mul_comm (qp D q i 1), mul_assoc, ← qp_add, mul_one, ← qp_add]
      push_cast
      rw [show (1 : ℤ) + (d + 1) = d + 2 by ring, show -((d : ℤ) + 1) + (d + 1) = 0 by ring,
        qp_zero]
    have n2 : qNat (q ^ D.d i) (d + 1 + 1) * qp D q i (-(d + 1)) =
        qNat (q ^ D.d i) (d + 1) * qp D q i (-(d + 2)) + 1 := by
      rw [show d + 1 + 1 = 1 + (d + 1) by omega, qNat_add, qNat_one, add_mul]
      change qp D q i _ * 1 * _ + qp D q i _ * _ * _ = _
      rw [mul_one, ← qp_add, mul_comm (qp D q i _), mul_assoc, ← qp_add]
      push_cast
      rw [show (d : ℤ) + 1 + -(d + 1) = 0 by ring, show -(1 : ℤ) + -(d + 1) = -(d + 2) by ring,
        qp_zero, add_comm]
    rw [pow_succ _ (d + 1), ← mul_assoc, ih, sub_mul, mul_assoc, e, smul_mul_assoc, mul_assoc,
      sub_mul, smul_mul_assoc, smul_mul_assoc, h1, h2]
    simp only [mul_sub, mul_smul_comm, smul_sub, smul_smul, ← mul_assoc, ← pow_succ]
    push_cast
    simp only [mul_assoc, n1, n2, ← qp_add, mul_add, mul_one, add_smul]
    rw [show (-(d : ℤ) + -2) = -(d + 2) by ring]
    module

omit hji hr hq

variable (D q) in
/-- The coefficient of the commutator of `x m` with `y n`, for `n ≤ m`. -/
def commCoeff (i j : I) (r m n : ℕ) : k :=
  (-(qGap D q i)⁻¹) ^ n * (qGap D q j)⁻¹ *
    (∏ t ∈ Finset.range m, (1 - qp D q i (2 * ((t : ℤ) - r)))) *
      ∏ u ∈ Finset.range n, (qNat (q ^ D.d i) (m - u) * qp D q i ((m : ℤ) - u - 1))

variable (D q) in
/-- The coefficient of the second group-like element in the commutator of `x n` with `y n`. -/
def commCoeffNeg (i j : I) (r n : ℕ) : k :=
  -(qGap D q j)⁻¹ * ∏ u ∈ Finset.range n,
    -(qNat (q ^ D.d i) (u + 1) * qNat (q ^ D.d i) (r - u) * qp D q i (2 * u - r))

variable (D q) in
/-- The commutator of `x m` with `y n`. -/
def iterBracket (i j l : I) (m n : ℕ) : QuantumGroup D.rootLattice q :=
  posHom D q (iterComm D q i j m) * negHom D q (iterComm D q i l n) -
    negHom D q (iterComm D q i l n) * posHom D q (iterComm D q i j m)

include hq in
lemma commCoeff_succ {m n : ℕ} (hm : m < r) :
    (qGap D q i)⁻¹ * qNat (q ^ D.d i) (m + 1 - n) * qp D q i ((n : ℤ) - m) *
        commCoeff D q i j r (m + 1) n =
      qNat (q ^ D.d i) (m + 1) * qNat (q ^ D.d i) (r - m) * qp D q i (2 * n - r) *
        commCoeff D q i j r m n := by
  have hP : (∏ u ∈ Finset.range n, (qNat (q ^ D.d i) (m + 1 - u) *
        qp D q i (((m + 1 : ℕ) : ℤ) - u - 1))) * qNat (q ^ D.d i) (m + 1 - n) =
      qNat (q ^ D.d i) (m + 1) * qp D q i n *
        ∏ u ∈ Finset.range n, (qNat (q ^ D.d i) (m - u) * qp D q i ((m : ℤ) - u - 1)) := by
    simp only [Finset.prod_mul_distrib]
    have h1 : (∏ u ∈ Finset.range n, qNat (q ^ D.d i) (m + 1 - u)) *
        qNat (q ^ D.d i) (m + 1 - n) =
          qNat (q ^ D.d i) (m + 1) * ∏ u ∈ Finset.range n, qNat (q ^ D.d i) (m - u) := by
      rw [← Finset.prod_range_succ, Finset.prod_range_succ']
      simp [mul_comm]
    have h2 : ∏ u ∈ Finset.range n, qp D q i (((m + 1 : ℕ) : ℤ) - u - 1) =
        qp D q i n * ∏ u ∈ Finset.range n, qp D q i ((m : ℤ) - u - 1) := by
      clear h1
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, mul_assoc, mul_left_comm
          (qp D q i ((n + 1 : ℕ) : ℤ)), ← qp_add, mul_left_comm (qp D q i (n : ℤ)), ← qp_add]
        congr 2
        push_cast
        ring
    rw [mul_right_comm, h1, h2]
    ring
  have hg : qp D q i ((m : ℤ) - r) * (qGap D q i * qNat (q ^ D.d i) (r - m)) =
      1 - qp D q i (2 * ((m : ℤ) - r)) := by
    rw [qGap_mul_qNat, mul_sub, ← qp_add, ← qp_add, Nat.cast_sub hm.le,
      show (m : ℤ) - r + ((r : ℤ) - m) = 0 by ring,
      show (m : ℤ) - r + -((r : ℤ) - m) = 2 * ((m : ℤ) - r) by ring, qp_zero]
  simp only [commCoeff, Finset.prod_range_succ _ m, ← hg]
  rw [show (2 : ℤ) * n - r = ((m : ℤ) - r) + (n - m) + n by ring, qp_add, qp_add]
  linear_combination ((-(qGap D q i)⁻¹) ^ n * (qGap D q j)⁻¹ * (qGap D q i)⁻¹ * qGap D q i *
      (∏ t ∈ Finset.range m, (1 - qp D q i (2 * ((t : ℤ) - r)))) * qNat (q ^ D.d i) (r - m) *
      qp D q i ((m : ℤ) - r) * qp D q i ((n : ℤ) - m)) * hP +
    (qNat (q ^ D.d i) (m + 1) * qNat (q ^ D.d i) (r - m) * qp D q i ((m : ℤ) - r) *
      qp D q i ((n : ℤ) - m) * qp D q i n * ((-(qGap D q i)⁻¹) ^ n * (qGap D q j)⁻¹ *
      (∏ t ∈ Finset.range m, (1 - qp D q i (2 * ((t : ℤ) - r)))) *
      ∏ u ∈ Finset.range n, (qNat (q ^ D.d i) (m - u) * qp D q i ((m : ℤ) - u - 1)))) *
      inv_mul_cancel₀ (qGap_qi_ne_zero (D := D) hq i)

section Bracket

include hji hr hq

lemma F_mul_iterComm_of_lt {n : ℕ} (hn : n < r) :
    (F i : QuantumGroup D.rootLattice q) * posHom D q (iterComm D q i j (n + 1)) =
      posHom D q (iterComm D q i j (n + 1)) * F i +
        (qNat (q ^ D.d i) (n + 1) * qNat (q ^ D.d i) (r - n)) •
          (posHom D q (iterComm D q i j n) * K (-single i 1)) := by
  rw [F_mul_iterComm hji hr hq]
  congr 2
  have h1 := qGap_mul_qNat (D := D) (q := q) i (n + 1)
  have h2 := qGap_mul_qNat (D := D) (q := q) i (r - n)
  push_cast [Nat.cast_sub hn.le] at h1 h2
  rw [← h1, show (n : ℤ) - r = -((r : ℤ) - n) by ring, ← h2]
  linear_combination (qNat (q ^ D.d i) (n + 1) * qNat (q ^ D.d i) (r - n) *
    ((qGap D q i)⁻¹ * qGap D q i + 1)) * inv_mul_cancel₀ (qGap_qi_ne_zero (D := D) hq i)

omit hq in
lemma negHom_iterComm_succ (n : ℕ) : negHom D q (iterComm D q i j (n + 1)) =
    F i * negHom D q (iterComm D q i j n) -
      qp D q i (2 * n - r) • (negHom D q (iterComm D q i j n) * F i) := by
  rw [iterComm_succ hji hr, map_sub, map_smul, map_mul, map_mul, negHom_theta]

omit hq in
lemma K_neg_mul_negHom_iterComm (n : ℕ) :
    (K (-single i 1) : QuantumGroup D.rootLattice q) * negHom D q (iterComm D q i j n) =
      qp D q i (2 * n - r) • (negHom D q (iterComm D q i j n) * K (-single i 1)) := by
  rw [K_mul_negHom, neg_neg, twist_iterComm hji hr, map_smul, smul_mul_assoc]

omit hji hr hq in
/-- The recursion of the commutators. -/
lemma iterBracket_succ {l : I} (hli : l ≠ i) {s : ℕ} (hs : D.a i l = -(s : ℤ)) {m n : ℕ} {c : k}
    (hF : (F i : QuantumGroup D.rootLattice q) * posHom D q (iterComm D q i j (m + 1)) =
      posHom D q (iterComm D q i j (m + 1)) * F i +
        c • (posHom D q (iterComm D q i j m) * K (-single i 1))) :
    iterBracket D q i j l (m + 1) (n + 1) =
      F i * iterBracket D q i j l (m + 1) n -
        qp D q i (2 * n - s) • (iterBracket D q i j l (m + 1) n * F i) -
        (c * qp D q i (2 * n - s)) • (iterBracket D q i j l m n * K (-single i 1)) := by
  set x := posHom D q (iterComm D q i j (m + 1)) with hx
  set x' := posHom D q (iterComm D q i j m) with hx'
  set y := negHom D q (iterComm D q i l n) with hy
  set L : QuantumGroup D.rootLattice q := K (-single i 1) with hL
  have hK : L * y = qp D q i (2 * n - s) • (y * L) := K_neg_mul_negHom_iterComm hli hs n
  have hF' : x * F i = F i * x - c • (x' * L) := by rw [hF, add_sub_cancel_right]
  have h1 : x * (F i * y) = F i * (x * y) - (c * qp D q i (2 * n - s)) • (x' * (y * L)) := by
    rw [← mul_assoc, hF', sub_mul, smul_mul_assoc, mul_assoc, mul_assoc, hK, mul_smul_comm,
      smul_smul]
  have h2 : y * (F i * x) = y * (x * F i) + c • (y * (x' * L)) := by
    rw [hF, mul_add, mul_smul_comm]
  rw [iterBracket, iterBracket, iterBracket, negHom_iterComm_succ hli hs, ← hx, ← hx', ← hy]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, h1, h2, smul_add,
    smul_sub, smul_smul]
  module

omit hji hr hq in
lemma K_mul_F_iter (hr : D.a i j = -(r : ℤ)) (n : ℕ) :
    qp D q i (2 * n - r) •
        ((K (single i (n : ℤ) + single j 1) : QuantumGroup D.rootLattice q) * F i) =
      F i * K (single i (n : ℤ) + single j 1) := by
  rw [K_mul_F, rootLattice_exponent, form_iter hr, ← mul_neg, ← qp_eq, smul_smul, qp_mul_neg,
    one_smul]

/-- The commutators of the `x m` with the `y n`. -/
theorem iterBracket_eq : ∀ n m : ℕ, n ≤ m → m ≤ r →
    iterBracket D q i j j m n = commCoeff D q i j r m n • (E i ^ (m - n) *
        K (single i (n : ℤ) + single j 1)) +
      if n = m then commCoeffNeg D q i j r n • K (-(single i (n : ℤ) + single j 1)) else 0 := by
  intro n
  induction n with
  | zero =>
    intro m _ _
    rw [iterBracket, iterComm_zero, negHom_theta]
    rcases m with _ | m
    · have e := E_mul_F_self (R := D.rootLattice) (q := q) j
      rw [iterComm_zero, posHom_theta, e]
      simp [commCoeff, commCoeffNeg, Ki_eq, show D.rootLattice.root j = single j 1 from rfl,
        qGap, sub_eq_add_neg]
    · rw [F_mul_posHom, leftDeriv_iterComm_other hji hr, rightDeriv_iterComm_other hji hr,
        if_neg (Nat.succ_ne_zero m).symm]
      simp [commCoeff, qGap, smul_smul]
  | succ n ih =>
    intro m' hnm hm
    obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
    have hnm' : n ≤ m := by omega
    rw [iterBracket_succ hji hr (F_mul_iterComm_of_lt hji hr hq (show m < r by omega)),
      ih (m + 1) (by omega) hm, ih m hnm' (by omega), if_neg (by omega : ¬n = m + 1), add_zero]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm'
    set ν : I →₀ ℤ := single i (n : ℤ) + single j 1 with hν
    have hν' : single i ((n + 1 : ℕ) : ℤ) + single j 1 = single i 1 + ν := by
      rw [hν, Nat.cast_succ, add_comm (n : ℤ), single_add, add_assoc]
    have hkey : commCoeff D q i j r (n + d + 1) n *
        ((qGap D q i)⁻¹ * qNat (q ^ D.d i) (d + 1)) * qp D q i (-(d : ℤ)) =
        qNat (q ^ D.d i) (n + d + 1) * qNat (q ^ D.d i) (r - (n + d)) * qp D q i (2 * n - r) *
          commCoeff D q i j r (n + d) n := by
      have e := commCoeff_succ (D := D) (q := q) (i := i) (j := j) (n := n) hq
        (show n + d < r by omega)
      rw [show n + d + 1 - n = d + 1 by omega, show (n : ℤ) - (n + d : ℕ) = -(d : ℤ) by
        push_cast; ring] at e
      rw [← e]
      ring
    have htop : commCoeff D q i j r (n + d + 1) (n + 1) = -(commCoeff D q i j r (n + d + 1) n *
        ((qGap D q i)⁻¹ * qNat (q ^ D.d i) (d + 1)) * qp D q i d) := by
      rw [commCoeff, commCoeff, Finset.prod_range_succ _ n, pow_succ,
        show n + d + 1 - n = d + 1 by omega,
        show ((n + d + 1 : ℕ) : ℤ) - n - 1 = (d : ℤ) by push_cast; ring]
      ring
    have hA : (F i : QuantumGroup D.rootLattice q) * (E i ^ (d + 1) * K ν) -
        qp D q i (2 * n - r) • (E i ^ (d + 1) * (K ν * F i)) =
        -((qGap D q i)⁻¹ * qNat (q ^ D.d i) (d + 1)) •
          (E i ^ d * (qp D q i d • K (single i 1) - qp D q i (-d) • K (-single i 1)) * K ν) := by
      rw [← mul_smul_comm, hν, K_mul_F_iter hr, ← hν, ← mul_assoc, ← mul_assoc,
        F_mul_E_pow hq, sub_mul, smul_mul_assoc, sub_sub_cancel_left, neg_smul]
    rw [show n + d + 1 - n = d + 1 by omega, show n + d - n = d by omega,
      show n + d + 1 - (n + 1) = d by omega, mul_smul_comm (commCoeff D q i j r (n + d + 1) n),
      smul_mul_assoc (commCoeff D q i j r (n + d + 1) n), mul_assoc (E i ^ (d + 1)),
      smul_comm (qp D q i (2 * n - r)) (commCoeff D q i j r (n + d + 1) n), ← smul_sub, hA, hν',
      htop]
    simp only [smul_mul_assoc, mul_assoc, sub_mul, mul_sub, K_mul_K, add_mul, smul_add,
      smul_sub, smul_smul, mul_smul_comm]
    rw [show -single i (1 : ℤ) + ν = ν + -single i 1 from add_comm _ _]
    by_cases hd : n = n + d
    · obtain rfl : d = 0 := by omega
      have hneg : commCoeffNeg D q i j r (n + 1) = commCoeffNeg D q i j r n *
          -(qNat (q ^ D.d i) (n + 1) * qNat (q ^ D.d i) (r - n) * qp D q i (2 * n - r)) := by
        simp only [commCoeffNeg, Finset.prod_range_succ, mul_assoc]
      simp only [add_zero] at hkey ⊢
      simp only [if_true, hneg, smul_mul_assoc, K_mul_K, smul_smul]
      rw [show -ν + -single i 1 = -(single i 1 + ν) by abel]
      match_scalars <;> first | ring1 | linear_combination hkey
    · rw [if_neg hd, if_neg (by omega)]
      simp only [zero_mul, smul_zero, add_zero]
      match_scalars <;> first | ring1 | linear_combination hkey

/-- The commutator of the images of `E j` and `F j` under the symmetry, up to scaling. -/
theorem iterBracket_top :
    iterBracket D q i j j r r = ((-1 : k) ^ r * qFactorial (q ^ D.d i) r ^ 2 * qp D q i (-r) *
      (qGap D q j)⁻¹) • (K (single i (r : ℤ) + single j 1) -
        K (-(single i (r : ℤ) + single j 1))) := by
  rw [iterBracket_eq hji hr hq r r le_rfl le_rfl, if_pos rfl, Nat.sub_self, pow_zero, one_mul,
    smul_sub, sub_eq_add_neg, ← neg_smul]
  have hfac : ∏ u ∈ Finset.range r, qNat (q ^ D.d i) (u + 1) = qFactorial (q ^ D.d i) r := by
    simp [qFactorial, ← qInt_natCast]
  have hfac' : ∏ u ∈ Finset.range r, qNat (q ^ D.d i) (r - u) = qFactorial (q ^ D.d i) r := by
    rw [← hfac, ← Finset.prod_range_reflect (fun u => qNat (q ^ D.d i) (u + 1))]
    refine Finset.prod_congr rfl fun u hu => ?_
    have := Finset.mem_range.1 hu
    congr 1
    omega
  have hqp : (qp D q i (-1)) ^ r = qp D q i (-r) := by
    simp only [qp, ← Units.val_pow_eq_pow_val, ← zpow_natCast ((q ^ D.d i) ^ (-1 : ℤ)), ← zpow_mul,
      neg_one_mul]
  congr 1
  · congr 1
    rw [commCoeff, neg_pow, Finset.prod_mul_distrib]
    have hπ : ∀ t ∈ Finset.range r, 1 - qp D q i (2 * ((t : ℤ) - r)) =
        qp D q i ((t : ℤ) - r) * (qGap D q i * qNat (q ^ D.d i) (r - t)) := fun t ht => by
      rw [qGap_mul_qNat, mul_sub (qp D q i ((t : ℤ) - r)), ← qp_add, ← qp_add,
        Nat.cast_sub (Finset.mem_range.1 ht).le, show (t : ℤ) - r + ((r : ℤ) - t) = 0 by ring,
        show (t : ℤ) - r + -((r : ℤ) - t) = 2 * ((t : ℤ) - r) by ring, qp_zero]
    rw [Finset.prod_congr rfl hπ, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, hfac']
    have hc : (∏ t ∈ Finset.range r, qp D q i ((t : ℤ) - r)) *
        ∏ u ∈ Finset.range r, qp D q i ((r : ℤ) - u - 1) = qp D q i (-r) := by
      rw [← Finset.prod_mul_distrib, ← hqp, ← Finset.card_range r, ← Finset.prod_const,
        Finset.card_range]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [← qp_add]
      congr 1
      ring
    have hg := mul_pow (qGap D q i)⁻¹ (qGap D q i) r
    rw [inv_mul_cancel₀ (qGap_qi_ne_zero hq i), one_pow] at hg
    linear_combination ((-1 : k) ^ r * ((qGap D q i)⁻¹) ^ r * (qGap D q i) ^ r *
        qFactorial (q ^ D.d i) r ^ 2 * (qGap D q j)⁻¹) * hc -
      ((-1 : k) ^ r * qFactorial (q ^ D.d i) r ^ 2 * qp D q i (-r) * (qGap D q j)⁻¹) * hg
  · congr 1
    rw [commCoeffNeg, Finset.prod_neg, Finset.card_range, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, hfac, hfac']
    have hc : ∏ u ∈ Finset.range r, qp D q i (2 * u - r) = qp D q i (-r) := by
      have hrefl : ∏ u ∈ Finset.range r, qp D q i (u : ℤ) =
          ∏ u ∈ Finset.range r, qp D q i ((r : ℤ) - u - 1) := by
        rw [← Finset.prod_range_reflect (fun u => qp D q i (u : ℤ))]
        refine Finset.prod_congr rfl fun u hu => ?_
        have := Finset.mem_range.1 hu
        congr 1
        omega
      calc _ = (∏ u ∈ Finset.range r, qp D q i (u : ℤ)) *
            ∏ u ∈ Finset.range r, qp D q i ((u : ℤ) - r) := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun u _ => by rw [← qp_add]; congr 1; ring
        _ = ∏ u ∈ Finset.range r, (qp D q i ((r : ℤ) - u - 1) * qp D q i ((u : ℤ) - r)) := by
              rw [hrefl, Finset.prod_mul_distrib]
        _ = (qp D q i (-1)) ^ r := by
              rw [← Finset.card_range r, ← Finset.prod_const, Finset.card_range]
              exact Finset.prod_congr rfl fun u _ => by rw [← qp_add]; congr 1; ring
        _ = _ := hqp
    rw [hc]
    ring

omit hr in
/-- Commutators of the iterated commutators of two different generators vanish. -/
theorem iterBracket_of_ne {l : I} (hli : l ≠ i) (hlj : l ≠ j) :
    ∀ n m : ℕ, iterBracket D q i j l m n = 0 := by
  classical
  have hji' : D.a i j = -((-D.a i j).toNat : ℤ) := by
    have := D.a_nonpos hji.symm; omega
  have hli' : D.a i l = -((-D.a i l).toNat : ℤ) := by
    have := D.a_nonpos hli.symm; omega
  intro n
  induction n with
  | zero =>
    intro m
    obtain ⟨h1, h2⟩ := leftDeriv_iterComm_of_ne (q := q) hji hli hlj m
    rw [iterBracket, iterComm_zero, negHom_theta, F_mul_posHom, h1, h2]
    simp
  | succ n ih =>
    intro m
    rcases m with _ | m
    · obtain ⟨h1, h2⟩ := leftDeriv_iterComm_of_ne (q := q) hli hji hlj.symm (n + 1)
      rw [iterBracket, iterComm_zero, posHom_theta, E_mul_negHom, h1, h2]
      simp
    · rw [iterBracket_succ hli hli' (F_mul_iterComm hji hji' hq m), ih, ih]
      simp

end Bracket

end Canon.QuantumGroup

end
