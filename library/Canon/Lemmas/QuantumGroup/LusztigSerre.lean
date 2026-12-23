/-
The quantum Serre relations in Lusztig's algebra `f`.
-/
import Canon.QuantumGroup.Basic
import Canon.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.VermaOperator

/-!
# The quantum Serre relations in Lusztig's algebra `f`

Lusztig's algebra `f` of a Cartan datum is defined as the quotient of the free algebra on the
`θ_i` by the radical of Lusztig's form. This file proves that the generators of `f` satisfy the
quantum Serre relations (Lusztig, *Introduction to quantum groups*, Proposition 1.4.3).

The proof follows Lusztig: an element of `f` without constant term that is killed by all the skew
derivations `_k r` is zero, since the form is nondegenerate; and `_k r` of the quantum Serre
element vanishes, for `k = j` by Gauss's identity for Gaussian binomial coefficients and for
`k = i` by the absorption identity `[n choose m] [n - m] = [n choose m + 1] [m + 1]`.

## Main results

* `QuantumGroup.sum_qBinomial_mul_neg_pow_eq_zero`: Gauss's identity
  `∑ₖ (-1)ᵏ [n + 1 choose k]_v v^(-n k) = 0`.
* `QuantumGroup.LusztigAlgebraB.eq_zero_of_der_eq_zero`: the vanishing criterion in `f`.
* `QuantumGroup.LusztigAlgebraB.der_theta_pow`: the value of `_i r` on `θ_i ^ p`.
* `QuantumGroup.LusztigAlgebraB.qSerre_theta`: the quantum Serre relations in `f`.
-/

namespace QuantumGroup

/-- A sum of `f l + g l` over `l ≤ N` with `f N = 0` and `g 0 = 0` is the sum of
`f m + g (m + 1)` over `m < N`. -/
theorem sum_range_succ_add_shift {M : Type*} [AddCommMonoid M] (f g : ℕ → M) (N : ℕ)
    (hf : f N = 0) (hg : g 0 = 0) :
    ∑ l ∈ Finset.range (N + 1), (f l + g l) = ∑ m ∈ Finset.range N, (f m + g (m + 1)) := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ f, hf, add_zero, Finset.sum_range_succ' g, hg,
    add_zero, ← Finset.sum_add_distrib]

section Gauss

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- A natural power of an integer power of a unit. -/
theorem val_zpow_pow (a : ℤ) (k : ℕ) :
    ((v ^ a : Rˣ) : R) ^ k = ((v ^ (a * (k : ℤ)) : Rˣ) : R) := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]

/-- The generating polynomial `∑ₖ [n choose k] zᵏ` of the Gaussian binomial coefficients
satisfies `Qₙ₊₁(z) = (1 + vⁿ z) Qₙ(v⁻¹ z)`. -/
theorem sum_qBinomial_mul_pow_succ (n : ℕ) (z : R) :
    ∑ k ∈ Finset.range (n + 2), qBinomial v (n + 1) k * z ^ k =
      (1 + ((v ^ (n : ℤ) : Rˣ) : R) * z) *
        ∑ k ∈ Finset.range (n + 1), qBinomial v n k * (((v ^ (-1 : ℤ) : Rˣ) : R) * z) ^ k := by
  have key : ∀ k : ℕ, qBinomial v (n + 1) (k + 1) * z ^ (k + 1) =
      qBinomial v n (k + 1) * (((v ^ (-1 : ℤ) : Rˣ) : R) * z) ^ (k + 1) +
        ((v ^ (n : ℤ) : Rˣ) : R) * z *
          (qBinomial v n k * (((v ^ (-1 : ℤ) : Rˣ) : R) * z) ^ k) := by
    intro k
    have e1 : ((v ^ (-1 : ℤ) : Rˣ) : R) ^ (k + 1) = ((v ^ (-((k : ℤ) + 1)) : Rˣ) : R) := by
      rw [val_zpow_pow]
      exact val_zpow_congr v (by push_cast; ring)
    have e2 : ((v ^ (n : ℤ) : Rˣ) : R) * ((v ^ (-1 : ℤ) : Rˣ) : R) ^ k =
        ((v ^ ((n : ℤ) - (k : ℤ)) : Rˣ) : R) := by
      rw [val_zpow_pow, val_zpow_mul_val_zpow]
      ring
    rw [qBinomial_succ_succ, mul_pow, mul_pow, e1]
    linear_combination (-(qBinomial v n k * z ^ (k + 1))) * e2
  have h0 : ∑ k ∈ Finset.range (n + 1),
      qBinomial v n (k + 1) * (((v ^ (-1 : ℤ) : Rˣ) : R) * z) ^ (k + 1) + 1 =
      ∑ k ∈ Finset.range (n + 1), qBinomial v n k * (((v ^ (-1 : ℤ) : Rˣ) : R) * z) ^ k := by
    have h := Finset.sum_range_succ
      (fun k => qBinomial v n k * (((v ^ (-1 : ℤ) : Rˣ) : R) * z) ^ k) (n + 1)
    rw [Finset.sum_range_succ', qBinomial_eq_zero_of_lt v (Nat.lt_succ_self n)] at h
    simpa using h
  rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← h0]
  simp only [qBinomial_zero_right, pow_zero, mul_one]
  ring

/-- Gauss's identity: `∑ₖ (-1)ᵏ [n + 1 choose k] v^(-n k) = 0`. -/
theorem sum_qBinomial_mul_neg_pow_eq_zero (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), qBinomial v (n + 1) k * (-((v ^ (-(n : ℤ)) : Rˣ) : R)) ^ k = 0 := by
  rw [sum_qBinomial_mul_pow_succ, mul_neg, val_zpow_mul_neg, add_neg_cancel, zero_mul]

/-- Gauss's identity in the form met in the quantum Serre relations:
`∑ₗ (-1)ˡ [n + 1 choose l] (vⁿ)^(n + 1 - l) = 0`. -/
theorem sum_neg_one_pow_mul_qBinomial_mul_pow_sub (n : ℕ) :
    ∑ l ∈ Finset.range (n + 2),
      (-1 : R) ^ l * qBinomial v (n + 1) l * ((v ^ (n : ℤ) : Rˣ) : R) ^ (n + 1 - l) = 0 := by
  have h := sum_qBinomial_mul_neg_pow_eq_zero v n
  have e : ∀ l ∈ Finset.range (n + 2),
      (-1 : R) ^ l * qBinomial v (n + 1) l * ((v ^ (n : ℤ) : Rˣ) : R) ^ (n + 1 - l) =
        ((v ^ (n : ℤ) : Rˣ) : R) ^ (n + 1) *
          (qBinomial v (n + 1) l * (-((v ^ (-(n : ℤ)) : Rˣ) : R)) ^ l) := by
    intro l hl
    have hl' : l ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have e1 : ((v ^ (n : ℤ) : Rˣ) : R) ^ (n + 1) =
        ((v ^ (n : ℤ) : Rˣ) : R) ^ (n + 1 - l) * ((v ^ (n : ℤ) : Rˣ) : R) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hl']
    have e2 : ((v ^ (n : ℤ) : Rˣ) : R) ^ l * ((v ^ (-(n : ℤ)) : Rˣ) : R) ^ l = 1 := by
      rw [← mul_pow, val_zpow_mul_neg, one_pow]
    rw [e1, neg_pow]
    linear_combination (-((-1 : R) ^ l * qBinomial v (n + 1) l *
      ((v ^ (n : ℤ) : Rˣ) : R) ^ (n + 1 - l))) * e2
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, h, mul_zero]

/-- The geometric sum `∑_{s<p} v^(-2s)` is `v^(1-p) [p]`. -/
theorem sum_val_zpow_neg_two_pow (p : ℕ) :
    ∑ s ∈ Finset.range p, ((v ^ (-2 : ℤ) : Rˣ) : R) ^ s =
      ((v ^ (1 - (p : ℤ)) : Rˣ) : R) * qInt v (p : ℤ) := by
  rw [qInt_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [val_zpow_pow, val_zpow_mul_val_zpow]
  ring

/-- The cancellation of coefficients in `_i r` of the quantum Serre element. -/
theorem serre_coeff_cancel (n m : ℕ) (hm : m < n) :
    (-1 : R) ^ m * qBinomial v n m *
        ∑ s ∈ Finset.range (n - m), ((v ^ (-2 : ℤ) : Rˣ) : R) ^ s +
      (-1 : R) ^ (m + 1) * qBinomial v n (m + 1) *
        (((v ^ (-2 : ℤ) : Rˣ) : R) ^ (n - (m + 1)) * ((v ^ ((n : ℤ) - 1) : Rˣ) : R) *
          ∑ s ∈ Finset.range (m + 1), ((v ^ (-2 : ℤ) : Rˣ) : R) ^ s) = 0 := by
  have ab := qInt_mul_qBinomial_succ v n m
  have c1 : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := by omega
  have c2 : ((n - (m + 1) : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) - 1 := by omega
  have e1 : ((v ^ (1 - ((n - m : ℕ) : ℤ)) : Rˣ) : R) =
      ((v ^ (1 - (n : ℤ) + (m : ℤ)) : Rˣ) : R) := val_zpow_congr v (by rw [c1]; ring)
  have e2 : ((v ^ (-2 : ℤ) : Rˣ) : R) ^ (n - (m + 1)) * ((v ^ ((n : ℤ) - 1) : Rˣ) : R) *
      ((v ^ (1 - ((m + 1 : ℕ) : ℤ)) : Rˣ) : R) = ((v ^ (1 - (n : ℤ) + (m : ℤ)) : Rˣ) : R) := by
    rw [val_zpow_pow, val_zpow_mul_val_zpow v rfl, val_zpow_mul_val_zpow v rfl]
    refine val_zpow_congr v ?_
    rw [c2]
    push_cast
    ring
  rw [sum_val_zpow_neg_two_pow, sum_val_zpow_neg_two_pow, e1, c1]
  push_cast at e2 ⊢
  linear_combination ((-1 : R) ^ (m + 1) * qBinomial v n (m + 1) * qInt v ((m : ℤ) + 1)) * e2
    + ((-1 : R) ^ (m + 1) * ((v ^ (1 - (n : ℤ) + (m : ℤ)) : Rˣ) : R)) * ab

end Gauss

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- An element of `f` without constant term that is killed by every `_k r` is zero. -/
theorem eq_zero_of_der_eq_zero {z : LusztigAlgebraB C} (h1 : form C 1 z = 0)
    (hd : ∀ k, der C k z = 0) : z = 0 := by
  refine eq_zero_of_form_eq_zero C fun y => ?_
  rw [form_symm]
  induction y using induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      cases w with
      | nil => rw [LusztigFree.word_nil, map_one]; exact h1
      | cons k w =>
        rw [LusztigFree.word_cons, map_mul, mk_ι, form_theta_mul, hd k, map_zero, mul_zero]
    | hadd a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
    | hsmul c a ha => rw [map_smul, map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- A product with a factor `θ_j` has no constant term. -/
theorem form_one_mul_theta_mul (j : I) (x y : LusztigAlgebraB C) :
    form C 1 (x * theta C j * y) = 0 := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b =>
      rw [← mk_ι, ← map_mul, ← map_mul, ← map_one (mk C), form_mk, LusztigFree.form_symm,
        LusztigFree.form_apply_one, mul_assoc, map_mul, LusztigFree.algebraMapInv_ι_mul, mul_zero]

/-- `_k r (θ_i ^ p) = 0` for `k ≠ i`. -/
theorem der_theta_pow_of_ne {i k : I} (h : i ≠ k) (p : ℕ) : der C k (theta C i ^ p) = 0 := by
  induction p with
  | zero => rw [pow_zero, der_one]
  | succ p ih => rw [pow_succ', der_theta_mul, if_neg h, ih, mul_zero, smul_zero, add_zero]

/-- `_i r (θ_i ^ p) = (∑_{s<p} q^(-s (i·i))) θ_i ^ (p - 1)`. -/
theorem der_theta_pow (i : I) (p : ℕ) :
    der C i (theta C i ^ p) =
      (∑ s ∈ Finset.range p, ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) ^ s) •
        theta C i ^ (p - 1) := by
  induction p with
  | zero => rw [pow_zero, der_one, Finset.range_zero, Finset.sum_empty, zero_smul]
  | succ p ih =>
    rw [pow_succ', der_theta_mul, if_pos rfl, ih, Finset.sum_range_succ', mul_smul_comm, smul_smul,
      Nat.add_sub_cancel, pow_zero, add_smul, one_smul, add_comm]
    congr 1
    rcases p with _ | p
    · simp
    · rw [Nat.add_sub_cancel, ← pow_succ', Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun s _ => (pow_succ' _ _).symm

/-- `_k r` kills `θ_i ^ p θ_j θ_i ^ l` for `k` different from `i` and `j`. -/
theorem der_pow_mul_theta_mul_pow_of_ne {i j k : I} (hi : i ≠ k) (hj : j ≠ k) (p l : ℕ) :
    der C k (theta C i ^ p * theta C j * theta C i ^ l) = 0 := by
  rw [der_mul, der_mul, der_theta_pow_of_ne C hi, der_theta_pow_of_ne C hi, der_theta, if_neg hj,
    zero_mul, mul_zero, add_zero, zero_mul, mul_zero, add_zero]

/-- `_j r (θ_i ^ p θ_j θ_i ^ l) = q^(-p (j·i)) θ_i ^ (p + l)` for `i ≠ j`. -/
theorem der_pow_mul_theta_mul_pow_right {i j : I} (hij : i ≠ j) (p l : ℕ) :
    der C j (theta C i ^ p * theta C j * theta C i ^ l) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing j i)) ^ p • theta C i ^ (p + l) := by
  rw [der_mul, der_mul, der_theta_pow_of_ne C hij, der_theta_pow_of_ne C hij, der_theta,
    if_pos rfl, zero_mul, zero_add, mul_zero, add_zero, mul_one, twist_pow_theta, smul_mul_assoc,
    ← pow_add]

/-- `_i r (θ_i ^ p θ_j θ_i ^ l)` for `i ≠ j`, with `g_p = ∑_{s<p} q^(-s (i·i))`:
`g_p θ_i ^ (p - 1) θ_j θ_i ^ l + q^(-p (i·i)) q^(-i·j) g_l θ_i ^ p θ_j θ_i ^ (l - 1)`. -/
theorem der_pow_mul_theta_mul_pow_left {i j : I} (hij : i ≠ j) (p l : ℕ) :
    der C i (theta C i ^ p * theta C j * theta C i ^ l) =
      (∑ s ∈ Finset.range p, ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) ^ s) •
          (theta C i ^ (p - 1) * theta C j * theta C i ^ l) +
        (((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) ^ p *
            (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) *
            ∑ s ∈ Finset.range l, ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) ^ s) •
          (theta C i ^ p * theta C j * theta C i ^ (l - 1)) := by
  rw [der_mul, der_mul, der_theta, if_neg hij.symm, mul_zero, add_zero, der_theta_pow,
    der_theta_pow, map_mul, twist_pow_theta, twist_theta]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 2
  ring

/-- Integer powers of the unit `q_i = q ^ (d i)` of `ℚ(q)`. -/
theorem val_mk0_X_pow_zpow (i : I) (a : ℤ) :
    (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ a : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) = (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * a) := by
  rw [← zpow_natCast, ← zpow_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The quantum Serre relations hold in Lusztig's algebra `f`:
`∑ₗ (-1)ˡ [1 - a_ij choose l]_(q_i) θ_i^(1 - a_ij - l) θ_j θ_i^l = 0` for `i ≠ j`, where
`q_i = q ^ (d i)` (Lusztig, *Introduction to quantum groups*, Proposition 1.4.3). -/
theorem qSerre_theta {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (theta C i) (theta C j) = 0 := by
  have hcart : (C.serreExp i j : ℤ) = 1 - C.cartan i j :=
    Int.toNat_of_nonneg (by linarith [C.cartan_nonpos i j hij])
  obtain ⟨n, hn⟩ : ∃ n, C.serreExp i j = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by
      intro h0
      rw [h0, Nat.cast_zero] at hcart
      linarith [C.cartan_nonpos i j hij])
  rw [hn] at hcart ⊢
  have hii : (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (-2 : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    have e : -C.pairing i i = (C.d i : ℤ) * (-2) := by
      rw [CartanDatum.pairing, C.cartan_diag]
      ring
    rw [val_mk0_X_pow_zpow, e]
  have hij' : (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (((n + 1 : ℕ) : ℤ) - 1) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    have e : -C.pairing i j = (C.d i : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) := by
      rw [CartanDatum.pairing]
      linear_combination (-(C.d i : ℤ)) * hcart
    rw [val_mk0_X_pow_zpow, e]
  have hji : (RatFunc.X : RatFunc ℚ) ^ (-C.pairing j i) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (n : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    have e : -C.pairing j i = (C.d i : ℤ) * (n : ℤ) := by
      rw [CartanDatum.pairing, ← C.symm i j]
      push_cast at hcart
      linear_combination (-(C.d i : ℤ)) * hcart
    rw [val_mk0_X_pow_zpow, e]
  refine eq_zero_of_der_eq_zero C ?_ fun k => ?_
  · rw [qSerre, map_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [map_smul, form_one_mul_theta_mul, smul_zero]
  · rw [qSerre, map_sum]
    by_cases hik : i = k
    · subst hik
      simp only [map_smul, der_pow_mul_theta_mul_pow_left C hij, smul_add, hii, hij']
      refine (sum_range_succ_add_shift _ _ (n + 1) ?_ ?_).trans (Finset.sum_eq_zero fun m hm => ?_)
      · rw [Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_smul, smul_zero]
      · rw [Finset.range_zero, Finset.sum_empty, mul_zero, zero_smul, smul_zero]
      · rw [Nat.add_sub_cancel, Nat.sub_sub, smul_smul, smul_smul, ← add_smul,
          serre_coeff_cancel _ (n + 1) m (Finset.mem_range.mp hm), zero_smul]
    · by_cases hjk : j = k
      · subst hjk
        have e : ∀ l ∈ Finset.range (n + 1 + 1),
            der C j (((-1 : RatFunc ℚ) ^ l *
              qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (n + 1) l) •
                (theta C i ^ (n + 1 - l) * theta C j * theta C i ^ l)) =
              ((-1 : RatFunc ℚ) ^ l *
                qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (n + 1) l *
                (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (n : ℤ) :
                  (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (n + 1 - l)) • theta C i ^ (n + 1) := by
          intro l hl
          have hl' : l ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          rw [map_smul, der_pow_mul_theta_mul_pow_right C hij, smul_smul, hji,
            Nat.sub_add_cancel hl']
        rw [Finset.sum_congr rfl e, ← Finset.sum_smul,
          sum_neg_one_pow_mul_qBinomial_mul_pow_sub, zero_smul]
      · exact Finset.sum_eq_zero fun l _ => by
          rw [map_smul, der_pow_mul_theta_mul_pow_of_ne C hik hjk, smul_zero]

end LusztigAlgebraB

end QuantumGroup
