import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Transport
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegerForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.RootVectors
import Canon.Other.Proofs.Lemmas.QuantumGroup.QCommutatorPower
import Canon.Other.Proofs.QuantumGroup.LusztigForm
import Canon.Other.Proofs.QuantumGroup.PBW

/-!
# The symmetries preserve the integral form

For `j ≠ i` with `r = -a i j` the image of `E j ^ (n)` under `T_i` is
`∑ (-1)^s q_i^(-s) E i ^ (r n - s) * E j ^ (n) * E i ^ (s)` in divided powers: the top iterated
q-commutator of `E i` on a power of `E j` is a power of the top one on `E j`. So the symmetries
preserve Lusztig's form over `ℤ[q, q⁻¹]`, and the divided root monomials of every word lie in it
and hence in the form over `ℚ[q, q⁻¹]`.

## Main statements

* `Canon.QuantumGroup.braidEquiv_dividedE_of_ne`, `Canon.QuantumGroup.braidEquiv_dividedE_self`:
  the images of the divided powers.
* `Canon.QuantumGroup.braidEquiv_mem_integerForm`: the symmetries preserve the form over
  `ℤ[q, q⁻¹]`.
* `Canon.QuantumGroup.inv_qFactorial_smul_rootVectorE_pow_mem`,
  `Canon.QuantumGroup.inv_qFactorial_smul_rootVectorF_pow_mem`: the divided powers of the root
  vectors of every word are integral.
-/

noncomputable section

open Finsupp (single)

namespace Canon.QuantumGroup

open RootDatum.TriangularModel lusztigForm
open NegativeHalf (qVar_pow_ne_one)

variable {I : Type*} {D : CartanDatum I}

section Formula

variable {k : Type*} [Field k] {q : kˣ} (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {i j : I} (hji : j ≠ i)
  {r : ℕ} (hr : D.a i j = -(r : ℤ))

include hq hji hr

lemma qFactorial_smul_braidE : qFactorial (q ^ D.d i) r • braidE D q i j =
    qCommIter (q ^ D.d i) (-(r : ℤ)) (E i : QuantumGroup D.rootLattice q) (E j) r := by
  rw [braidE_of_ne hq hji hr, smul_inv_smul₀ (qFactorial_qi_ne_zero hq i r),
    iterComm_eq_qCommIter hji, map_qCommIter, posHom_theta, posHom_theta, hr]

/-- The `n`-th power of the image of `E j` as an expansion in powers of `E i` and `E j`. -/
theorem braidE_pow (n : ℕ) : braidE D q i j ^ n = ∑ s ∈ Finset.range (r * n + 1),
    ((-1 : k) ^ s * qp D q i (-(s : ℤ))) •
      (((qFactorial (q ^ D.d i) (r * n - s))⁻¹ • E i ^ (r * n - s)) * E j ^ n *
        ((qFactorial (q ^ D.d i) s)⁻¹ • E i ^ s)) := by
  have hf := fun m => qFactorial_qi_ne_zero (D := D) hq i m
  have hy : qCommIter (q ^ D.d i) (-(r : ℤ)) (E i : QuantumGroup D.rootLattice q) (E j) (r + 1) =
      0 := by
    rw [← hr, show r + 1 = (1 - D.a i j).toNat by omega,
      ← D.quantumSerre_eq_qCommIter q (fun l => (E l : QuantumGroup D.rootLattice q)) hji.symm,
      quantumSerre_E hji.symm]
  have key := qFactorial_pow_smul_qCommIter_pow hy n
  rw [← qFactorial_smul_braidE hq hji hr, smul_pow, smul_comm] at key
  replace key := smul_right_injective _ (pow_ne_zero n (hf r)) key
  rw [← inv_smul_smul₀ (hf (r * n)) (braidE D q i j ^ n), ← key, qCommIter_eq_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e := inv_qFactorial_mul_qBinom (D := D) hq i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, qp]
  congr 1
  rw [show (s : ℤ) * (-((r * n : ℕ) : ℤ) + (r * n : ℕ) - 1) = -(s : ℤ) by ring, mul_inv] at *
  linear_combination ((-1 : k) ^ s * (((q ^ D.d i) ^ (-(s : ℤ)) : kˣ) : k)) * e

end Formula

/-- The image of a divided power of `E j` under `T_i`, for `j ≠ i`. -/
theorem braidEquiv_dividedE_of_ne {i j : I} (hji : j ≠ i) {r : ℕ} (hr : D.a i j = -(r : ℤ))
    (n : ℕ) : braidEquiv D qVar_pow_ne_one i (dividedE j n) = ∑ s ∈ Finset.range (r * n + 1),
      ((-1 : RatFunc ℚ) ^ s * qp D qVar i (-(s : ℤ))) •
        (dividedE i (r * n - s) * dividedE j n * dividedE i s) := by
  rw [dividedE, map_smul, map_pow, braidEquiv_E, braidE_pow qVar_pow_ne_one hji hr,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [dividedE, smul_mul_assoc, mul_smul_comm, smul_smul]
  ring_nf

lemma flipScalar_pow_smul_mem_integerForm (i j : I) (n : ℕ) {x : GenericQuantumGroup D}
    (hx : x ∈ integerForm D) : flipScalar D qVar i j ^ n • x ∈ integerForm D := by
  have hqp : ∀ (a : ℤ) (m : ℕ) (y : GenericQuantumGroup D), y ∈ integerForm D →
      qp D qVar i a ^ m • y ∈ integerForm D := fun a m y hy => by
    rw [qp, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← zpow_natCast qVar (D.d i),
      ← zpow_mul]
    exact qVar_zpow_smul_mem_integerForm _ hy
  rw [flipScalar]
  split_ifs
  · exact hqp _ _ _ hx
  · rw [← pow_mul, neg_pow, mul_smul]
    exact neg_one_pow_smul_mem_integerForm _ (hqp _ _ _ hx)

lemma flipHom_dividedE (i : I) (n : ℕ) :
    flipHom D.rootLattice qVar (dividedE i n) = dividedF i n := by
  simp [dividedE, dividedF]

lemma flipHom_dividedF (i : I) (n : ℕ) :
    flipHom D.rootLattice qVar (dividedF i n) = dividedE i n := by
  simp [dividedE, dividedF]

/-- The form over `ℤ[q, q⁻¹]` is stable under the exchange of the `E j` and the `F j`. -/
lemma flipHom_mem_integerForm {x : GenericQuantumGroup D} (hx : x ∈ integerForm D) :
    flipHom D.rootLattice qVar x ∈ integerForm D := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ((⟨⟨l, n⟩, rfl⟩ | ⟨⟨l, n⟩, rfl⟩) | ⟨γ, rfl⟩) | ⟨a, rfl⟩
    · rw [flipHom_dividedE]; exact dividedF_mem_integerForm l n
    · rw [flipHom_dividedF]; exact dividedE_mem_integerForm l n
    · rw [flipHom_K]; exact K_mem_integerForm _
    · rw [map_smul, map_one]; exact qVar_zpow_smul_mem_integerForm _ (one_mem _)
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | neg a _ ha => rw [map_neg]; exact neg_mem ha
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- The image of a divided power of `E i` under `T_i`. -/
theorem braidEquiv_dividedE_self (j : I) (n : ℕ) :
    braidEquiv D qVar_pow_ne_one j (dividedE j n) = (-1 : RatFunc ℚ) ^ n •
      (((qVar ^ D.d j) ^ (-((n : ℤ) * ((n : ℤ) - 1))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (dividedF j n * K ((n : ℤ) • D.rootLattice.root j)) := by
  have h : ((F j : GenericQuantumGroup D) * K (D.rootLattice.root j)) ^ n =
      (((qVar ^ D.d j) ^ (-((n : ℤ) * ((n : ℤ) - 1))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (F j ^ n * K ((n : ℤ) • D.rootLattice.root j)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, smul_mul_assoc, mul_assoc (F j ^ n), ← mul_assoc (K _) (F j),
        K_zsmul_mul_F, smul_mul_assoc, mul_assoc (F j), K_mul_K, mul_smul_comm, smul_smul,
        ← mul_assoc, ← pow_succ, ← Units.val_mul, ← zpow_add, Nat.cast_succ, add_smul, one_smul]
      congr 3
      ring
  rw [dividedE, map_smul, map_pow, braidEquiv_E, braidE_self,
    show single j (1 : ℤ) = D.rootLattice.root j from rfl, ← neg_one_smul (RatFunc ℚ) (F j * K _),
    smul_pow, h, smul_smul, smul_smul,
    mul_comm _ ((-1 : RatFunc ℚ) ^ n), mul_assoc, mul_comm _ (Units.val _), mul_smul, mul_smul,
    ← smul_mul_assoc]
  rfl

/-- The image of a divided power of `E j` under `T_i` lies in the form over `ℤ[q, q⁻¹]`. -/
lemma braidEquiv_dividedE_mem (i j : I) (n : ℕ) :
    braidEquiv D qVar_pow_ne_one i (dividedE j n) ∈ integerForm D := by
  rcases eq_or_ne j i with rfl | hji
  · rw [braidEquiv_dividedE_self, ← zpow_natCast qVar (D.d j), ← zpow_mul]
    exact neg_one_pow_smul_mem_integerForm _
      (qVar_zpow_smul_mem_integerForm _ (mul_mem (dividedF_mem_integerForm j n)
        (K_mem_integerForm _)))
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
      ⟨(-D.a i j).toNat, by have := D.a_nonpos hji.symm; omega⟩
    rw [braidEquiv_dividedE_of_ne hji hr]
    refine sum_mem fun s _ => ?_
    rw [mul_smul, qp, ← zpow_natCast qVar (D.d i), ← zpow_mul]
    exact neg_one_pow_smul_mem_integerForm _ (qVar_zpow_smul_mem_integerForm _
      (mul_mem (mul_mem (dividedE_mem_integerForm i _) (dividedE_mem_integerForm j n))
        (dividedE_mem_integerForm i s)))

/-- The image of a divided power of `F j` under `T_i`, by that of `E j`. -/
theorem braidEquiv_dividedF (i j : I) (n : ℕ) :
    braidEquiv D qVar_pow_ne_one i (dividedF j n) = flipScalar D qVar i j ^ n •
      flipHom D.rootLattice qVar (braidEquiv D qVar_pow_ne_one i (dividedE j n)) := by
  simp only [dividedE, dividedF, map_smul, map_pow, braidEquiv_E, braidEquiv_F,
    braidF_eq_flipHom qVar_pow_ne_one i j, smul_pow, smul_smul, mul_comm]

/-- The symmetries preserve the form over `ℤ[q, q⁻¹]`. -/
theorem braidEquiv_mem_integerForm (i : I) {x : GenericQuantumGroup D}
    (hx : x ∈ integerForm D) :
    braidEquiv D qVar_pow_ne_one i x ∈ integerForm D := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ((⟨⟨l, n⟩, rfl⟩ | ⟨⟨l, n⟩, rfl⟩) | ⟨γ, rfl⟩) | ⟨a, rfl⟩
    · exact braidEquiv_dividedE_mem i l n
    · rw [braidEquiv_dividedF]
      exact flipScalar_pow_smul_mem_integerForm i l n
        (flipHom_mem_integerForm (braidEquiv_dividedE_mem i l n))
    · rw [braidEquiv_K]; exact K_mem_integerForm _
    · rw [map_smul, map_one]; exact qVar_zpow_smul_mem_integerForm _ (one_mem _)
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | neg a _ ha => rw [map_neg]; exact neg_mem ha
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- The divided powers of the root vectors in the `E j` of any word are integral. -/
lemma inv_qFactorial_smul_rootVectorE_pow_mem (w : List I) (r : Fin w.length) (n : ℕ) :
    (qFactorial (qVar ^ D.d (w.get r)) n)⁻¹ • rootVectorE D.rootLattice qVar w r ^ n ∈
      integerForm D := by
  induction w with
  | nil => exact r.elim0
  | cons i w ih =>
    induction r using Fin.cases with
    | zero => rw [rootVectorE_cons_zero]; exact dividedE_mem_integerForm i n
    | succ r =>
      rw [rootVectorE_cons_succ qVar_pow_ne_one, ← map_pow, ← map_smul]
      exact braidEquiv_mem_integerForm i (ih r)

/-- The divided powers of the root vectors in the `F j` of any word are integral. -/
lemma inv_qFactorial_smul_rootVectorF_pow_mem (w : List I) (r : Fin w.length) (n : ℕ) :
    (qFactorial (qVar ^ D.d (w.get r)) n)⁻¹ • rootVectorF D.rootLattice qVar w r ^ n ∈
      integerForm D := by
  induction w with
  | nil => exact r.elim0
  | cons i w ih =>
    induction r using Fin.cases with
    | zero => rw [rootVectorF_cons_zero]; exact dividedF_mem_integerForm i n
    | succ r =>
      rw [rootVectorF_cons_succ qVar_pow_ne_one, ← map_pow, ← map_smul]
      exact braidEquiv_mem_integerForm i (ih r)

end Canon.QuantumGroup

end
