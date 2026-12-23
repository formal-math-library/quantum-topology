import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Parity
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Diagonal
import Canon.Other.Proofs.Manifold.Rokhlin
import Mathlib.NumberTheory.Multiplicity

/-!
# The signature of an even unimodular form

Stably an even unimodular form is diagonal with unit entries. The vector with a one at every
added entry is characteristic, so in a diagonal basis all its coordinates are odd, and its square
shows that eight divides the signature.

## Main results

* `Canon.IntegralForm.eight_dvd_signature`
* `Canon.IntegralForm.exists_hasRokhlinValue`
-/

noncomputable section

open Finset Matrix

namespace Canon.IntegralForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The signature of a diagonal matrix with unit entries is the sum of the entries. -/
theorem signature_diagonal_of_isUnit (d : n → ℤ) (hd : ∀ i, IsUnit (d i)) :
    signature (diagonal d) = ∑ i, d i := by
  have h : realForm (diagonal d) = QuadraticMap.weightedSumSquares ℝ fun i => (d i : ℝ) := by
    ext x
    simp [realForm, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply, diagonal_apply,
      QuadraticMap.weightedSumSquares_apply, mul_comm, mul_assoc]
  rw [signature, h, QuadraticForm.sigPos_weightedSumSquares,
    QuadraticForm.sigNeg_weightedSumSquares]
  simp only [Int.cast_pos, Int.cast_lt_zero, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rw [natCast_card_filter, natCast_card_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Int.isUnit_iff.1 (hd i) with hi | hi <;> simp [hi]

omit [DecidableEq n] in
/-- A symmetric form modulo two is linear, with the diagonal as coefficients. -/
theorem quadratic_eq_sum_diagonal {B : Matrix n n (ZMod 2)} (hB : B.IsSymm) (x : n → ZMod 2) :
    x ⬝ᵥ B *ᵥ x = ∑ i, B i i * x i := by
  classical
  simp only [dotProduct, mulVec, mul_sum]
  rw [← Fintype.sum_prod_type' fun i j => x i * (B i j * x j),
    ← sum_filter_add_sum_filter_not univ fun p : n × n => p.1 = p.2]
  rw [sum_involution (s := univ.filter fun p : n × n => ¬ p.1 = p.2) (fun p _ => (p.2, p.1))
    (fun p _ => ?_) (fun p hp _ h => (mem_filter.1 hp).2 (congrArg Prod.snd h))
    (fun p hp => ?_) (fun _ _ => rfl), add_zero]
  · refine (sum_of_injOn (fun i => (i, i)) (fun i _ j _ h => congrArg Prod.fst h) ?_ ?_ ?_).symm
    · intro i _; simp
    · intro p hp hp'
      exact absurd ⟨p.1, mem_univ _, Prod.ext rfl (mem_filter.1 hp).2⟩ hp'
    · intro i _
      generalize x i = a
      generalize B i i = b
      revert a b; decide
  · rw [hB.apply p.1 p.2]
    generalize x p.1 = a
    generalize x p.2 = c
    generalize B p.1 p.2 = b
    revert a b c; decide
  · simpa [eq_comm] using hp

/-- Eight divides the signature of an even unimodular form. -/
theorem eight_dvd_signature {A : Matrix n n ℤ} (he : IsEven A) (hu : IsUnit A.det) :
    8 ∣ signature A := by
  classical
  obtain ⟨hA, hev⟩ := he
  obtain ⟨N, e, g, P, heu, hgu, hP, hPB⟩ := exists_stable_diagonal_of_unimodular hA hu
  set B : Matrix (n ⊕ Fin N) (n ⊕ Fin N) ℤ := Matrix.fromBlocks A 0 0 (diagonal e) with hB
  have hBs : B.IsSymm := hA.fromBlocks transpose_zero (isSymm_diagonal _)
  let v : n ⊕ Fin N → ℤ := Sum.elim 0 1
  let w : n ⊕ Fin N → ℤ := P⁻¹ *ᵥ v
  have hPw : P *ᵥ w = v := by rw [mulVec_mulVec, mul_nonsing_inv P hP, one_mulVec]
  have hBv : ∀ i, ((B *ᵥ v) i : ZMod 2) = (B i i : ZMod 2) := by
    rintro (i | i)
    · simp [v, B, fromBlocks_mulVec, ((ZMod.intCast_eq_zero_iff_even).2 (hev i))]
    · simp [v, B, fromBlocks_mulVec, mulVec_diagonal]
  have hw : ∀ i, Odd (w i) := fun i => by
    have h1 : g i * w i = ∑ j, P j i * (B *ᵥ v) j := by
      rw [← mulVec_diagonal g w i, ← hPB, ← mulVec_mulVec, ← mulVec_mulVec, hPw]
      rfl
    have h2 : (g i : ZMod 2) = ∑ j, (P j i : ZMod 2) * (B j j : ZMod 2) := by
      have h := quadratic_eq_sum_diagonal (B := B.map (Int.cast : ℤ → ZMod 2)) (hBs.map _)
        (fun j => (P j i : ZMod 2))
      have hg : g i = ∑ j, P j i * ∑ k, B j k * P k i := by
        rw [← diagonal_apply_eq g i, ← hPB, Matrix.mul_assoc]
        rfl
      rw [hg]
      push_cast
      exact h.trans (sum_congr rfl fun j _ => mul_comm _ _)
    have h3 : (g i : ZMod 2) * (w i : ZMod 2) = (g i : ZMod 2) := by
      rw [← Int.cast_mul, h1, h2]
      push_cast
      exact sum_congr rfl fun j _ => by rw [hBv]
    have hg1 : (g i : ZMod 2) = 1 := by
      rcases Int.isUnit_iff.1 (hgu i) with h | h <;> rw [h] <;> decide
    rw [hg1, one_mul] at h3
    exact ZMod.intCast_eq_one_iff_odd.1 h3
  have key : ∑ i, g i * (w i) ^ 2 = ∑ i, e i := by
    have h := congrArg (fun M => w ⬝ᵥ M *ᵥ w) hPB
    simp only [← mulVec_mulVec, hPw] at h
    rw [dotProduct_mulVec w, vecMul_transpose, hPw] at h
    simp only [dotProduct, mulVec_diagonal] at h
    refine (sum_congr rfl fun i _ => by ring).trans (h.symm.trans ?_)
    simp [v, B, fromBlocks_mulVec, mulVec_diagonal]
  have hsig : signature A + ∑ i, e i = ∑ i, g i := by
    rw [← signature_diagonal_of_isUnit g hgu, ← signature_diagonal_of_isUnit e heu,
      ← hPB, (MatrixCongruent.of_isUnit_det B hP).signature_eq, signature, signature, signature,
      hB, (sigPos_fromBlocks A (diagonal e)).1, (sigPos_fromBlocks A (diagonal e)).2]
    push_cast
    ring
  rw [show signature A = ∑ i, (g i - g i * w i ^ 2) by rw [sum_sub_distrib, key]; omega]
  refine dvd_sum fun i _ => ?_
  rw [show g i - g i * w i ^ 2 = -g i * (w i ^ 2 - 1) by ring]
  exact Dvd.dvd.mul_left (Int.eight_dvd_sq_sub_one_of_odd (hw i)) _

/-- An even unimodular form has a value `μ`. -/
theorem exists_hasRokhlinValue {A : Matrix n n ℤ} (he : IsEven A) (hu : IsUnit A.det) :
    ∃ μ, HasRokhlinValue A μ := by
  obtain ⟨k, hk⟩ := eight_dvd_signature he hu
  exact ⟨(k : ZMod 2), he, ⟨he.1, hu⟩, k, hk, rfl⟩

end Canon.IntegralForm

end
