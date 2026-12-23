import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.Quadratic
import Canon.Other.Proofs.Manifold.IntegralForm
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Quadratic Gauss sums of unimodular forms modulo three

For a symmetric integral matrix of determinant `±1` the Gauss sum modulo three is
`G ^ (number of variables)` times `(-1)` to the number of negative eigenvalues, where `G` is the
sum in one variable.
-/

noncomputable section

open Finset Matrix

namespace Canon

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- A symmetric matrix over a field in which two is invertible is congruent to a diagonal one. -/
theorem exists_congr_diagonal (h2 : (2 : K) ≠ 0) {M : Matrix n n K} (hM : M.IsSymm) :
    ∃ (P : Matrix n n K) (d : n → K), P.det ≠ 0 ∧ Pᵀ * M * P = diagonal d := by
  classical
  let : Invertible (2 : K) := invertibleOfNonzero h2
  have hs : LinearMap.IsSymm (Matrix.toBilin' M) := by
    refine ⟨fun x y => ?_⟩
    rw [RingHom.id_apply]
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_mulVec, ← mulVec_transpose,
      hM.eq, dotProduct_comm]
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  let e : Fin (Module.finrank K (n → K)) ≃ n :=
    (finCongr (Module.finrank_fintype_fun_eq_card K)).trans (Fintype.equivFin n).symm
  let c := v.reindex e
  refine ⟨(Pi.basisFun K n).toMatrix c,
    fun i => LinearMap.BilinForm.toMatrix c (Matrix.toBilin' M) i i,
    ?_, ?_⟩
  · intro h
    have := congrArg Matrix.det ((Pi.basisFun K n).toMatrix_mul_toMatrix_flip c)
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  · have hb : LinearMap.BilinForm.toMatrix (Pi.basisFun K n) (Matrix.toBilin' M) = M := by
      rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin']
    have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun K n) c
        (Matrix.toBilin' M)
    rw [hb] at h
    rw [h]
    ext i k
    by_cases hik : i = k
    · simp [hik]
    · rw [diagonal_apply_ne _ hik, LinearMap.BilinForm.toMatrix_apply]
      simp only [c, Module.Basis.reindex_apply]
      exact hv fun h' => hik (e.symm.injective h')

/-- A congruence to a diagonal matrix makes the form a weighted sum of squares. -/
theorem dotProduct_mulVec_of_congr {P M : Matrix n n K} {d : n → K} (hd : Pᵀ * M * P = diagonal d)
    (z : n → K) : (P *ᵥ z) ⬝ᵥ M *ᵥ (P *ᵥ z) = ∑ i, d i * (z i * z i) := by
  calc (P *ᵥ z) ⬝ᵥ M *ᵥ (P *ᵥ z) = z ⬝ᵥ (Pᵀ * M * P) *ᵥ z := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z Pᵀ, vecMul_transpose]
    _ = _ := by
        rw [hd, dotProduct]
        exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

end Diagonal

/-- The Gauss sum in one variable modulo three. -/
def ternaryGaussSum : ℂ := ∑ t : ZMod 3, ZMod.stdAddChar (t ^ 2)

/-- Changing the sign of the form changes the sign of the sum in one variable. -/
theorem sum_stdAddChar_neg_sq :
    ∑ t : ZMod 3, (ZMod.stdAddChar (-t ^ 2) : ℂ) = -ternaryGaussSum := by
  have h := AddChar.sum_eq_zero_of_ne_one (R' := ℂ)
    (AddChar.ne_one_iff.2 ⟨(1 : ZMod 3), fun h => by
      simpa using ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)⟩)
  rw [eq_neg_iff_add_eq_zero, ternaryGaussSum]
  have e : ∀ f : ZMod 3 → ℂ, ∑ t, f t = f 0 + f 1 + f 2 := Fin.sum_univ_three
  rw [e] at h
  rw [e, e, show -(0 : ZMod 3) ^ 2 = 0 by decide, show -(1 : ZMod 3) ^ 2 = 2 by decide,
    show -(2 : ZMod 3) ^ 2 = 2 by decide, show (0 : ZMod 3) ^ 2 = 0 by decide, one_pow,
    show (2 : ZMod 3) ^ 2 = 1 by decide]
  linear_combination 2 * h

/-- The Gauss sum modulo three of a form with non-zero determinant is given by its determinant. -/
theorem sum_stdAddChar_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n (ZMod 3)} (hM : M.IsSymm) (hdet : M.det ≠ 0) :
    ∑ y : n → ZMod 3, (ZMod.stdAddChar (y ⬝ᵥ M *ᵥ y) : ℂ) =
      (if M.det = 1 then 1 else -1) * ternaryGaussSum ^ Fintype.card n := by
  classical
  obtain ⟨P, d, hP, hd⟩ := exists_congr_diagonal (show (2 : ZMod 3) ≠ 0 by decide) hM
  have hbij : Function.Bijective fun z => P *ᵥ z :=
    Finite.injective_iff_bijective.1 (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det P).2 (isUnit_iff_ne_zero.2 hP)))
  rw [← (hbij.sum_comp fun y => (ZMod.stdAddChar (y ⬝ᵥ M *ᵥ y) : ℂ))]
  simp only [dotProduct_mulVec_of_congr hd, ← sq]
  simp only [stdAddChar_sum]
  rw [← Fintype.prod_sum fun i t => (ZMod.stdAddChar (d i * t ^ 2) : ℂ)]
  have hdd : ∏ i, d i = M.det := by
    have h := congrArg Matrix.det hd
    rw [det_mul, det_mul, det_transpose, det_diagonal] at h
    rw [← h]
    have hsq : ∀ a : ZMod 3, a ≠ 0 → a * a = 1 := by decide
    linear_combination M.det * hsq _ hP
  have hone : ∀ i, ∑ t : ZMod 3, (ZMod.stdAddChar (d i * t ^ 2) : ℂ) =
      (if d i = 1 then 1 else -1) * ternaryGaussSum := by
    intro i
    have hi : d i ≠ 0 := fun h => hdet (hdd ▸ prod_eq_zero (mem_univ i) h)
    rcases (show ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = -1 by decide) (d i) with h | h | h
    · exact absurd h hi
    · simp [h, ternaryGaussSum]
    · simp only [h, neg_one_mul, show (-1 : ZMod 3) ≠ 1 by decide, if_false,
        sum_stdAddChar_neg_sq]
  rw [prod_congr rfl fun i _ => hone i, prod_mul_distrib, prod_const, card_univ]
  congr 1
  have hne : ∀ i, d i ≠ 0 := fun i h => hdet (hdd ▸ prod_eq_zero (mem_univ i) h)
  have hmul : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
      ((if a * b = 1 then 1 else -1 : ℂ)) =
        (if a = 1 then 1 else -1) * (if b = 1 then 1 else -1) := by
    intro a b ha hb
    have : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = -1 := by decide
    rcases this a ha with rfl | rfl <;> rcases this b hb with rfl | rfl <;>
      simp [show (-1 : ZMod 3) ≠ 1 by decide]
  rw [← hdd]
  suffices ∀ s : Finset n, ∏ i ∈ s, (if d i = 1 then 1 else -1 : ℂ) =
      if ∏ i ∈ s, d i = 1 then 1 else -1 from this univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ih, hmul _ _ (hne a) (prod_ne_zero_iff.2 fun i _ => hne i)]

/-- A real symmetric form without radical: its indices add up to the number of variables and the
sign of its determinant is `(-1)` to the negative one. -/
theorem IntegralForm.sign_det {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℤ}
    (hA : A.IsSymm) (hdet : A.det ≠ 0) :
    sigPos (realForm A) + sigNeg (realForm A) = Fintype.card n ∧
      0 < ((-1 : ℤ) ^ sigNeg (realForm A)) * A.det := by
  classical
  set R := A.map (Int.cast : ℤ → ℝ) with hRdef
  obtain ⟨P, d, hP, hd⟩ := exists_congr_diagonal (show (2 : ℝ) ≠ 0 by norm_num)
      (hA.map _ : R.IsSymm)
  let e : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) := P.toLinearEquiv' (by
    exact P.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hP))
  have hform : ∀ x, realForm A x = x ⬝ᵥ R *ᵥ x := fun x => by
    simp [realForm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', hRdef]
  have heq : QuadraticMap.Equivalent (QuadraticMap.weightedSumSquares ℝ d) (realForm A) := by
    refine ⟨⟨e, fun z => ?_⟩⟩
    rw [LinearEquiv.toFun_eq_coe, hform, QuadraticMap.weightedSumSquares_apply]
    simp only [smul_eq_mul]
    exact dotProduct_mulVec_of_congr hd z
  have hR : R.det = (A.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) A).symm
  have hdd : ∏ i, d i = P.det ^ 2 * A.det := by
    have h := congrArg Matrix.det hd
    rw [det_mul, det_mul, det_transpose, det_diagonal, hR] at h
    rw [← h]; ring
  have hne : ∀ i, d i ≠ 0 := fun i h => by
    have h0 : ∏ i, d i = 0 := prod_eq_zero (mem_univ i) h
    rw [hdd, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact hP (pow_eq_zero_iff two_ne_zero |>.1 h0)
    · exact hdet (Int.cast_eq_zero.1 h0)
  rw [← heq.sigPos_eq, ← heq.sigNeg_eq, QuadraticForm.sigPos_weightedSumSquares,
    QuadraticForm.sigNeg_weightedSumSquares, Set.ncard_eq_toFinset_card',
    Set.ncard_eq_toFinset_card']
  simp only [Set.toFinset_ofPred]
  constructor
  · rw [← card_univ, ← card_union_of_disjoint
      (disjoint_filter.2 fun i _ h h' => lt_asymm h h'), ← filter_or]
    congr 1
    exact filter_true_of_mem fun i _ => (hne i).lt_or_gt.symm
  · have hsplit : 0 < (-1 : ℝ) ^ (univ.filter fun i => d i < 0).card * ∏ i, d i := by
      rw [← prod_const, ← prod_filter_mul_prod_filter_not univ (fun i => d i < 0), ← mul_assoc,
        ← prod_mul_distrib]
      exact mul_pos (prod_pos fun i hi => by linarith [(mem_filter.1 hi).2])
        (prod_pos fun i hi => lt_of_le_of_ne (not_lt.1 (mem_filter.1 hi).2) (hne i).symm)
    rw [hdd, mul_left_comm] at hsplit
    have hpos := (pos_iff_pos_of_mul_pos hsplit).1 (by positivity)
    exact_mod_cast hpos

/-- The Gauss sum modulo three of an integral symmetric matrix of determinant `±1`. -/
theorem sum_stdAddChar_of_isUnimodular {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hA : IntegralForm.IsUnimodular A) :
    ∑ y : n → ZMod 3, (ZMod.stdAddChar (∑ i, ∑ k, y i * ((A i k : ZMod 3) * y k)) : ℂ) =
      ternaryGaussSum ^ sigPos (IntegralForm.realForm A) *
        (-ternaryGaussSum) ^ sigNeg (IntegralForm.realForm A) := by
  obtain ⟨hsum, hsign⟩ := IntegralForm.sign_det hA.1 hA.2.ne_zero
  have hdet : (A.map (Int.cast : ℤ → ZMod 3)).det = (A.det : ZMod 3) :=
    (RingHom.map_det (Int.castRingHom (ZMod 3)) A).symm
  have hne : (A.map (Int.cast : ℤ → ZMod 3)).det ≠ 0 := by
    rw [hdet]
    rcases Int.isUnit_iff.1 hA.2 with h | h <;> rw [h] <;> decide
  have h := sum_stdAddChar_dotProduct (hA.1.map _) hne
  simp only [dotProduct, mulVec, mul_sum, map_apply] at h
  rw [h, hdet, ← hsum, pow_add, neg_pow ternaryGaussSum, mul_left_comm]
  congr 1
  rcases Int.isUnit_iff.1 hA.2 with h1 | h1 <;>
    rcases Nat.even_or_odd (sigNeg (IntegralForm.realForm A)) with h2 | h2 <;>
    simp [h1, h2.neg_one_pow] at hsign ⊢
  exact fun h => absurd h (by decide)

end Canon
