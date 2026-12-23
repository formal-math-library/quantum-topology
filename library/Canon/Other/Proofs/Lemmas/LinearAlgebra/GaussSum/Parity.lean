import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Discriminant
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaBlocks
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.RealForm
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The parity Gauss sum of a symmetric integer matrix

A symmetric integer matrix is congruent to the sum of a non-singular one and a zero matrix. The
sum of `i ^ (v A v)` over the vectors modulo two and the signature are invariants of congruence,
so the normalised sum depends only on the rank of the radical and on the Gauss sum of the form of
the non-singular part on its cokernel.

## Main results

* `Canon.exists_congruent_fromBlocks_zero`
* `Canon.normalised_sum_parityWeight`
-/

noncomputable section

open Finset Matrix Complex
open scoped ComplexConjugate

namespace Canon

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- A symmetric integer matrix is congruent to a non-singular one and zero. -/
theorem exists_congruent_fromBlocks_zero {A : Matrix n n ℤ} (hA : A.IsSymm) :
    ∃ (r k : ℕ) (B : Matrix (Fin r) (Fin r) ℤ), B.IsSymm ∧ B.det ≠ 0 ∧
      MatrixCongruent A (fromBlocks B 0 0 (0 : Matrix (Fin k) (Fin k) ℤ)) := by
  classical
  let N := LinearMap.ker A.mulVecLin
  obtain ⟨k, bN⟩ := Submodule.basisOfPid (Pi.basisFun ℤ n) N
  obtain ⟨r, bR⟩ := Submodule.basisOfPid (Pi.basisFun ℤ n) (LinearMap.range A.mulVecLin)
  have hlift : ∀ i, ∃ c, A *ᵥ c = (bR i : n → ℤ) := fun i => mem_range_mulVecLin.1 (bR i).2
  choose c hc using hlift
  let v : Fin r ⊕ Fin k → n → ℤ := Sum.elim c fun j => (bN j : n → ℤ)
  have hAv : ∀ x : Fin r → ℤ, A *ᵥ (∑ i, x i • c i) = ((∑ i, x i • bR i :
      LinearMap.range A.mulVecLin) : n → ℤ) := fun x => by
    simp only [Submodule.coe_sum, Submodule.coe_smul, mulVec_sum, mulVec_smul, hc]
  have hker : ∀ j, A *ᵥ (bN j : n → ℤ) = 0 := fun j => LinearMap.mem_ker.1 (bN j).2
  have hli : LinearIndependent ℤ v := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fintype.sum_sum_type] at hg
    simp only [v, Sum.elim_inl, Sum.elim_inr] at hg
    have hR : (∑ i, g (Sum.inl i) • bR i : LinearMap.range A.mulVecLin) = 0 := Subtype.ext (by
      rw [← hAv, Submodule.coe_zero]
      have h := congrArg (A *ᵥ ·) hg
      simp only [mulVec_add, mulVec_sum, mulVec_smul, hker, smul_zero, sum_const_zero, add_zero,
        mulVec_zero] at h ⊢
      exact h)
    have h1 := Fintype.linearIndependent_iff.1 bR.linearIndependent _ hR
    have hN : (∑ j, g (Sum.inr j) • bN j : N) = 0 := Subtype.ext (by simpa [h1] using hg)
    rintro (i | j)
    · exact h1 i
    · exact Fintype.linearIndependent_iff.1 bN.linearIndependent _ hN j
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    obtain ⟨α, hα⟩ : ∃ α : Fin r → ℤ,
        A *ᵥ x = ((∑ i, α i • bR i : LinearMap.range A.mulVecLin) : n → ℤ) :=
      ⟨bR.repr ⟨A *ᵥ x, mem_range_mulVecLin.2 ⟨x, rfl⟩⟩, by rw [bR.sum_repr]⟩
    have hmem : x - ∑ i, α i • c i ∈ N := by
      simp only [N, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, hAv, hα, sub_self]
    have hx : x = (∑ i, α i • c i) + ∑ j, bN.repr ⟨_, hmem⟩ j • (bN j : n → ℤ) := by
      have h : ((⟨_, hmem⟩ : N) : n → ℤ) = _ := congrArg Subtype.val (bN.sum_repr ⟨_, hmem⟩).symm
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      rw [← h, add_sub_cancel]
    rw [hx]
    exact add_mem
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
      (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
  let b := Module.Basis.mk hli hsp
  let P : Matrix n (Fin r ⊕ Fin k) ℤ := (Pi.basisFun ℤ n).toMatrix b
  let Q : Matrix (Fin r ⊕ Fin k) n ℤ := b.toMatrix (Pi.basisFun ℤ n)
  have hPQ : P * Q = 1 := (Pi.basisFun ℤ n).toMatrix_mul_toMatrix_flip b
  have hQP : Q * P = 1 := b.toMatrix_mul_toMatrix_flip (Pi.basisFun ℤ n)
  have hP : ∀ x i, P x i = v i x := fun x i => by
    simp [P, b, Module.Basis.toMatrix_apply]
  set M := Pᵀ * A * P with hM
  have hMs : M.IsSymm := by
    rw [hM, IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  have hcol : ∀ i j, M i (Sum.inr j) = 0 := by
    intro i j
    have h0 : ∀ x, (A * P) x (Sum.inr j) = 0 := fun x => by
      have h := congrFun (hker j) x
      simpa [Matrix.mul_apply, mulVec, dotProduct, hP, v] using h
    rw [hM, Matrix.mul_assoc, Matrix.mul_apply]
    simp [h0]
  have hblocks : M = fromBlocks M.toBlocks₁₁ 0 0 (0 : Matrix (Fin k) (Fin k) ℤ) := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · simpa using hcol (Sum.inl i) j
    · simpa [hMs.apply] using hcol (Sum.inl j) i
    · simpa using hcol (Sum.inr i) j
  refine ⟨r, k, M.toBlocks₁₁, ?_, ?_, ⟨P, Q, hPQ, hQP, hM ▸ hblocks⟩⟩
  · ext i j
    exact hMs.apply (Sum.inl i) (Sum.inl j)
  · intro hdet
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    set y : Fin r ⊕ Fin k → ℤ := Sum.elim w 0
    have hMy : M *ᵥ y = 0 := by
      rw [hblocks, fromBlocks_mulVec]
      simp [y, hw0]
    have hAy : A *ᵥ (P *ᵥ y) = 0 := by
      have h := congrArg (Qᵀ *ᵥ ·) hMy
      simp only [mulVec_zero, hM, mulVec_mulVec, ← Matrix.mul_assoc, ← transpose_mul, hPQ,
        transpose_one, Matrix.one_mul] at h
      rwa [mulVec_mulVec]
    have hPy : P *ᵥ y = ∑ i, w i • c i := by
      ext x
      simp [mulVec, dotProduct, Fintype.sum_sum_type, hP, v, y, Finset.sum_apply, mul_comm]
    rw [hPy, hAv] at hAy
    exact hw (funext (Fintype.linearIndependent_iff.1 bR.linearIndependent w
      (Subtype.ext hAy)))

namespace MatrixCongruent

variable {A : Matrix n n ℤ} {B : Matrix m m ℤ}

omit [DecidableEq n] in
theorem injective_parityRed_mulVec {P : Matrix n m ℤ} {Q : Matrix m n ℤ} (hQP : Q * P = 1) :
    Function.Injective fun v : m → Fin 2 => parityRed (P *ᵥ parityVec v) := by
  intro v v' hv
  obtain ⟨w, hw⟩ := exists_eq_parityVec_add (P *ᵥ parityVec v)
  obtain ⟨w', hw'⟩ := exists_eq_parityVec_add (P *ᵥ parityVec v')
  rw [show parityRed (P *ᵥ parityVec v) = parityRed (P *ᵥ parityVec v') from hv] at hw
  have h : parityVec v = parityVec v' + (2 : ℤ) • (Q *ᵥ (w - w')) := by
    calc parityVec v = Q *ᵥ (P *ᵥ parityVec v) := by rw [mulVec_mulVec, hQP, one_mulVec]
      _ = Q *ᵥ (P *ᵥ parityVec v' + (2 : ℤ) • (w - w')) := by
          congr 1
          generalize parityRed (P *ᵥ parityVec v') = u at hw hw'
          rw [hw, hw', smul_sub]; abel
      _ = _ := by rw [mulVec_add, mulVec_smul, mulVec_mulVec, hQP, one_mulVec]
  rw [← parityRed_parityVec v, h, parityRed_add_two_smul, parityRed_parityVec]

/-- Congruent integer matrices have index types of the same size. -/
theorem card_eq (h : MatrixCongruent A B) : Fintype.card m = Fintype.card n := by
  obtain ⟨P, Q, hPQ, hQP, -⟩ := h
  simpa using (Matrix.toLin'OfInv hQP hPQ).finrank_eq

/-- Congruent integer matrices have the same sum over vectors modulo two. -/
theorem sum_parityWeight_eq (h : MatrixCongruent A B) (hA : A.IsSymm) :
    ∑ v : m → Fin 2, parityWeight B (parityVec v) =
      ∑ v : n → Fin 2, parityWeight A (parityVec v) := by
  have hcard := h.card_eq
  obtain ⟨P, Q, hPQ, hQP, rfl⟩ := h
  have hbij : Function.Bijective fun v : m → Fin 2 => parityRed (P *ᵥ parityVec v) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨injective_parityRed_mulVec hQP, by simp [hcard]⟩
  rw [← hbij.sum_comp fun v => parityWeight A (parityVec v)]
  refine sum_congr rfl fun v _ => ?_
  obtain ⟨w, hw⟩ := exists_eq_parityVec_add (P *ᵥ parityVec v)
  rw [← parityWeight_add_two_smul hA _ w, ← hw, parityWeight, parityWeight]
  congr 1
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (parityVec v), vecMul_transpose]

end MatrixCongruent

/-- The normalised sum of `i ^ (v A v)` over the vectors modulo two. -/
theorem normalised_sum_parityWeight {A : Matrix n n ℤ} (hA : A.IsSymm) {r k : ℕ}
    {B : Matrix (Fin r) (Fin r) ℤ} (hB : B.IsSymm) (hB0 : B.det ≠ 0)
    (h : MatrixCongruent A (fromBlocks B 0 0 (0 : Matrix (Fin k) (Fin k) ℤ)))
    [Fintype (MatrixCokernel B)] :
    ((Real.sqrt 2 : ℂ) ^ Fintype.card n)⁻¹ *
        cexp (-(Real.pi * I / 4 * IntegralForm.signature A)) *
        ∑ v : n → Fin 2, parityWeight A (parityVec v) =
      (Real.sqrt 2 : ℂ) ^ k * (Real.sqrt (B.det.natAbs : ℕ) : ℂ)⁻¹ *
        conj (∑ y, linkingWeight hB hB0 y) := by
  have hn : Fintype.card n = r + k := by simp [← h.card_eq]
  have hzero : IntegralForm.realForm (0 : Matrix (Fin k) (Fin k) ℤ) =
      QuadraticMap.weightedSumSquares ℝ (0 : Fin k → ℝ) := by
    ext x
    simp [IntegralForm.realForm, Matrix.toQuadraticForm']
  have hsig : IntegralForm.signature A = IntegralForm.signature B := by
    obtain ⟨hp, hq⟩ := IntegralForm.sigPos_fromBlocks B (0 : Matrix (Fin k) (Fin k) ℤ)
    rw [← h.signature_eq, IntegralForm.signature, IntegralForm.signature, hp, hq, hzero,
      QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
    simp
  have hblocks : ∑ v : Fin r ⊕ Fin k → Fin 2,
      parityWeight (fromBlocks B 0 0 (0 : Matrix (Fin k) (Fin k) ℤ)) (parityVec v) =
      2 ^ k * ∑ v : Fin r → Fin 2, parityWeight B (parityVec v) := by
    rw [← (Equiv.sumArrowEquivProdArrow (Fin r) (Fin k) (Fin 2)).symm.sum_comp,
      Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have hv : ∀ w : Fin k → Fin 2,
        parityWeight (fromBlocks B 0 0 (0 : Matrix (Fin k) (Fin k) ℤ))
          (parityVec ((Equiv.sumArrowEquivProdArrow (Fin r) (Fin k) (Fin 2)).symm (v, w))) =
        parityWeight B (parityVec v) := fun w => by
      have he : parityVec ((Equiv.sumArrowEquivProdArrow (Fin r) (Fin k) (Fin 2)).symm (v, w)) =
          Sum.elim (parityVec v) (parityVec w) := by
        funext i; rcases i with i | i <;> rfl
      rw [parityWeight, parityWeight, he, fromBlocks_mulVec]
      congr 1
      simp [dotProduct, Fintype.sum_sum_type]
    simp only [hv, sum_const, card_univ, nsmul_eq_mul]
    simp
  rw [← h.sum_parityWeight_eq hA, hblocks, sum_parityWeight hB hB0, hsig, Complex.exp_neg, hn,
    Fintype.card_fin, pow_add]
  have h2 : (Real.sqrt 2 : ℂ) ^ k * (Real.sqrt 2 : ℂ) ^ k = 2 ^ k := by
    rw [← mul_pow, ← ofReal_mul, Real.mul_self_sqrt zero_le_two]
    simp
  rw [← h2]
  have : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  field_simp

end Canon

end
