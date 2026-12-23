import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaEigenvalues
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureDual
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The inertia of a unimodular matrix with a prescribed dual block

A principal block of an invertible matrix and the complementary block of the inverse have the
same nullity. So the indices of a unimodular symmetric matrix are those of its block `A₂` plus the
exchanged indices of the dual block `A`, plus their common nullity.

## Main results

* `Canon.IntegralForm.sigPos_sigNeg_eq_add_of_dual`
-/

open Matrix Module

namespace Canon

/-- A principal block of an invertible matrix and the complementary block of its inverse have
kernels of the same dimension. -/
theorem finrank_ker_toBlocks_eq_of_mul_eq_one {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {M N : Matrix (m ⊕ n) (m ⊕ n) K} (h : M * N = 1) :
    finrank K (LinearMap.ker M.toBlocks₁₁.mulVecLin) =
      finrank K (LinearMap.ker N.toBlocks₂₂.mulVecLin) := by
  have h' : N * M = 1 := mul_eq_one_comm.1 h
  rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N, fromBlocks_multiply, ← fromBlocks_one,
    fromBlocks_inj] at h h'
  obtain ⟨-, h12, -, h22⟩ := h
  obtain ⟨h11', -, h21', -⟩ := h'
  let f : LinearMap.ker M.toBlocks₁₁.mulVecLin →ₗ[K] LinearMap.ker N.toBlocks₂₂.mulVecLin :=
    (M.toBlocks₂₁.mulVecLin ∘ₗ (LinearMap.ker M.toBlocks₁₁.mulVecLin).subtype).codRestrict _
      fun x => by
        have hx : M.toBlocks₁₁ *ᵥ x.1 = 0 := x.2
        have e := congrArg (· *ᵥ x.1) h21'
        simp only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, zero_mulVec] at e
        exact e
  let g : LinearMap.ker N.toBlocks₂₂.mulVecLin →ₗ[K] LinearMap.ker M.toBlocks₁₁.mulVecLin :=
    (N.toBlocks₁₂.mulVecLin ∘ₗ (LinearMap.ker N.toBlocks₂₂.mulVecLin).subtype).codRestrict _
      fun y => by
        have hy : N.toBlocks₂₂ *ᵥ y.1 = 0 := y.2
        have e := congrArg (· *ᵥ y.1) h12
        simp only [add_mulVec, ← mulVec_mulVec, hy, mulVec_zero, add_zero, zero_mulVec] at e
        exact e
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap f g ?_ ?_)
  · refine LinearMap.ext fun y => Subtype.ext ?_
    have hy : N.toBlocks₂₂ *ᵥ y.1 = 0 := y.2
    have e := congrArg (· *ᵥ y.1) h22
    simp only [add_mulVec, ← mulVec_mulVec, hy, mulVec_zero, add_zero, one_mulVec] at e
    exact e
  · refine LinearMap.ext fun x => Subtype.ext ?_
    have hx : M.toBlocks₁₁ *ᵥ x.1 = 0 := x.2
    have e := congrArg (· *ᵥ x.1) h11'
    simp only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, one_mulVec] at e
    exact e

namespace IntegralForm

/-- The indices of inertia of a symmetric matrix add up to its rank. -/
theorem sigPos_add_sigNeg_eq_rank {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℤ}
    (hA : A.IsSymm) :
    sigPos (realForm A) + sigNeg (realForm A) = (A.map (Int.cast : ℤ → ℝ)).rank := by
  classical
  have hH : (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    ext i j
    simp [hA.apply]
  obtain ⟨hp, hq⟩ := sigPos_sigNeg_eq_ncard_eigenvalues hH
  have hdis : Disjoint {i | 0 < hH.eigenvalues i} {i | hH.eigenvalues i < 0} :=
    Set.disjoint_left.2 fun i h h' => lt_asymm (show 0 < hH.eigenvalues i from h) h'
  rw [realForm, hp, hq, ← Set.ncard_union_eq hdis, hH.rank_eq_card_non_zero_eigs,
    show {i | 0 < hH.eigenvalues i} ∪ {i | hH.eigenvalues i < 0} = {i | hH.eigenvalues i ≠ 0} from
      Set.ext fun i => by simp [lt_or_lt_iff_ne, ne_comm],
    ← Nat.card_eq_fintype_card]
  rfl

/-- If a unimodular symmetric matrix has the block `A₂` and its inverse has on the other indices
the block `-A` up to signs, then `A₂` and `A` have one nullity `k`, and the indices of the whole
matrix are those of `A₂` plus the exchanged ones of `A` plus `k`. -/
theorem sigPos_sigNeg_eq_add_of_dual {m n ι : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℤ} (hT : T.IsSymm)
    (hu : IsUnit T.det) (e : m ⊕ n ≃ ι) {A₂ : Matrix m m ℤ}
    (h₂ : ∀ i j, T (e (.inl i)) (e (.inl j)) = A₂ i j) {A : Matrix n n ℤ} (s : n → ℤˣ)
    (h : ∀ i j, A i j = -(s i * s j : ℤ) * T⁻¹ (e (.inr i)) (e (.inr j))) :
    ∃ k : ℕ, sigPos (realForm A₂) + sigNeg (realForm A₂) + k = Fintype.card m ∧
      sigPos (realForm A) + sigNeg (realForm A) + k = Fintype.card n ∧
      sigPos (realForm T) = sigPos (realForm A₂) + sigNeg (realForm A) + k ∧
      sigNeg (realForm T) = sigNeg (realForm A₂) + sigPos (realForm A) + k := by
  have hA₂ : A₂.IsSymm := Matrix.IsSymm.ext fun i j => by rw [← h₂, ← h₂, hT.apply]
  have hTi : T⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hT.eq]
  have hA : A.IsSymm := Matrix.IsSymm.ext fun i j => by rw [h, h, hTi.apply, mul_comm (s j : ℤ)]
  set M : Matrix (m ⊕ n) (m ⊕ n) ℝ := (T.submatrix e e).map (Int.cast : ℤ → ℝ) with hM
  set N : Matrix (m ⊕ n) (m ⊕ n) ℝ := (T⁻¹.submatrix e e).map (Int.cast : ℤ → ℝ) with hN
  have hMN : M * N = 1 := by
    show (T.submatrix e e).map (Int.castRingHom ℝ) * (T⁻¹.submatrix e e).map (Int.castRingHom ℝ) = 1
    rw [← Matrix.map_mul, submatrix_mul_equiv, mul_nonsing_inv T hu, submatrix_one_equiv,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hker := finrank_ker_toBlocks_eq_of_mul_eq_one hMN
  have h11 : M.toBlocks₁₁ = A₂.map (Int.cast : ℤ → ℝ) := Matrix.ext fun i j => by
    simp [hM, toBlocks₁₁, h₂]
  let d : n → ℝ := fun i => ((s i : ℤ) : ℝ)
  have hd : IsUnit (diagonal d).det := by
    rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ => Int.cast_ne_zero.2 (Units.ne_zero _)
  have h22 : A.map (Int.cast : ℤ → ℝ) = diagonal d * (-N.toBlocks₂₂ * diagonal d) :=
    Matrix.ext fun i j => by
      rw [diagonal_mul, mul_diagonal]
      simp [hN, d, toBlocks₂₂, h]
      ring
  have hrank : (A.map (Int.cast : ℤ → ℝ)).rank = N.toBlocks₂₂.rank := by
    rw [h22, rank_mul_eq_right_of_isUnit_det _ _ hd, rank_mul_eq_left_of_isUnit_det _ _ hd,
      rank, rank, show (-N.toBlocks₂₂).mulVecLin = -N.toBlocks₂₂.mulVecLin from
        LinearMap.ext fun v => neg_mulVec v _, LinearMap.range_neg]
  have r₁ : (A₂.map (Int.cast : ℤ → ℝ)).rank +
      finrank ℝ (LinearMap.ker M.toBlocks₁₁.mulVecLin) = Fintype.card m := by
    rw [← h11, rank, LinearMap.finrank_range_add_finrank_ker, finrank_pi]
  have r₂ : (A.map (Int.cast : ℤ → ℝ)).rank +
      finrank ℝ (LinearMap.ker M.toBlocks₁₁.mulVecLin) = Fintype.card n := by
    rw [hrank, hker, rank, LinearMap.finrank_range_add_finrank_ker, finrank_pi]
  have rT : (T.map (Int.cast : ℤ → ℝ)).rank = Fintype.card m + Fintype.card n := by
    rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (by
      rw [show (T.map (Int.cast : ℤ → ℝ)).det = (T.det : ℝ) from
        ((Int.castRingHom ℝ).map_det T).symm]
      exact hu.map (Int.castRingHom ℝ))), ← Fintype.card_congr e, Fintype.card_sum]
  have hsig := signature_eq_sub_of_dual hT hu e h₂ s h
  have e₂ := sigPos_add_sigNeg_eq_rank hA₂
  have e₁ := sigPos_add_sigNeg_eq_rank hA
  have eT := sigPos_add_sigNeg_eq_rank hT
  simp only [signature] at hsig
  exact ⟨finrank ℝ (LinearMap.ker M.toBlocks₁₁.mulVecLin), by omega, by omega, by omega, by omega⟩

end IntegralForm

end Canon
