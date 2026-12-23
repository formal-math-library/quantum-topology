/-
Determinants of families of vectors listed by equivalences with the coordinates.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.TwoStepTorsion
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinants of listed families

Rules for `SpineCalculus.frameDet`: change of the listing, images under linear maps, combinations,
families in separate blocks, and the exchange of the last vectors modulo the kernel of functionals
that they separate.
-/

noncomputable section

open Finset Matrix

namespace SpineCalculus

variable {F : Type*} [Field F] {ι ι' κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι']

/-- Two listings give the same square. -/
theorem frameDet_sq_congr (σ σ' : ι ≃ κ) (w : κ → ι → F) :
    frameDet σ' w ^ 2 = frameDet σ w ^ 2 := by
  rw [frameDet, frameDet, show (Matrix.of fun i j => w (σ' j) i) =
    (Matrix.of fun i j => w (σ j) i).submatrix id (σ'.trans σ.symm) by ext i j; simp,
    det_permute', mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (σ'.trans σ.symm)) with hs | hs <;> simp [hs]

/-- The square of the determinant of a family listed again. -/
theorem frameDet_comp_sq (σ : ι ≃ κ) (σ' : ι ≃ κ') (φ : κ' ≃ κ) (w : κ → ι → F) :
    frameDet σ' (fun x => w (φ x)) ^ 2 = frameDet σ w ^ 2 := by
  rw [← frameDet_sq_congr σ (σ'.trans φ) w]
  rfl

/-- A linear map multiplies the determinant by that of the images of the standard vectors. -/
theorem frameDet_map (Φ : (ι → F) →ₗ[F] ι' → F) (σ₀ : ι' ≃ ι) (σ : ι ≃ κ) (w : κ → ι → F) :
    frameDet (σ₀.trans σ) (fun x => Φ (w x)) =
      frameDet σ₀ (fun i => Φ (Pi.single i 1)) * frameDet σ w := by
  simp only [frameDet]
  rw [← det_submatrix_equiv_self σ₀ (Matrix.of fun i j => w (σ j) i), ← det_mul]
  congr 1
  ext a b
  conv_lhs => rw [Matrix.of_apply, pi_eq_sum_univ' (w ((σ₀.trans σ) b)), map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_apply, of_apply,
    submatrix_apply, Equiv.trans_apply]
  rw [← Equiv.sum_comp σ₀]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- Combinations of a family have the determinant of the family times that of the
coefficients. -/
theorem frameDet_combination [Fintype κ] [DecidableEq κ] (σ : ι ≃ κ) (w : κ → ι → F)
    (A : Matrix κ κ F) :
    frameDet σ (fun x => ∑ y, A y x • w y) = frameDet σ w * A.det := by
  simp only [frameDet]
  rw [← det_submatrix_equiv_self σ A, ← det_mul]
  congr 1
  ext a b
  simp only [of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_apply, submatrix_apply]
  rw [← Equiv.sum_comp σ]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- A family in separate blocks has the product of their determinants. -/
theorem frameDet_blocks {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    (σ : o × m ≃ κ) (w : κ → o × m → F) (B : o → Matrix m m F)
    (hw : ∀ (k : o) (j : m) (y : o × m), w (σ (k, j)) y = if y.1 = k then B k y.2 j else 0) :
    frameDet σ w = ∏ k, (B k).det := by
  rw [frameDet, ← det_blockDiagonal, ← det_submatrix_equiv_self (Equiv.prodComm o m)]
  congr 1
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> simp [hw, hab, blockDiagonal_apply]

/-- If the determinant does not vanish, the last vectors may be changed by vectors that the
separating functionals do not see. -/
theorem frameDet_sum_elim_eq {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
    {ε : (ι → F) →ₗ[F] K → F} {σ : ι ≃ X ⊕ K} {w : X → ι → F} {P P' : K → ι → F}
    (hw : ∀ x, ε (w x) = 0) (hP : ∀ k, ε (P k) = Pi.single k 1)
    (hP' : ∀ k, ε (P' k) = Pi.single k 1) (h : frameDet σ (Sum.elim w P) ≠ 0) :
    frameDet σ (Sum.elim w P') = frameDet σ (Sum.elim w P) := by
  obtain ⟨b, hb⟩ := exists_basis_of_frameDet_ne_zero h
  let c : X → K → F := fun x k => b.repr (P' k - P k) (Sum.inl x)
  have hP'eq : ∀ k, P' k = P k + ∑ x, c x k • w x := by
    intro k
    have hsum := b.sum_repr (P' k - P k)
    simp only [Fintype.sum_sum_type, hb, Sum.elim_inl, Sum.elim_inr] at hsum
    have h0 : ∀ l, b.repr (P' k - P k) (Sum.inr l) = 0 := fun l => by
      have := congrFun (congrArg ε hsum) l
      simpa [hw, hP, hP', Finset.sum_apply, Pi.single_apply, map_sub] using this
    simp only [h0, zero_smul, sum_const_zero, add_zero] at hsum
    rw [show ∑ x, c x k • w x = P' k - P k from hsum, add_sub_cancel]
  let A : Matrix (X ⊕ K) (X ⊕ K) F := fromBlocks 1 (Matrix.of c) 0 1
  have hA : Sum.elim w P' = fun z => ∑ y, A y z • Sum.elim w P y := by
    funext z
    rcases z with x | k
    · simp [A, Fintype.sum_sum_type, one_apply, ite_smul]
    · simp [A, Fintype.sum_sum_type, one_apply, ite_smul, hP'eq k, add_comm]
  rw [hA, frameDet_combination, det_fromBlocks_zero₂₁, det_one, det_one, mul_one, mul_one]

/-- The exchange of the last vectors, without assuming the determinant non-zero. -/
theorem frameDet_sum_elim_congr {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K]
    [DecidableEq K] {ε : (ι → F) →ₗ[F] K → F} {σ : ι ≃ X ⊕ K} {w : X → ι → F}
    {P P' : K → ι → F} (hw : ∀ x, ε (w x) = 0) (hP : ∀ k, ε (P k) = Pi.single k 1)
    (hP' : ∀ k, ε (P' k) = Pi.single k 1) :
    frameDet σ (Sum.elim w P') = frameDet σ (Sum.elim w P) := by
  by_cases h : frameDet σ (Sum.elim w P) = 0
  · by_contra hne
    exact hne (frameDet_sum_elim_eq hw hP' hP fun h' => hne (h'.trans h.symm)).symm
  · exact frameDet_sum_elim_eq hw hP hP' h

end SpineCalculus

end
