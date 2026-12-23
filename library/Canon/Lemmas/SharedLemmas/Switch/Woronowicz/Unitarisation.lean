import Canon.Lemmas.Analysis.CStarAlgebra.States
import Canon.Lemmas.SharedLemmas.Switch.Woronowicz.Generation
import Mathlib.Analysis.Matrix.Order

/-!
# Unitary corepresentations from invertible ones

Along a comultiplication with a Haar state every invertible matrix `v` with
`Δ v_ij = ∑ k, v_ik ⊗ v_kj` is conjugate, by an invertible complex matrix, to a unitary
corepresentation.
-/

noncomputable section

open Matrix CStarMinTensor CompactMatrixQuantumGroup
open scoped ComplexOrder MatrixOrder

universe u

namespace SharedLemmas.Woronowicz

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : StrongDual ℂ A}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {v : Matrix ι ι A} {w : Matrix κ κ A}

/-- Multiplying by complex matrices keeps the entries in a subspace. -/
theorem conj_mem {M : Submodule ℂ A} (hv : ∀ i j, v i j ∈ M) {o : Type*} (S : Matrix o ι ℂ)
    (T : Matrix ι o ℂ) (a b : o) :
    (S.map (algebraMap ℂ A) * v * T.map (algebraMap ℂ A)) a b ∈ M := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one]
  exact sum_mem fun i _ => M.smul_mem _ (sum_mem fun j _ => M.smul_mem _ (hv _ _))

/-- Conjugation by an invertible complex matrix is undone by its inverse. -/
theorem conj_conj [DecidableEq ι] {B C : Matrix ι ι ℂ} (h : C * B = 1) :
    C.map (algebraMap ℂ A) * (B.map (algebraMap ℂ A) * v * C.map (algebraMap ℂ A)) *
      B.map (algebraMap ℂ A) = v := by
  have hCB : C.map (algebraMap ℂ A) * B.map (algebraMap ℂ A) = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ (B.map _), hCB, Matrix.mul_one, ← Matrix.mul_assoc,
    hCB, Matrix.one_mul]

/-- The values of a Haar state on the products of entries of two matrices are averaged by it. -/
theorem sum_smul_star_mul (hh : IsHaarState Δ h.toLinearMap)
    (hw : ∀ i j, Δ (w i j) = ∑ k, tmul (w i k) (w k j))
    (hv : ∀ i j, Δ (v i j) = ∑ k, tmul (v i k) (v k j)) (a i : κ) (b j : ι) :
    ∑ p, ∑ k, h (star (w a p) * v b k) • (star (w p i) * v k j) =
      h (star (w a i) * v b j) • (1 : A) := by
  obtain ⟨-, _, R, -, hR, hΔ⟩ := hh
  simp only [ContinuousLinearMap.coe_coe] at hR hΔ
  rw [← (hΔ _).2, map_mul, StarHomClass.map_star Δ, hw, hv]
  simp only [star_sum, star_tmul, Finset.sum_mul, Finset.mul_sum, tmul_mul_tmul, map_sum, hR]
  exact Finset.sum_comm

/-- Conjugation by an invertible complex matrix keeps the comultiplication rule. -/
theorem comul_conj (hv : ∀ i j, Δ (v i j) = ∑ k, tmul (v i k) (v k j)) [DecidableEq ι]
    {B C : Matrix ι ι ℂ} (h : C * B = 1) (i j : ι) :
    letI w := B.map (algebraMap ℂ A) * v * C.map (algebraMap ℂ A)
    Δ (w i j) = ∑ k, tmul (w i k) (w k j) := by
  have hΔ {ι : Type _} [Fintype ι] {v : Matrix ι ι A} :
      (∀ i j, Δ (v i j) = ∑ k, tmul (v i k) (v k j)) ↔
        v.map Δ = v.map (inl A A) * v.map (inr A A) := by
    simp only [← Matrix.ext_iff, Matrix.map_apply, Matrix.mul_apply, inl_mul_inr]
  revert i j
  rw [hΔ] at hv ⊢
  have hmap (φ : A →⋆ₐ[ℂ] CStarMinTensor A A) (T : Matrix ι ι ℂ) :
      (T.map (algebraMap ℂ A)).map φ = T.map (algebraMap ℂ (CStarMinTensor A A)) :=
    Matrix.ext fun i j => AlgHomClass.commutes φ (T i j)
  have hCB : C.map (algebraMap ℂ (CStarMinTensor A A)) * B.map (algebraMap ℂ _) = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [Matrix.map_mul, hmap, hv]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (C.map _) (B.map _), hCB, Matrix.one_mul]

/-- Conjugation by an invertible complex matrix keeps the invertibility of the transpose. -/
theorem isUnit_transpose_conj [DecidableEq ι] {B C : Matrix ι ι ℂ} (hBC : B * C = 1)
    (hCB : C * B = 1) (hv : IsUnit vᵀ) :
    IsUnit (B.map (algebraMap ℂ A) * v * C.map (algebraMap ℂ A))ᵀ := by
  have hunit {S T : Matrix ι ι ℂ} (h : S * T = 1) (h' : T * S = 1) :
      IsUnit (Sᵀ.map (algebraMap ℂ A)) :=
    isUnit_iff_exists.2 ⟨Tᵀ.map (algebraMap ℂ A), by
      rw [← Matrix.map_mul, ← transpose_mul, h', transpose_one, Matrix.map_one _ (map_zero _)
        (map_one _)], by
      rw [← Matrix.map_mul, ← transpose_mul, h, transpose_one, Matrix.map_one _ (map_zero _)
        (map_one _)]⟩
  have hT : (B.map (algebraMap ℂ A) * v * C.map (algebraMap ℂ A))ᵀ =
      Cᵀ.map (algebraMap ℂ A) * vᵀ * Bᵀ.map (algebraMap ℂ A) := by
    ext i j
    simp only [transpose_apply, Matrix.mul_apply, Matrix.map_apply, Finset.smul_sum,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..
  rw [hT]
  exact ((hunit hCB hBC).mul hv).mul (hunit hBC hCB)

/-- An invertible matrix with the comultiplication rule is conjugate to a unitary corepresentation:
the positive matrix `Q_ij = ∑ k, h (v_ki* v_kj)` satisfies `v* Q v = Q`. -/
theorem exists_conj_mem_unitary (hh : IsHaarState Δ h.toLinearMap)
    (hv : ∀ i j, Δ (v i j) = ∑ k, tmul (v i k) (v k j)) [DecidableEq ι] (hu : IsUnit v) :
    ∃ B C : Matrix ι ι ℂ, B * C = 1 ∧ C * B = 1 ∧
      B.map (algebraMap ℂ A) * v * C.map (algebraMap ℂ A) ∈ unitary (Matrix ι ι A) := by
  set Q : Matrix ι ι ℂ := of fun i j => h ((star v * v) i j)
  have hinv : star v * Q.map (algebraMap ℂ A) * v = Q.map (algebraMap ℂ A) := by
    ext i j
    have hQ (a : ι) := sum_smul_star_mul hh hv hv a i a j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply, Q, of_apply, map_sum,
      Algebra.algebraMap_eq_smul_one, ← hQ, Finset.sum_mul, Finset.mul_sum, mul_smul_comm,
      smul_mul_assoc, mul_one]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hquad (ξ : ι → ℂ) : star ξ ⬝ᵥ (Q *ᵥ ξ) =
      ∑ k, h (star (∑ j, ξ j • v k j) * ∑ j, ξ j • v k j) := by
    simp only [Q, dotProduct, mulVec, of_apply, Matrix.mul_apply, Matrix.star_apply,
      Pi.star_apply, map_sum, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, map_smul, smul_eq_mul]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hQ : Q.PosDef := by
    refine .of_dotProduct_mulVec_pos ?_ fun ξ hξ => ?_
    · ext i j
      simp only [Q, conjTranspose_apply, of_apply, ← hh.1.map_star, ← Matrix.star_apply, star_mul,
        star_star]
    have hpos (k : ι) : 0 ≤ h (star (∑ j, ξ j • v k j) * ∑ j, ξ j • v k j) := hh.1.nonneg _
    rw [hquad]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hpos k) fun h0 => hξ (funext fun i => ?_)
    obtain ⟨w, hw⟩ := hu.exists_left_inv
    have := congrArg h (sum_mul_sum_smul hw ξ i)
    rw [map_smul, hh.1.map_one, smul_eq_mul, mul_one, map_sum] at this
    rw [← this]
    exact Finset.sum_eq_zero fun k _ => hh.1.mul_eq_zero
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => hpos k).1 h0.symm k (Finset.mem_univ k)) _
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have hBu : IsUnit B := isUnit_of_mul_isUnit_right (x := star B) (hB ▸ hQ.isUnit)
  obtain ⟨C, hBC, hCB⟩ := isUnit_iff_exists.1 hBu
  have hmul (S T : Matrix ι ι ℂ) :
      S.map (algebraMap ℂ A) * T.map (algebraMap ℂ A) = (S * T).map (algebraMap ℂ A) :=
    Matrix.map_mul.symm
  have hone : (1 : Matrix ι ι ℂ).map (algebraMap ℂ A) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have hstar (T : Matrix ι ι ℂ) : star (T.map (algebraMap ℂ A)) = (star T).map (algebraMap ℂ A) :=
    (conjTranspose_map _ algebraMap_star_comm).symm
  set w := B.map (algebraMap ℂ A) * v * C.map (algebraMap ℂ A)
  have hw : star w * w = 1 := by
    calc star w * w = (star C).map (algebraMap ℂ A) *
          (star v * ((star B).map (algebraMap ℂ A) * B.map (algebraMap ℂ A)) * v) *
          C.map (algebraMap ℂ A) := by
          simp only [w, star_mul, hstar, mul_assoc]
      _ = 1 := by
          rw [hmul, ← hB, hinv, hB, hmul, hmul, ← mul_assoc, ← star_mul, hBC, star_one, one_mul,
            hBC, hone]
  have hwu : IsUnit w := ((isUnit_iff_exists.2 ⟨_, by rw [hmul, hBC, hone], by
    rw [hmul, hCB, hone]⟩).mul hu).mul (isUnit_iff_exists.2 ⟨_, by rw [hmul, hCB, hone], by
    rw [hmul, hBC, hone]⟩)
  obtain ⟨x, hx⟩ := hwu.exists_right_inv
  exact ⟨B, C, hBC, hCB, Unitary.mem_iff.2 ⟨hw, left_inv_eq_right_inv hw hx ▸ hx⟩⟩

end SharedLemmas.Woronowicz
