/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The determinant of forms against duals of translations

Let `T j` be vectors of a free module and let linear forms `z b`, killing them, make a basis with
forms dual to them.  The determinant of a family `g` of forms killing the `T j` completed by forms
dual to them does not depend on these duals: it is the determinant of the coefficients of `g` in
the `z b`, times that of the basis.  It satisfies the relation of Cramer, and changes by
determinants under linear maps.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.formDet`: the determinant.

## Main results

* `OblomkovRozansky.Markov.formDet_eq_mul`: its value in a frame.
* `OblomkovRozansky.Markov.formDet_congr`: independence of the duals.
* `OblomkovRozansky.Markov.sum_formDet_smul`: Cramer's relation.
-/

noncomputable section

open Matrix

namespace OblomkovRozansky.Markov

variable {R : Type*} [CommRing R] {ι μ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ]
  [DecidableEq μ] [Fintype τ] [DecidableEq τ] (e : ι ≃ μ ⊕ τ)

/-- The determinant of a square family of forms in two parts. -/
def formDet (g : μ → ι → R) (φ : τ → ι → R) : R :=
  (Matrix.of fun o => Sum.elim g φ (e o)).det

/-- Forms taking the values of the unit matrix at the translations. -/
def IsDualFamily (T φ : τ → ι → R) : Prop :=
  ∀ i j, φ i ⬝ᵥ T j = (1 : Matrix τ τ R) i j

omit [Fintype μ] [DecidableEq μ] [Fintype τ] [DecidableEq τ] in
/-- A map of rings carries the determinant to that of the images. -/
theorem map_formDet {S : Type*} [CommRing S] (f : R →+* S) (g : μ → ι → R) (φ : τ → ι → R) :
    f (formDet e g φ) = formDet e (fun b => f ∘ g b) (fun j => f ∘ φ j) := by
  rw [formDet, formDet, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun o o' => ?_)
  cases h : e o <;> simp [h]

omit [Fintype μ] [DecidableEq μ] [Fintype τ] [DecidableEq τ] in
/-- A linear map of the forms multiplies by its determinant. -/
theorem formDet_vecMul (g : μ → ι → R) (φ : τ → ι → R) (H : Matrix ι ι R) :
    formDet e (fun b => g b ᵥ* H) (fun j => φ j ᵥ* H) = formDet e g φ * H.det := by
  rw [formDet, formDet, ← Matrix.det_mul]
  refine congrArg Matrix.det (Matrix.ext fun o o' => ?_)
  cases h : e o <;> simp [h, Matrix.mul_apply, vecMul, dotProduct]

/-- Recombining both parts multiplies by the determinants of the coefficients. -/
theorem formDet_combination (C : Matrix μ μ R) (P : Matrix τ μ R) (D : Matrix τ τ R)
    (g : μ → ι → R) (φ : τ → ι → R) :
    formDet e (fun b => ∑ c, C b c • g c)
        (fun j => (∑ c, P j c • g c) + ∑ k, D j k • φ k) =
      C.det * D.det * formDet e g φ := by
  rw [← det_fromBlocks_zero₁₂ C P D, ← det_submatrix_equiv_self e (fromBlocks C 0 P D), formDet,
    formDet, ← Matrix.det_mul]
  refine congrArg Matrix.det (Matrix.ext fun o o' => ?_)
  rw [Matrix.mul_apply, ← e.symm.sum_comp]
  cases h : e o <;> simp [h, Fintype.sum_sum_type, Finset.sum_apply]

variable {e} {T : τ → ι → R} {z : μ → ι → R} {φ₀ : τ → ι → R}
  (hz : ∀ b j, z b ⬝ᵥ T j = 0) (hφ₀ : IsDualFamily T φ₀) (hu : IsUnit (formDet e z φ₀))

omit [DecidableEq μ] in
include hz hφ₀ hu in
/-- A form killing the translations is a combination of the frame. -/
theorem exists_eq_sum_frame {ψ : ι → R} (hψ : ∀ j, ψ ⬝ᵥ T j = 0) :
    ∃ c : μ → R, ψ = ∑ b, c b • z b := by
  set M : Matrix ι ι R := Matrix.of fun o => Sum.elim z φ₀ (e o)
  set a := ψ ᵥ* M⁻¹
  have ha : ψ = (∑ b, a (e.symm (.inl b)) • z b) + ∑ k, a (e.symm (.inr k)) • φ₀ k := by
    have h : a ᵥ* M = ψ := by rw [vecMul_vecMul, nonsing_inv_mul M hu, vecMul_one]
    funext o
    rw [← h, vecMul, dotProduct, ← e.symm.sum_comp]
    simp [M, Fintype.sum_sum_type, Finset.sum_apply]
  have h0 : ∀ j, a (e.symm (.inr j)) = 0 := fun j => by
    have := hψ j
    rw [ha, add_dotProduct, sum_dotProduct, sum_dotProduct] at this
    simpa [smul_dotProduct, hz, hφ₀ _ j, Matrix.one_apply] using this
  refine ⟨fun b => a (e.symm (.inl b)), ?_⟩
  rw [ha]
  simp [h0]

include hz hφ₀ hu in
/-- **The determinant in a frame.** -/
theorem formDet_eq_mul {g : μ → ι → R} {C : Matrix μ μ R} (hC : ∀ b, g b = ∑ c, C b c • z c)
    {φ : τ → ι → R} (hφ : IsDualFamily T φ) :
    formDet e g φ = C.det * formDet e z φ₀ := by
  choose P hP using fun j => exists_eq_sum_frame hz hφ₀ hu (ψ := φ j - φ₀ j) fun k => by
    rw [sub_dotProduct, hφ j k, hφ₀ j k, sub_self]
  have h := formDet_combination e C (Matrix.of P) 1 z φ₀
  rw [det_one, mul_one] at h
  rw [← h]
  congr 1
  · exact funext hC
  · funext j
    rw [show (∑ c, Matrix.of P j c • z c) = φ j - φ₀ j from (hP j).symm,
      show ∑ k, (1 : Matrix τ τ R) j k • φ₀ k = φ₀ j by simp [Matrix.one_apply], sub_add_cancel]

include hz hφ₀ hu in
/-- **Independence of the duals.** -/
theorem formDet_congr {g : μ → ι → R} (hg : ∀ b j, g b ⬝ᵥ T j = 0) {φ φ' : τ → ι → R}
    (hφ : IsDualFamily T φ) (hφ' : IsDualFamily T φ') : formDet e g φ = formDet e g φ' := by
  choose C hC using fun b => exists_eq_sum_frame hz hφ₀ hu (hg b)
  rw [formDet_eq_mul hz hφ₀ hu (C := Matrix.of C) hC hφ,
    formDet_eq_mul hz hφ₀ hu (C := Matrix.of C) hC hφ']

/-- Cramer's relation between the rows of a matrix with one row more than columns. -/
theorem sum_det_submatrix_mul {k : ℕ} (C : Matrix (Fin (k + 1)) (Fin k) R) (c : Fin k) :
    ∑ b, (-1 : R) ^ b.val * (C.submatrix b.succAbove id).det * C b c = 0 := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) R := Matrix.of fun b => Fin.cons (C b c) (C b)
  have h : M.det = 0 := det_zero_of_column_eq (Fin.succ_ne_zero c).symm fun b => by simp [M]
  rw [det_succ_column_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show M.submatrix b.succAbove Fin.succ = C.submatrix b.succAbove id from
    Matrix.ext fun i j => by simp [M]]
  simp only [M, Matrix.of_apply, Fin.cons_zero]
  ring

variable {k : ℕ} {e' : ι ≃ Fin k ⊕ τ} {z' : Fin k → ι → R}

/-- **Cramer's relation.** -/
theorem sum_formDet_smul (hz : ∀ b j, z' b ⬝ᵥ T j = 0) (hφ₀ : IsDualFamily T φ₀)
    (hu : IsUnit (formDet e' z' φ₀)) {g : Fin (k + 1) → ι → R}
    (hg : ∀ b j, g b ⬝ᵥ T j = 0) {φ : τ → ι → R} (hφ : IsDualFamily T φ) :
    ∑ b, ((-1 : R) ^ b.val * formDet e' (g ∘ b.succAbove) φ) • g b = 0 := by
  choose C hC using fun b => exists_eq_sum_frame hz hφ₀ hu (hg b)
  have hd : ∀ b : Fin (k + 1), formDet e' (g ∘ b.succAbove) φ =
      ((Matrix.of C).submatrix b.succAbove id).det * formDet e' z' φ₀ := fun b =>
    formDet_eq_mul hz hφ₀ hu (fun i => hC _) hφ
  calc ∑ b, ((-1 : R) ^ b.val * formDet e' (g ∘ b.succAbove) φ) • g b
      = ∑ c, (formDet e' z' φ₀ *
          ∑ b, (-1 : R) ^ b.val * ((Matrix.of C).submatrix b.succAbove id).det * C b c) •
            z' c := by
        simp only [hd]
        rw [Finset.sum_congr rfl fun b _ => congrArg _ (hC b)]
        simp only [Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1
        ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [show ∑ b, (-1 : R) ^ b.val * ((Matrix.of C).submatrix b.succAbove id).det * C b c = 0
          from sum_det_submatrix_mul (Matrix.of C) c, mul_zero, zero_smul]

end OblomkovRozansky.Markov
