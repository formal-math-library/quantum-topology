/-
Unitary frames of positive invariant two-forms.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.SmoothUnitary
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Unitary frames of positive invariant two-forms

An antisymmetric real bilinear form `W` on `ℂ^d`, invariant under `i` and with `W v (i v) > 0`, is
the imaginary part of the Hermitian form `W u (i v) + i W u v`.  For a smooth family there is a
smooth family of complex linear automorphisms that carry it to `∑ dx_k ∧ dy_k`.

## Main results

* `HodgeRiemann.exists_contDiff_kahler_frame`: `W (A u) (A v) = im (ū ⬝ v)` with `A` smooth.
-/

open Matrix Finset
open scoped ContDiff ComplexOrder ComplexConjugate

noncomputable section

namespace HodgeRiemann

variable {d : ℕ}

/-- The Hermitian form with a given imaginary part that is invariant under `i`. -/
def hermitianOf (W : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ)
    (hW : ∀ u v, W (Complex.I • u) (Complex.I • v) = W u v) :
    (Fin d → ℂ) →ₗ⋆[ℂ] (Fin d → ℂ) →ₗ[ℂ] ℂ := by
  have hI : ∀ u v, W (Complex.I • u) v = -W u (Complex.I • v) := fun u v => by
    rw [← hW u (Complex.I • v), smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_neg]
  have hsplit : ∀ (c : ℂ) (u : Fin d → ℂ), c • u = c.re • u + c.im • (Complex.I • u) := fun c u =>
    funext fun i => Complex.ext
      (by simp [Complex.real_smul, sub_eq_add_neg]) (by simp [Complex.real_smul, add_comm])
  refine LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v => (W u (Complex.I • v) : ℂ) + Complex.I * W u v)
    (fun u u' v => by simp [mul_add, add_add_add_comm]) (fun c u v => ?_)
    (fun u v v' => by simp [mul_add, add_add_add_comm]) fun c u v => ?_
  · rw [hsplit c u]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hI,
      smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_neg]
    apply Complex.ext <;> simp
  · rw [smul_comm Complex.I c v, hsplit c v, hsplit c (Complex.I • v)]
    simp only [map_add, map_smul, smul_eq_mul, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
      RingHom.id_apply]
    refine Complex.ext ?_ ?_
    · simp
      ring
    · simp

theorem hermitianOf_apply (W : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ)
    (hW : ∀ u v, W (Complex.I • u) (Complex.I • v) = W u v) (u v : Fin d → ℂ) :
    hermitianOf W hW u v = (W u (Complex.I • v) : ℂ) + Complex.I * W u v := rfl

/-- A sesquilinear form is given by its matrix in the standard basis. -/
theorem sesquilinear_eq_dotProduct (H : (Fin d → ℂ) →ₗ⋆[ℂ] (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (u v : Fin d → ℂ) : H u v =
      star u ⬝ᵥ Matrix.of (fun i j => H (Pi.single i 1) (Pi.single j 1)) *ᵥ v := by
  conv_lhs => rw [pi_eq_sum_univ' u, pi_eq_sum_univ' v]
  simp only [map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
    map_smul, smul_eq_mul, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
    mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}

/-- A smooth family of positive invariant two-forms has a smooth unitary frame. -/
theorem exists_contDiff_kahler_frame (W : E → (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ)
    (hW : ∀ u v, ContDiff ℝ n fun z => W z u v)
    (hanti : ∀ z u v, W z u v = -W z v u)
    (hI : ∀ z u v, W z (Complex.I • u) (Complex.I • v) = W z u v)
    (hpos : ∀ z v, v ≠ 0 → 0 < W z v (Complex.I • v)) :
    ∃ A B : E → Matrix (Fin d) (Fin d) ℂ, (∀ i j, ContDiff ℝ n fun z => A z i j) ∧
      (∀ i j, ContDiff ℝ n fun z => B z i j) ∧ (∀ z, A z * B z = 1 ∧ B z * A z = 1) ∧
        ∀ z u v, W z (A z *ᵥ u) (A z *ᵥ v) = (star u ⬝ᵥ v).im := by
  have him : ∀ z u v, (hermitianOf (W z) (hI z) u v).im = W z u v := fun z u v => by
    simp [hermitianOf_apply]
  have hswap : ∀ z u v, star (hermitianOf (W z) (hI z) u v) = hermitianOf (W z) (hI z) v u :=
    fun z u v => by
      have h : W z u (Complex.I • v) = W z v (Complex.I • u) := by
        rw [← hI z u (Complex.I • v), hanti, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
        simp
      apply Complex.ext <;> simp [hermitianOf_apply, h, hanti z v u]
  set M : E → Matrix (Fin d) (Fin d) ℂ := fun z =>
    Matrix.of fun i j => hermitianOf (W z) (hI z) (Pi.single i 1) (Pi.single j 1) with hMdef
  have happly : ∀ z u v, hermitianOf (W z) (hI z) u v = star u ⬝ᵥ M z *ᵥ v :=
    fun z => sesquilinear_eq_dotProduct _
  have hMp : ∀ z, (M z).PosDef := fun z =>
    Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => hswap z _ _)
      fun v hv => by
        rw [← happly, Complex.lt_def]
        constructor
        · simpa [hermitianOf_apply] using hpos z v hv
        · rw [him, Complex.zero_im]
          linarith [hanti z v v]
  have hMs : ∀ i j, ContDiff ℝ n fun z => M z i j := fun i j => by
    simp only [hMdef, Matrix.of_apply, hermitianOf_apply]
    exact (Complex.ofRealCLM.contDiff.comp (hW _ _)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hW _ _)))
  obtain ⟨A, hA, hA1⟩ := exists_contDiff_unitary_frame hMs hMp
  refine ⟨A, fun z => (A z)ᴴ * M z, hA, fun i j => ?_,
    fun z => ⟨mul_eq_one_comm.1 (hA1 z), hA1 z⟩, fun z u v => ?_⟩
  · simp only [mul_apply, conjTranspose_apply]
    exact ContDiff.sum fun k _ => (Complex.conjCLE.contDiff.comp (hA k i)).mul (hMs k j)
  rw [← him, happly, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hA1,
    one_mulVec]

end HodgeRiemann
