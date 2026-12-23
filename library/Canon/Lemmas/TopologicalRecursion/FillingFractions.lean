/-
The argument of the theta functions in the non-perturbative kernels.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.FurtherNotions.ThetaModular

/-!
# The sum over the filling fractions

In the non-perturbative partition function of Borot and Eynard the theta function stands for a sum
over the filling fractions in `ħ ℤ^g`.  For a quadratic function `F₀` with second derivatives
`2πi τ` and with gradient `b` at the filling fraction `a / (2πi)` the sum of `exp (ħ⁻² F₀)` is a
multiple of the theta function at the argument `ζ` of the kernels, and a change of the gradient by
`2πiħ c` adds `c` to this argument.

## Main results

* `TopologicalRecursion.exists_sum_fillingFractions_eq`: the sum over the filling fractions.
-/

open Matrix
open scoped Real

noncomputable section

namespace TopologicalRecursion

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

/-- **The theta function comes from the sum over the filling fractions.**  For a quadratic function
`F₀` with second derivatives `2πi τ` and with the gradient `b + 2πiħ c` at the filling fraction
`a / (2πi)` the sum of `exp (ħ⁻² F₀)` over the filling fractions in `ħ ℤ^g` is, up to the
exponential of a linear function of `c`, the theta function at `ζ + c`. -/
theorem exists_sum_fillingFractions_eq (hτ : IsUnit (τ.map Complex.im).det) (hs : τ.transpose = τ)
    (a b : Fin g → ℂ) {ħ : ℂ} (hħ : ħ ≠ 0) {x : (Fin g → ℤ) → Fin g → ℂ}
    (hx : ∀ n i, x n i = ħ * n i - a i / (2 * π * Complex.I)) :
    ∃ (C : ℂ) (l : Fin g → ℂ), C ≠ 0 ∧ ∀ c : Fin g → ℂ, ∑' n,
      Complex.exp (((b + (2 * π * Complex.I * ħ) • c) ⬝ᵥ x n +
        2 * π * Complex.I * (x n ⬝ᵥ τ *ᵥ x n) / 2) / ħ ^ 2) =
        C * Complex.exp (l ⬝ᵥ c) *
          RiemannSurface.thetaWithCharacteristic τ 0 0 (thetaArgument τ a b ħ + c) := by
  obtain rfl : x = fun n i => ħ * n i - a i / (2 * π * Complex.I) := funext₂ hx
  clear hx
  obtain ⟨m, k, h⟩ := exists_thetaArgument_eq hτ a b ħ
  simp only [FurtherNotions.ThetaCell.cell, Complex.ofReal_intCast] at h
  set ζ := thetaArgument τ a b ħ
  have hc : 2 * π * Complex.I * ħ ≠ 0 := mul_ne_zero Complex.two_pi_I_ne_zero hħ
  have hsymm (x y : Fin g → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  obtain ⟨α, rfl⟩ : ∃ α : Fin g → ℂ, a = (2 * π * Complex.I * ħ) • α :=
    ⟨_, (smul_inv_smul₀ hc a).symm⟩
  obtain ⟨w, rfl⟩ : ∃ w : Fin g → ℂ, b = (2 * π * Complex.I * ħ) • (w + τ *ᵥ α) :=
    ⟨(2 * π * Complex.I * ħ)⁻¹ • b - τ *ᵥ α, by rw [sub_add_cancel, smul_inv_smul₀ hc]⟩
  rw [mulVec_smul, ← smul_sub, inv_smul_smul₀ hc, add_sub_cancel_right] at h
  set K : Fin g → ℂ := fun i => k i
  set M : Fin g → ℂ := fun i => m i
  have hw : w = ζ - M + τ *ᵥ K := by
    rw [h]
    abel
  refine ⟨Complex.exp (-(π * Complex.I * (K ⬝ᵥ τ *ᵥ K)) - 2 * π * Complex.I * (ζ ⬝ᵥ K) -
    2 * π * Complex.I * (w ⬝ᵥ α) - π * Complex.I * (α ⬝ᵥ τ *ᵥ α)),
    -(2 * π * Complex.I) • (K + α), Complex.exp_ne_zero _, fun c => ?_⟩
  rw [RiemannSurface.thetaWithCharacteristic,
    ← (Equiv.addRight k).tsum_eq (RiemannSurface.thetaTerm τ 0 0 (ζ + c)), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  set N : Fin g → ℂ := fun i => n i
  have hx : (fun i => ħ * (n i : ℂ) - ((2 * π * Complex.I * ħ) • α) i / (2 * π * Complex.I)) =
      ħ • (N - α) := by
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, N]
    field_simp
  have hNK : (fun i => (((Equiv.addRight k) n i : ℤ) : ℂ) + (0 : Fin g → ℂ) i) = N + K := by
    funext i
    simp [N, K]
  have hMN : M ⬝ᵥ N = ((∑ i, m i * n i : ℤ) : ℂ) := by
    simp [dotProduct, M, N]
  simp only [hx, RiemannSurface.thetaTerm, hNK, add_zero]
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-∑ i, m i * n i, ?_⟩
  rw [Int.cast_neg, ← hMN, hw]
  simp only [smul_dotProduct, dotProduct_smul, mulVec_smul, mulVec_sub, mulVec_add, add_dotProduct,
    dotProduct_add, sub_dotProduct, dotProduct_sub, smul_eq_mul, neg_smul, neg_dotProduct]
  rw [dotProduct_comm (τ *ᵥ α), dotProduct_comm (τ *ᵥ K), dotProduct_comm (τ *ᵥ α),
    dotProduct_comm (τ *ᵥ K), hsymm α N, hsymm K N, dotProduct_comm K c, dotProduct_comm α c]
  field_simp
  ring

end TopologicalRecursion

end
