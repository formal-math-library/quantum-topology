/-
The argument of the theta functions for real vectors of periods.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel

/-!
# The argument of the theta functions

Where the integrals of a one-form over the cycles are real multiples of `2πiħ`, the argument of the
theta functions in the non-perturbative kernels is made of the fractional parts of these multiples.

## Main results

* `TopologicalRecursion.thetaArgument_eq_fract_sub_fract`: the formula of Borot and Eynard.
* `TopologicalRecursion.eq_thetaArgument_iff_existsUnique`: the argument for all periods.
-/

open Matrix
open scoped Real

noncomputable section

namespace TopologicalRecursion

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

/-- **The argument `ζ` of the theta functions.**  If the vectors `α = a / (2πiħ)` and
`β = b / (2πiħ)` are real, it is `frac β - τ frac α`. -/
theorem thetaArgument_eq_fract_sub_fract (hτ : IsUnit (τ.map Complex.im).det) {a b : Fin g → ℂ}
    {ħ : ℂ} {α β : Fin g → ℝ} (ha : (2 * π * Complex.I * ħ)⁻¹ • a = fun i => (α i : ℂ))
    (hb : (2 * π * Complex.I * ħ)⁻¹ • b = fun i => (β i : ℂ)) :
    thetaArgument τ a b ħ = (fun i => ((Int.fract (β i) : ℝ) : ℂ)) -
      τ *ᵥ fun i => ((Int.fract (α i) : ℝ) : ℂ) := by
  have h : (2 * π * Complex.I * ħ)⁻¹ • (b - τ *ᵥ a) =
      (fun i => (β i : ℂ)) - τ *ᵥ fun i => (α i : ℂ) := by
    rw [← ha, ← hb, smul_sub, mulVec_smul]
  have hs : -((τ.map Complex.im)⁻¹ *ᵥ
      fun i => (((fun i => (β i : ℂ)) - τ *ᵥ fun i => (α i : ℂ)) i).im) = α := by
    have h1 : (fun i => (((fun i => (β i : ℂ)) - τ *ᵥ fun i => (α i : ℂ)) i).im) =
        -(τ.map Complex.im *ᵥ α) := by
      funext i
      simp [mulVec, dotProduct]
    rw [h1, mulVec_neg, neg_neg, mulVec_mulVec, nonsing_inv_mul _ hτ, one_mulVec]
  simp only [thetaArgument, h, hs]
  simp

/-- **The argument `ζ` of the theta functions, in general.**  There are unique real vectors `r` and
`s` with `(b - τ a) / (2πiħ) = r - τ s`, and the argument is `frac r - τ frac s`. -/
theorem eq_thetaArgument_iff_existsUnique (hτ : IsUnit (τ.map Complex.im).det) {a b z : Fin g → ℂ}
    {ħ : ℂ} : z = thetaArgument τ a b ħ ↔ ∃! p : (Fin g → ℝ) × (Fin g → ℝ),
      (2 * π * Complex.I * ħ)⁻¹ • (b - τ *ᵥ a) =
        (fun i => (p.1 i : ℂ)) - τ *ᵥ (fun i => (p.2 i : ℂ)) ∧
      z = (fun i => ((Int.fract (p.1 i) : ℝ) : ℂ)) -
        τ *ᵥ fun i => ((Int.fract (p.2 i) : ℝ) : ℂ) := by
  generalize hw : (2 * π * Complex.I * ħ)⁻¹ • (b - τ *ᵥ a) = w
  let s : Fin g → ℝ := -((τ.map Complex.im)⁻¹ *ᵥ fun i => (w i).im)
  let r : Fin g → ℝ := fun i => (w i + (τ *ᵥ fun j => (s j : ℂ)) i).re
  have hz : thetaArgument τ a b ħ = (fun i => ((Int.fract (r i) : ℝ) : ℂ)) -
      τ *ᵥ fun i => ((Int.fract (s i) : ℝ) : ℂ) := by
    simp only [thetaArgument, hw]
    rfl
  have him (v : Fin g → ℝ) (i : Fin g) :
      ((τ *ᵥ fun j => (v j : ℂ)) i).im = (τ.map Complex.im *ᵥ v) i := by
    simp [mulVec, dotProduct]
  have h1 : w = (fun i => (r i : ℂ)) - τ *ᵥ fun i => (s i : ℂ) := by
    refine eq_sub_of_add_eq (funext fun i => Complex.ext rfl ?_)
    have h3 : τ.map Complex.im *ᵥ s = -fun i => (w i).im := by
      rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hτ, one_mulVec]
    rw [Pi.add_apply, Complex.add_im, him, h3, Pi.neg_apply, add_neg_cancel, Complex.ofReal_im]
  have h2 (r' s' : Fin g → ℝ) (h : w = (fun i => (r' i : ℂ)) - τ *ᵥ fun i => (s' i : ℂ)) :
      r' = r ∧ s' = s := by
    have h3 : (fun i => (w i).im) = -(τ.map Complex.im *ᵥ s') := by
      funext i
      rw [h, Pi.sub_apply, Complex.sub_im, him, Complex.ofReal_im, zero_sub, Pi.neg_apply]
    have h4 : s' = s := by
      change s' = -((τ.map Complex.im)⁻¹ *ᵥ fun i => (w i).im)
      rw [h3, mulVec_neg, neg_neg, mulVec_mulVec, nonsing_inv_mul _ hτ, one_mulVec]
    refine ⟨funext fun i => ?_, h4⟩
    change r' i = (w i + (τ *ᵥ fun j => (s j : ℂ)) i).re
    rw [← h4, h, Pi.sub_apply, sub_add_cancel, Complex.ofReal_re]
  rw [hz]
  refine ⟨fun h => ⟨(r, s), ⟨h1, h⟩, fun p hp => ?_⟩, fun ⟨p, hp, _⟩ => ?_⟩
  · exact Prod.ext (h2 _ _ hp.1).1 (h2 _ _ hp.1).2
  · rw [← (h2 _ _ hp.1).1, ← (h2 _ _ hp.1).2]
    exact hp.2

end TopologicalRecursion

end
