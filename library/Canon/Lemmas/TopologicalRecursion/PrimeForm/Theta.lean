/-
The logarithmic derivative of theta functions.
-/
import Canon.Lemmas.Checks.RiemannTheta
import Canon.Lemmas.TopologicalRecursion.PrimeForm.PeriodLattice

/-!
# Theta functions and the lattice of periods

Translation by a vector of `ℤ^g + τ ℤ^g` multiplies a theta function with characteristic by the
exponential of a function of degree one, so that it changes the logarithmic derivative by a
constant.  This constant is that of a linear function of the imaginary part of the argument.

## Main definition

* `TopologicalRecursion.periodicLog τ μ ν c`: the logarithmic derivative of `ϑ[μ, ν]` along `c` plus
  the linear function that makes it periodic.

## Main results

* `TopologicalRecursion.exists_thetaWithCharacteristic_add`: translation by a vector of the lattice.
* `TopologicalRecursion.periodicLog_add`: periodicity.
* `TopologicalRecursion.thetaWithCharacteristic_neg`: odd characteristics give odd functions.
-/

noncomputable section

open Matrix RiemannSurface Checks.RiemannTheta
open scoped Real

namespace TopologicalRecursion

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {μ ν : Fin g → ℂ}

/-- Translation by a vector of the lattice multiplies a theta function by an exponential. -/
theorem exists_thetaWithCharacteristic_add (hτ : τ.IsSymm) (μ ν : Fin g → ℂ) (m n : Fin g → ℤ) :
    ∃ b : ℂ, ∀ w, thetaWithCharacteristic τ μ ν
      (w + ((fun k => (m k : ℂ)) + τ *ᵥ fun k => (n k : ℂ))) =
        Complex.exp (b - 2 * π * Complex.I * (w ⬝ᵥ fun k => (n k : ℂ))) *
          thetaWithCharacteristic τ μ ν w := by
  set m' : Fin g → ℂ := fun k => (m k : ℂ) with hm'
  set n' : Fin g → ℂ := fun k => (n k : ℂ) with hn'
  refine ⟨2 * π * Complex.I * (m' ⬝ᵥ μ) - π * Complex.I * (n' ⬝ᵥ τ *ᵥ n') -
    2 * π * Complex.I * (ν ⬝ᵥ n'), fun w => ?_⟩
  rw [thetaWithCharacteristic, thetaWithCharacteristic, ← tsum_mul_left,
    ← (Equiv.addRight n).tsum_eq fun p => Complex.exp _ * thetaTerm τ μ ν w p]
  refine tsum_congr fun p => ?_
  set x : Fin g → ℂ := fun k => (p k : ℂ) + μ k with hx
  have hp : (fun k => (((p + n) k : ℤ) : ℂ) + μ k) = x + n' := by
    ext k
    simp only [hx, hn', Pi.add_apply, Int.cast_add]
    ring
  have h1 : n' ⬝ᵥ τ *ᵥ x = x ⬝ᵥ τ *ᵥ n' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  have h2 : m' ⬝ᵥ x = ((∑ k, m k * p k : ℤ) : ℂ) + m' ⬝ᵥ μ := by
    simp only [dotProduct, hx, hm', mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul]
  simp only [Equiv.coe_addRight, thetaTerm, hp, ← hx]
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ k, m k * p k, ?_⟩
  simp only [mulVec_add, add_dotProduct, dotProduct_add, h1, h2, dotProduct_comm (τ *ᵥ n') x]
  ring

/-- The number `2πi c ⬝ s` for the vector `w = r + τ s` with real vectors `r` and `s`. -/
def latticeForm (τ : Matrix (Fin g) (Fin g) ℂ) (c w : Fin g → ℂ) : ℂ :=
  2 * π * Complex.I * ∑ k, c k * (((τ.map Complex.im)⁻¹ *ᵥ fun i => (w i).im) k : ℝ)

/-- The logarithmic derivative of `ϑ[μ, ν]` along `c`, and a linear function of the imaginary part
of the argument that makes the sum periodic. -/
def periodicLog (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν c w : Fin g → ℂ) : ℂ :=
  fderiv ℂ (thetaWithCharacteristic τ μ ν) w c / thetaWithCharacteristic τ μ ν w +
    latticeForm τ c w

/-- The zeros of a theta function are periodic. -/
theorem thetaWithCharacteristic_add_eq_zero_iff (hτ : τ.IsSymm) {l : Fin g → ℂ}
    (hl : l ∈ periodLattice τ) (w : Fin g → ℂ) :
    thetaWithCharacteristic τ μ ν (w + l) = 0 ↔ thetaWithCharacteristic τ μ ν w = 0 := by
  obtain ⟨m, n, rfl⟩ := hl
  obtain ⟨b, hb⟩ := exists_thetaWithCharacteristic_add hτ μ ν m n
  simp [hb]

/-- **Periodicity** of the logarithmic derivative with the linear function. -/
theorem periodicLog_add (hτ : τ.IsSymm) (hτ' : (τ.map Complex.im).PosDef) (c : Fin g → ℂ)
    {l w : Fin g → ℂ} (hl : l ∈ periodLattice τ) (hw : thetaWithCharacteristic τ μ ν w ≠ 0) :
    periodicLog τ μ ν c (w + l) = periodicLog τ μ ν c w := by
  obtain ⟨m, n, rfl⟩ := hl
  obtain ⟨b, hb⟩ := exists_thetaWithCharacteristic_add hτ μ ν m n
  set l : Fin g → ℂ := (fun k => (m k : ℂ)) + τ *ᵥ fun k => (n k : ℂ)
  set n' : Fin g → ℂ := fun k => (n k : ℂ)
  have hd := differentiable_thetaWithCharacteristic hτ' μ ν
  set T : (Fin g → ℂ) →L[ℂ] ℂ :=
    ∑ k, n' k • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) k with hT
  have hTn : ∀ w : Fin g → ℂ, T w = w ⬝ᵥ n' := fun w => by
    simp [hT, dotProduct, mul_comm]
  have h1 : HasFDerivAt (fun w : Fin g → ℂ => w ⬝ᵥ n') T w :=
    T.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun w => (hTn w).symm)
  have h2 := ((h1.const_mul (2 * π * Complex.I)).const_sub b).cexp.mul (hd w).hasFDerivAt
  have h3 := ((hd (w + l)).hasFDerivAt.comp w
    ((hasFDerivAt_id w).add_const l)).congr_of_eventuallyEq (.of_forall fun w => (hb w).symm)
  have h4 := congrArg (fun T => T c) (h3.unique h2)
  have h5 : ((τ.map Complex.im)⁻¹ *ᵥ fun i => ((w + l) i).im) =
      ((τ.map Complex.im)⁻¹ *ᵥ fun i => (w i).im) + fun k => (n k : ℝ) := by
    have h6 : (fun i => ((w + l) i).im) =
        (fun i => (w i).im) + τ.map Complex.im *ᵥ fun k => (n k : ℝ) := by
      ext i
      simp [l, mulVec, dotProduct]
    rw [h6, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hτ'.det_pos.ne'.isUnit, one_mulVec]
  have h6 := Complex.exp_ne_zero (b - 2 * π * Complex.I * (w ⬝ᵥ n'))
  have h7 : fderiv ℂ (thetaWithCharacteristic τ μ ν) (w + l) c =
      Complex.exp (b - 2 * π * Complex.I * (w ⬝ᵥ n')) *
        (fderiv ℂ (thetaWithCharacteristic τ μ ν) w c -
          2 * π * Complex.I * (c ⬝ᵥ n') * thetaWithCharacteristic τ μ ν w) := by
    simp only [ContinuousLinearMap.comp_id, smul_neg, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, _root_.neg_apply] at h4
    rw [hTn] at h4
    linear_combination h4
  rw [periodicLog, periodicLog, latticeForm, latticeForm, h5, hb, h7, mul_div_mul_left _ _ h6,
    sub_div, mul_div_cancel_right₀ _ hw]
  simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib, dotProduct,
    Complex.ofReal_intCast]
  ring

/-- A theta function with an odd half-integral characteristic is odd. -/
theorem thetaWithCharacteristic_neg (τ : Matrix (Fin g) (Fin g) ℂ) {a b : Fin g → ℤ}
    (h : Odd (∑ k, a k * b k)) (w : Fin g → ℂ) :
    thetaWithCharacteristic τ (fun k => a k / 2) (fun k => b k / 2) (-w) =
      -thetaWithCharacteristic τ (fun k => a k / 2) (fun k => b k / 2) w := by
  obtain ⟨r, hr⟩ := h
  rw [thetaWithCharacteristic, thetaWithCharacteristic, ← tsum_neg,
    ← ((Equiv.neg _).trans (Equiv.subRight a)).tsum_eq fun p => -thetaTerm τ _ _ w p]
  refine tsum_congr fun p => ?_
  set x : Fin g → ℂ := fun k => (p k : ℂ) + a k / 2 with hx
  set v : Fin g → ℂ := fun k => (b k : ℂ) / 2 with hv
  have hp : (fun k => (((-p - a) k : ℤ) : ℂ) + a k / 2) = -x := by
    ext k
    simp only [hx, Pi.neg_apply, Pi.sub_apply, Int.cast_sub, Int.cast_neg]
    ring
  have h2 : 2 * (v ⬝ᵥ x) = ((∑ k, b k * p k + r : ℤ) : ℂ) + 1 / 2 := by
    have h3 : ∑ k, (a k : ℂ) * b k = 2 * r + 1 := by exact_mod_cast hr
    have h4 : 2 * (v ⬝ᵥ x) = ∑ k, (b k : ℂ) * p k + (∑ k, (a k : ℂ) * b k) / 2 := by
      rw [dotProduct, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hx, hv]
      ring
    rw [h4, h3]
    push_cast
    ring
  change thetaTerm τ _ v (-w) p = -thetaTerm τ _ v w (-p - a)
  simp only [thetaTerm, hp, ← hx]
  rw [← neg_one_mul (Complex.exp _), ← Complex.exp_pi_mul_I, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ k, b k * p k + r, ?_⟩
  simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, add_dotProduct]
  linear_combination 2 * π * Complex.I * h2

end TopologicalRecursion

end
