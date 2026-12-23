/-
The linearised equations of nearby vortices.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.RightInverse

/-!
# The linearised equations of nearby vortices

The linearised vortex equations of nearby connections and sections differ by a small term of order
zero.

## Main results

* `SeibergWitten.PlaneVortex.norm_linearised_sub_le`: the difference of the equations.
* `SeibergWitten.PlaneVortex.integral_norm_sq_le_of_sub_le`: the square means of nearby fields.
-/

open Complex MeasureTheory StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ ε : ℝ} {g k : ℂ → ℝ} {z : ℂ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- Nearby potentials define nearby connections. -/
theorem norm_realConnection_sub_le (hg : DifferentiableAt ℝ g z) (hk : DifferentiableAt ℝ k z) :
    ‖realConnection g z - realConnection k z‖ ≤ 2 * ‖fderiv ℝ (fun w => g w - k w) z‖ := by
  have hc {f : ℂ → ℝ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
      fderiv ℝ (fun w => (f w : ℂ)) z v = fderiv ℝ f z v :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv v
  have h1 : realConnection g z - realConnection k z =
      -(I * (fderiv ℝ (fun w => g w - k w) z 1 + I * fderiv ℝ (fun w => g w - k w) z I)) := by
    rw [realConnection, realConnection, wirtingerBar, wirtingerBar, hc hg, hc hg, hc hk, hc hk,
      fderiv_fun_sub hg hk]
    simp only [sub_apply, ofReal_sub]
    ring
  have h2 (v : ℂ) := (fderiv ℝ (fun w => g w - k w) z).le_opNorm v
  rw [h1, norm_neg, norm_mul, norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  have h3 := h2 1
  have h4 := h2 I
  rw [norm_one, mul_one] at h3
  rw [norm_I, mul_one] at h4
  rw [norm_mul, norm_I, one_mul, norm_real, norm_real]
  linarith

/-- Nearby potentials define nearby sections. -/
theorem norm_exp_sub_exp_le {a b : ℝ} (h : |a - b| ≤ ε) (hε : ε ≤ 1) (w : ℂ) :
    ‖w * Real.exp a - w * Real.exp b‖ ≤ 2 * ε * ‖w * Real.exp b‖ := by
  have h1 : w * Real.exp a - w * Real.exp b = (Real.exp (a - b) - 1 : ℝ) * (w * Real.exp b) := by
    rw [Real.exp_sub]
    push_cast
    have := Complex.exp_ne_zero b
    field_simp
  rw [h1, norm_mul, norm_real]
  exact mul_le_mul_of_nonneg_right ((Real.abs_exp_sub_one_le (h.trans hε)).trans (by linarith))
    (norm_nonneg _)

/-- The norm of a term of order zero. -/
private theorem norm_term_le {u v w : ℂ} (x : EuclideanSpace ℂ (Fin 2)) (hu : ‖u‖ ≤ ε)
    (hv : ‖v‖ ≤ ε) (hw : ‖w‖ ≤ ε) :
    ‖(!₂[I * √(2 * κ) * u * x 1, v * x 1 - I * √(2 * κ) * w * x 0] : EuclideanSpace ℂ (Fin 2))‖ ≤
      (2 * √(2 * κ) + 1) * ε * ‖x‖ := by
  have h0 := PiLp.norm_apply_le x 0
  have h1 := PiLp.norm_apply_le x 1
  have hε := (norm_nonneg _).trans hu
  have h2 {u : ℂ} {i : Fin 2} (hu : ‖u‖ ≤ ε) (hi : ‖x i‖ ≤ ‖x‖) :
      ‖I * √(2 * κ) * u * x i‖ ≤ √(2 * κ) * ε * ‖x‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
  have h3 : ‖v * x 1‖ ≤ ε * ‖x‖ := by
    rw [norm_mul]
    gcongr
  have h4 (a b : ℂ) : ‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖ ≤ ‖a‖ + ‖b‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ _
    nlinarith [norm_nonneg a, norm_nonneg b]
  refine (h4 _ _).trans ((add_le_add (h2 hu h1) (norm_sub_le_of_le h3 (h2 hw h0))).trans_eq ?_)
  ring

/-- **Nearby connections and sections** define nearby linearised equations. -/
theorem norm_linearised_sub_le {q q' α α' : ℂ → ℂ} (x : ℂ → EuclideanSpace ℂ (Fin 2))
    (hq : ‖q z - q' z‖ ≤ ε) (hα : ‖α z - α' z‖ ≤ ε) :
    ‖linearised κ q α x z - linearised κ q' α' x z‖ ≤ (2 * √(2 * κ) + 1) * ε * ‖x z‖ ∧
      ‖adjointLinearised κ q α x z - adjointLinearised κ q' α' x z‖ ≤
        (2 * √(2 * κ) + 1) * ε * ‖x z‖ := by
  have h1 : ‖conj (α z - α' z)‖ ≤ ε := by rwa [norm_conj]
  constructor
  · convert norm_term_le (κ := κ) (v := -(I * (q z - q' z))) (x z) h1 (by simpa using hq) hα using 2
    ext i
    fin_cases i <;> simp [linearised, dbar] <;> ring
  · convert norm_term_le (κ := κ) (v := I * conj (q z - q' z)) (x z) h1
      (by rwa [norm_mul, norm_I, one_mul, norm_conj]) hα using 2
    ext i
    fin_cases i <;> simp [adjointLinearised, del] <;> ring

/-- The inequality of Cauchy and Schwarz. -/
theorem norm_integral_inner_sq_le (hx : MemLp x 2) (hy : MemLp y 2) :
    ‖∫ z, inner ℂ (x z) (y z)‖ ^ 2 ≤ (∫ z, ‖x z‖ ^ 2) * ∫ z, ‖y z‖ ^ 2 := by
  rw [← inner_toLp hx hy, ← norm_toLp_sq hx, ← norm_toLp_sq hy, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- The square means of two fields that differ by a small multiple of a third. -/
theorem integral_norm_sq_le_of_sub_le {x y v : ℂ → EuclideanSpace ℂ (Fin 2)} {δ : ℝ}
    (hx : MemLp x 2) (hy : MemLp y 2) (hv : MemLp v 2) (h : ∀ z, ‖y z - x z‖ ≤ δ * ‖v z‖) :
    ∫ z, ‖x z‖ ^ 2 ≤ 2 * (∫ z, ‖y z‖ ^ 2) + 2 * δ ^ 2 * ∫ z, ‖v z‖ ^ 2 := by
  have hi {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : MemLp x 2) : Integrable fun z => ‖x z‖ ^ 2 :=
    hx.integrable_norm_pow two_ne_zero
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi hy).const_mul 2) ((hi hv).const_mul (2 * δ ^ 2))]
  refine integral_mono (hi hx)
    (((hi hy).const_mul 2).add ((hi hv).const_mul (2 * δ ^ 2))) fun z => ?_
  have h1 : ‖x z‖ ≤ ‖y z‖ + δ * ‖v z‖ := by
    have h2 := norm_sub_norm_le (x z) (y z)
    rw [norm_sub_rev] at h2
    linarith [h z]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  dsimp only
  nlinarith [sq_nonneg (‖y z‖ - δ * ‖v z‖)]

end SeibergWitten.PlaneVortex
