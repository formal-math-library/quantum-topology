/-
A function with a jump on the flat torus, and its Fourier coefficients.
-/
import Canon.Lemmas.Manifold.TorusSobolevFourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A function with a jump on the flat torus

On the flat torus `ℝᵈ / ℤᵈ` let `t ∈ [0, 1)` be the representative of the `j`-th coordinate.  The
function `exp (π i t)` has modulus one and is square integrable, but it jumps from `-1` to `1`
across the hypersurface `t = 0`.  Its Fourier coefficients along the `j`-th axis are
`2 i / (π (1 - 2 m))`, which decay only like `1 / m`, so the function is of no Sobolev class
`L²_k` with `k ≥ 1`.

## Main results

* `Manifold.FlatTorus.mFourierCoeff_exp_pi_I_lift_single`: the Fourier coefficients along the
  axis.
* `Manifold.FlatTorus.not_memFrameL2Sobolev_succ_exp_pi_I_lift`: the function is not of class
  `L²_(k + 1)`.
-/

open MeasureTheory Set
open scoped Real

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- The function `exp (π i t)` of the representative `t ∈ [0, 1)` of a coordinate has modulus
one. -/
theorem norm_exp_pi_I_lift (j : Fin d) (q : FlatTorus d) :
    ‖Complex.exp (π * Complex.I * (lift q j : ℝ))‖ = 1 := by
  have h : (π * Complex.I * (lift q j : ℝ) : ℂ) = ((π * lift q j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The integral of `exp (π i (1 - 2 m) t)` over the unit interval. -/
theorem integral_exp_pi_I_mul (m : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (π * Complex.I * (1 - 2 * m) * t) =
      2 * Complex.I / (π * (1 - 2 * m)) := by
  have hm : ((1 : ℂ) - 2 * m) ≠ 0 := by
    intro h
    have h2 : ((1 - 2 * m : ℤ) : ℂ) = 0 := by
      push_cast
      exact h
    have h3 : (1 - 2 * m : ℤ) = 0 := by exact_mod_cast h2
    omega
  have hc : (π * Complex.I * (1 - 2 * m) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero) hm
  rw [integral_exp_mul_complex hc]
  have he : Complex.exp (π * Complex.I * (1 - 2 * m) * ((1 : ℝ) : ℂ)) = -1 := by
    have : (π * Complex.I * (1 - 2 * m) * ((1 : ℝ) : ℂ) : ℂ) =
        π * Complex.I + (-m : ℤ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
    ring
  have hd : ((π : ℂ) * (1 - 2 * m)) ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hm
  rw [he, Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_div_iff hc hd]
  linear_combination (-2 * (π : ℂ) * (1 - 2 * m)) * Complex.I_sq

/-- The Fourier coefficients of the function `exp (π i t)` of the representative `t ∈ [0, 1)`
of the `j`-th coordinate, at the multiples of the `j`-th basis vector: `2 i / (π (1 - 2 m))`. -/
theorem mFourierCoeff_exp_pi_I_lift_single (j : Fin d) (m : ℤ) :
    UnitAddTorus.mFourierCoeff
      (fun q : FlatTorus d => Complex.exp (π * Complex.I * (lift q j : ℝ))) (Pi.single j m) =
      2 * Complex.I / (π * (1 - 2 * m)) := by
  classical
  set F : UnitAddCircle → ℂ := fun x =>
    fourier (-m) x * Complex.exp (π * Complex.I * ((AddCircle.equivIco (1 : ℝ) 0 x : ℝ) : ℂ))
    with hF
  have h1 : ∀ q : FlatTorus d, torusPhase (-(Pi.single j m)) q *
      Complex.exp (π * Complex.I * (lift q j : ℝ)) = F (q j) := by
    intro q
    have h2 : torusPhase (-(Pi.single j m)) q = fourier (-m) (q j) := by
      change ∏ i, fourier ((-(Pi.single j m : Fin d → ℤ)) i) (q i) = _
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [h2]
    rfl
  have hmeas : AEStronglyMeasurable F AddCircle.haarAddCircle := by
    have hcoe : Measurable fun x : UnitAddCircle => ((AddCircle.equivIco (1 : ℝ) 0 x : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp
        (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (T := 1) 0).measurable)
    exact ((fourier (-m)).continuous.measurable.mul
      (Complex.measurable_exp.comp (measurable_const.mul hcoe))).aestronglyMeasurable
  rw [mFourierCoeff_eq_integral_haar]
  simp only [h1]
  have h3 : ∫ q : FlatTorus d, F (q j) ∂haar d = ∫ x, F x ∂AddCircle.haarAddCircle :=
    integral_comp_eval (μ := fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (i := j) hmeas
  rw [h3]
  rw [← map_coe_restrict_Ico] at hmeas ⊢
  rw [integral_map (by fun_prop) hmeas]
  have h4 : ∀ t ∈ Ico (0 : ℝ) 1, F (t : UnitAddCircle) =
      Complex.exp (π * Complex.I * (1 - 2 * m) * t) := by
    intro t ht
    have ht' : t ∈ Ico (0 : ℝ) (0 + 1) := by rwa [zero_add]
    rw [hF]
    simp only
    rw [fourier_coe_apply, AddCircle.equivIco_coe_eq ht', ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ico h4, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_exp_pi_I_mul]

/-- The function `exp (π i t)` of the representative `t ∈ [0, 1)` of a coordinate of the flat
torus is square integrable. -/
theorem memLp_exp_pi_I_lift (j : Fin d) :
    MemLp (fun q : FlatTorus d => Complex.exp (π * Complex.I * (lift q j : ℝ))) 2 (haar d) := by
  have hcoe : Measurable fun q : FlatTorus d => ((lift q j : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco (T := 1) 0).measurable.comp (measurable_pi_apply j)))
  exact MemLp.of_bound
    (Complex.measurable_exp.comp (measurable_const.mul hcoe)).aestronglyMeasurable
    1 (ae_of_all _ fun q => (norm_exp_pi_I_lift j q).le)

/-- **A jump is not of class `L²_1`.**  The function `exp (π i t)` of the representative
`t ∈ [0, 1)` of the `j`-th coordinate of the flat torus, which jumps from `-1` to `1` across the
hypersurface where that coordinate vanishes, is of no Sobolev class `L²_(k + 1)`: its Fourier
coefficients along the `j`-th axis decay only like `1 / m`. -/
theorem not_memFrameL2Sobolev_succ_exp_pi_I_lift (j : Fin d) (k : ℕ) :
    ¬ MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := d)) (k + 1)
      (fun q : FlatTorus d => Complex.exp (π * Complex.I * (lift q j : ℝ))) := by
  classical
  rw [memFrameL2Sobolev_torusFrame_iff_summable]
  rintro ⟨-, hs⟩
  have hinj : Function.Injective fun m : ℕ => (Pi.single j ((m : ℤ) + 1) : Fin d → ℤ) := by
    intro a b hab
    have h := congrFun hab j
    simp only [Pi.single_eq_same] at h
    exact_mod_cast add_right_cancel h
  have ht := (hs.comp_injective hinj).tendsto_atTop_zero
  have hle : ∀ m : ℕ, 1 / π ^ 2 ≤ ((fun n : Fin d → ℤ => (∑ i, (n i : ℝ) ^ 2) ^ (k + 1) *
      ‖UnitAddTorus.mFourierCoeff
        (fun q : FlatTorus d => Complex.exp (π * Complex.I * (lift q j : ℝ))) n‖ ^ 2) ∘
      fun m : ℕ => (Pi.single j ((m : ℤ) + 1) : Fin d → ℤ)) m := by
    intro m
    have hM : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hsum : ∑ i, ((Pi.single j ((m : ℤ) + 1) : Fin d → ℤ) i : ℝ) ^ 2 = ((m : ℝ) + 1) ^ 2 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    have hpow := sum_sq_le_pow_succ (Pi.single j ((m : ℤ) + 1) : Fin d → ℤ) k
    rw [hsum] at hpow
    have hnorm : ‖(2 * Complex.I / (π * (1 - 2 * (((m : ℤ) + 1 : ℤ) : ℂ))) : ℂ)‖ ^ 2 =
        4 / (π ^ 2 * (1 - 2 * ((m : ℝ) + 1)) ^ 2) := by
      have hc : ((1 : ℂ) - 2 * (((m : ℤ) + 1 : ℤ) : ℂ)) = ((1 - 2 * ((m : ℝ) + 1) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hc, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Complex.norm_ofNat, div_pow, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs]
      norm_num
    simp only [Function.comp_apply]
    rw [mFourierCoeff_exp_pi_I_lift_single, hsum, hnorm]
    have hden : 0 < π ^ 2 * (1 - 2 * ((m : ℝ) + 1)) ^ 2 := by
      have : (1 - 2 * ((m : ℝ) + 1)) ≠ 0 := by linarith
      positivity
    calc 1 / π ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * (4 / (π ^ 2 * (1 - 2 * ((m : ℝ) + 1)) ^ 2)) := by
          rw [div_le_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div, mul_div_assoc']
          rw [le_div_iff₀ hden]
          nlinarith [Real.pi_pos, sq_nonneg π]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  exact absurd (ge_of_tendsto' ht hle) (not_le.2 (by positivity))

end FlatTorus

end Manifold
