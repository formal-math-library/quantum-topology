/-
Vortices of the solid torus in the flat coordinates of its end.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ModelAlgebra
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Coordinates
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Profile
import Canon.Lemmas.SeibergWitten.SolidTorus.Vortex

/-!
# Vortices on the end

In the flat coordinates the gauge transformation of phase `-k θ` turns the vortex of degree `k`
into the real spinor `2 √r exp (f / 2)` with the gauge field `-f' du 1`, `f` the end profile,
after the constant `s du 0 + du 1` by which the base gauge fields of the two frames differ.  So
it solves the flat equations and tends to the constant solution exponentially with its first
derivatives.

## Main definitions

* `SeibergWitten.SolidTorus.endSpinor`, `SeibergWitten.SolidTorus.endGauge`: the configuration.

## Main results

* `SeibergWitten.SolidTorus.vortexSpinor_endMap`, `SeibergWitten.SolidTorus.vortexGauge_endMap`:
  it is the gauge transformed vortex.
* `SeibergWitten.SolidTorus.seibergWittenAt_endVortex`: the flat equations.
* `SeibergWitten.SolidTorus.exists_endVortex_decay`: the decay.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Topology Real Quaternion Manifold

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s r : ℝ} {k : ℕ} {v u : ℝ → ℝ}

/-- The spinor of a vortex in the unitary gauge of the end. -/
def endSpinor (r : ℝ) (k : ℕ) (v : ℝ → ℝ) (y : Fin 3 → ℝ) : ℍ[ℝ] :=
  ((2 * √r * exp (endProfile k v (y 2) / 2) : ℝ) : ℍ[ℝ])

/-- The gauge field of a vortex in the unitary gauge of the end. -/
def endGauge (k : ℕ) (u : ℝ → ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, -endProfileDeriv k u (y 2), 0]

/-- **The vortex is the transformed configuration**: its spinor. -/
theorem vortexSpinor_endMap (r : ℝ) (k : ℕ) (v : ℝ → ℝ) (s : ℝ) (y : Fin 3 → ℝ) :
    vortexSpinor r k v (endMap s y) = spinorSMul (Pi.single 0 1)
      (Complex.exp (((-(k * endAngle s y) : ℝ) : ℂ) * Complex.I))⁻¹ (endSpinor r k v y) := by
  refine spinorSMul_exp_eq _ (by simp [endSpinor]) (by simp [vortexSpinor]) ?_
  have hd : discCoord (endMap s y) =
      (exp (y 2) : ℂ) * Complex.exp (((-endAngle s y : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp [discCoord, endMap, Complex.exp_re, Complex.exp_im, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re]
  have hval : alphaComplex (vortexSpinor r k v (endMap s y)) =
      ((2 * √r * exp (v (exp (2 * y 2)) / 2) : ℝ) : ℂ) * discCoord (endMap s y) ^ k := by
    apply Complex.ext <;> simp [alphaComplex, vortexSpinor, coreDistSq_endMap]
  have hexp : exp (endProfile k v (y 2) / 2) = exp (v (exp (2 * y 2)) / 2) * exp (y 2) ^ k := by
    rw [endProfile, ← exp_nat_mul, ← exp_add]
    ring_nf
  have hend : alphaComplex (endSpinor r k v y) =
      ((2 * √r * exp (endProfile k v (y 2) / 2) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [alphaComplex, endSpinor, -Complex.ofReal_mul, -Complex.ofReal_exp]
  rw [hval, hend, hd, hexp, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- Near a point of the end the inverse scale is the distance from the core. -/
theorem scaleDeriv_endMap {A : ℝ} (hA : ∀ σ, A ≤ σ → q σ = σ⁻¹) {y : Fin 3 → ℝ}
    (hy : A < exp (2 * y 2)) (i : Fin 3) :
    scaleDeriv q i (endMap s y) = (if i = 0 then 0 else endMap s y i) * exp (-y 2) := by
  have h1 : radialScale q =ᶠ[𝓝 (exp (2 * y 2))] fun σ => √σ := by
    filter_upwards [Ioi_mem_nhds hy] with σ hσ
    rw [radialScale, hA σ (le_of_lt hσ), sqrt_inv, inv_inv]
  have h2 : √(exp (2 * y 2)) = exp (y 2) := by
    rw [two_mul, exp_add, sqrt_mul_self (exp_pos _).le]
  rw [scaleDeriv, coreDistSq_endMap, h1.deriv_eq,
    (hasDerivAt_sqrt (exp_pos _).ne').deriv, h2, exp_neg]
  ring

/-- **The vortex is the transformed configuration**: its gauge field on the coordinate fields. -/
theorem vortexGauge_endMap {A : ℝ} (hA : ∀ σ, A ≤ σ → q σ = σ⁻¹) {y : Fin 3 → ℝ}
    (hy : A < exp (2 * y 2)) (i : Fin 3) :
    ∑ l, endRotation s y i l * vortexGauge q s k u (endMap s y) l =
      endGauge k u y i + ![s, 1, 0] i +
        2 * fderiv ℝ (fun z => -(k * endAngle s z)) y (Pi.single i 1) := by
  have hscale : scale q (endMap s y) = exp (y 2) := by
    rw [scale, radialScale, coreDistSq_endMap, hA _ hy.le, sqrt_inv, inv_inv, two_mul, exp_add,
      sqrt_mul_self (exp_pos _).le]
  have hθ : HasFDerivAt (fun z => -(k * endAngle s z))
      (-((k : ℝ) • -(ContinuousLinearMap.proj 1 + s • ContinuousLinearMap.proj 0 :
        (Fin 3 → ℝ) →L[ℝ] ℝ))) y :=
    (((hasFDerivAt_apply 1 y).add ((hasFDerivAt_apply 0 y).const_mul s)).neg.const_mul
      (k : ℝ)).neg
  have he : exp (y 2) * exp (-y 2) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h2 : exp (2 * y 2) = exp (y 2) * exp (y 2) := by rw [two_mul, exp_add]
  have hsc := sin_sq_add_cos_sq (endAngle s y)
  simp only [vortexGauge, spinScalar, Pi.add_apply, scaleDeriv_endMap hA hy, hscale,
    coreDistSq_endMap, hθ.fderiv]
  fin_cases i <;>
    simp [endRotation, endMap, endGauge, endProfileDeriv, Fin.sum_univ_three, h2]
  · ring
  · linear_combination (sin (endAngle s y) ^ 2 + cos (endAngle s y) ^ 2) * he +
      (1 - 2 * exp (y 2) * exp (y 2) * u (exp (y 2) * exp (y 2))) * hsc
  · ring

/-- The derivative of the spinor on the end. -/
theorem hasFDerivAt_endSpinor (h : IsRadialVortex q k v fun σ => σ * u σ) (r : ℝ)
    (y : Fin 3 → ℝ) :
    HasFDerivAt (endSpinor r k v) ((endProfileDeriv k u (y 2) / 2) •
      (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (endSpinor r k v y)) y := by
  have h0 := ((h.hasDerivAt_endProfile (y 2)).div_const 2).exp.const_mul (2 * √r)
  have h1 := h0.comp_hasFDerivAt y (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 y)
  have h2 : HasFDerivAt (fun z : Fin 3 → ℝ =>
      (2 * √r * exp (endProfile k v (z 2) / 2)) • (1 : ℍ[ℝ])) _ y := h1.smul_const (1 : ℍ[ℝ])
  refine (h2.congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_fderiv ?_
  · ext <;> simp [endSpinor]
  · refine ContinuousLinearMap.ext fun w => ?_
    ext <;> simp [endSpinor]
    ring

/-- The derivative of the gauge field on the end. -/
theorem hasFDerivAt_endGauge (h : IsRadialVortex q k v fun σ => σ * u σ) {r : ℝ}
    {y : Fin 3 → ℝ} (hq : q (exp (2 * y 2)) = r / 4 / exp (2 * y 2)) :
    HasFDerivAt (endGauge k u) ((r * (exp (endProfile k v (y 2)) - 1)) •
      (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight ![0, -1, 0]) y := by
  have h1 := ((h.hasDerivAt_endProfileDeriv hq).neg).comp_hasFDerivAt y
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 y)
  have h2 : HasFDerivAt (fun z : Fin 3 → ℝ => (-endProfileDeriv k u (z 2)) •
      (![0, 1, 0] : Fin 3 → ℝ)) _ y := h1.smul_const _
  refine (h2.congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_fderiv ?_
  · funext j
    fin_cases j <;> simp [endGauge]
  · refine ContinuousLinearMap.ext fun w => funext fun j => ?_
    fin_cases j <;> simp

/-- **The flat equations** of the vortex on the end. -/
theorem seibergWittenAt_endVortex (h : IsRadialVortex q k v fun σ => σ * u σ) (hr : 0 ≤ r)
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ} {y : Fin 3 → ℝ}
    (hη : ∀ i, η y ![stdFrame (i + 1) y, stdFrame (i + 2) y] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) i)
    (hq : q (exp (2 * y 2)) = r / 4 / exp (2 * y 2)) :
    seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η y
      ((endSpinor r k v y, endGauge k u y), fun i =>
        (fderiv ℝ (endSpinor r k v) y (Pi.single i 1),
          fderiv ℝ (endGauge k u) y (Pi.single i 1))) = 0 := by
  have he : exp (endProfile k v (y 2) / 2) ^ 2 = exp (endProfile k v (y 2)) := by
    rw [sq, ← exp_add, add_halves]
  rw [(hasFDerivAt_endSpinor h r y).fderiv, (hasFDerivAt_endGauge h hq).fderiv]
  refine (Cylinder.seibergWittenAt_flat_eq_zero_iff y hη _ _ _ _).2
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [Cylinder.covDeriv, endSpinor, endGauge]
  · ring
  · rw [mul_pow, mul_pow, sq_sqrt hr, he]
    ring

/-- **The decay**: on the end the vortex tends to the constant solution exponentially with its
first derivatives. -/
theorem exists_endVortex_decay (h : IsRadialVortex q k v fun σ => σ * u σ) (hr : 0 < r) {A : ℝ}
    (hq : ∀ σ, A ≤ σ → q σ = r / 4 / σ) (hle : ∀ σ, 0 ≤ σ → σ ^ k * exp (v σ) ≤ 1) :
    ∃ μ > 0, ∃ C, ∀ y : Fin 3 → ℝ, A ≤ 2 * y 2 →
      ‖endSpinor r k v y - ((2 * √r : ℝ) : ℍ[ℝ])‖ ≤ C * exp (-(μ * y 2)) ∧
      ‖endGauge k u y‖ ≤ C * exp (-(μ * y 2)) ∧
      ∀ i, ‖fderiv ℝ (endSpinor r k v) y (Pi.single i 1)‖ ≤ C * exp (-(μ * y 2)) ∧
        ‖fderiv ℝ (endGauge k u) y (Pi.single i 1)‖ ≤ C * exp (-(μ * y 2)) := by
  obtain ⟨μ, hμ, C, hC⟩ := h.exists_endProfile_decay hr hq hle
  refine ⟨μ, hμ, (√r + 1) * C, fun y hy => ?_⟩
  obtain ⟨hf, hd, hdd⟩ := hC _ hy
  have hy' : A ≤ exp (2 * y 2) := by linarith [add_one_le_exp (2 * y 2)]
  set B := C * exp (-(μ * y 2))
  have hB : 0 ≤ B := (abs_nonneg _).trans hf
  rw [mul_assoc]
  have hnp : endProfile k v (y 2) ≤ 0 := exp_le_one_iff.1 (by
    rw [exp_endProfile]
    exact hle _ (exp_pos _).le)
  have hone : B ≤ (√r + 1) * B := le_mul_of_one_le_left hB (by linarith [sqrt_nonneg r])
  have hsmall : ∀ b, |b| ≤ B → √r * |b| ≤ (√r + 1) * B := fun b hb =>
    mul_le_mul (by linarith) hb (abs_nonneg b) (by positivity)
  refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [endSpinor, ← Quaternion.coe_sub, Quaternion.norm_coe, Real.norm_eq_abs,
      show ∀ a : ℝ, 2 * √r * exp (a / 2) - 2 * √r = 2 * √r * (exp (a / 2) - 1) from
        fun a => by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √r),
      abs_of_nonpos (by linarith [exp_le_one_iff.2 (show endProfile k v (y 2) / 2 ≤ 0 by linarith)])]
    refine le_trans ?_ (hsmall _ hf)
    rw [abs_of_nonpos hnp]
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (endProfile k v (y 2) / 2))
      (mul_nonneg zero_le_two (sqrt_nonneg r))
    linarith
  · refine le_trans ((pi_norm_le_iff_of_nonneg hB).2 fun j => ?_) hone
    fin_cases j <;> simp [endGauge, Real.norm_eq_abs] <;> first | exact hB | exact hd
  · rw [(hasFDerivAt_endSpinor h r y).fderiv]
    have hi : ‖(Pi.single i 1 : Fin 3 → ℝ) 2‖ ≤ 1 := by fin_cases i <;> simp
    have hs : ‖endSpinor r k v y‖ ≤ 2 * √r := by
      rw [endSpinor, Quaternion.norm_coe, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 2 * √r * exp (endProfile k v (y 2) / 2))]
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by linarith))
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, norm_smul]
    refine le_trans ?_ (hsmall _ hd)
    calc ‖endProfileDeriv k u (y 2) / 2‖ * (‖(Pi.single i 1 : Fin 3 → ℝ) 2‖ *
          ‖endSpinor r k v y‖) ≤ (|endProfileDeriv k u (y 2)| / 2) * (1 * (2 * √r)) := by
          rw [norm_div, Real.norm_two, Real.norm_eq_abs]
          gcongr
      _ = _ := by ring
  · rw [(hasFDerivAt_endGauge h (hq _ hy')).fderiv]
    have hi : ‖(Pi.single i 1 : Fin 3 → ℝ) 2 • (![0, -1, 0] : Fin 3 → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by fin_cases i <;> fin_cases j <;> simp
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, norm_smul (r * (exp (endProfile k v (y 2)) - 1))]
    exact ((mul_le_of_le_one_right (norm_nonneg _) hi).trans hdd).trans hone

end SeibergWitten.SolidTorus

end
