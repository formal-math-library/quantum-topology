/-
The functions of the radius in the variation of a vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FormDerivative

/-!
# The factors in the variation of a vortex

If the centre of a vortex moves, then its connection and its spinor change by functions of the
radius `r` that decay exponentially. Their derivatives follow from the vortex equations.

## Main results

* `SeibergWitten.VortexSurface.massFactor`, `SeibergWitten.VortexSurface.moveFactor`,
  `SeibergWitten.VortexSurface.turnFactor`: the functions.
* `SeibergWitten.VortexSurface.pathGradient_radial`: the gradient of a function of the radius.
* `SeibergWitten.VortexSurface.isBigO_massFactor`, `SeibergWitten.VortexSurface.isBigO_moveFactor`,
  `SeibergWitten.VortexSurface.isBigO_turnFactor`: their decay.
-/

open Asymptotics Manifold SeibergWitten.VortexLine
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The mass of a vortex at the distance `r` of its centre. -/
def massFactor (g : ℂ → ℝ) (r : ℝ) : ℝ := 1 - (r * Real.exp (g r)) ^ 2

/-- The change of the spinor of a vortex at the distance `r` of its centre, if the centre moves. -/
def moveFactor (g : ℂ → ℝ) (r : ℝ) : ℝ := Real.exp (g r) * (1 + r ^ 2 * slope g r)

/-- The change of the small component of the spinor of a vortex, if the centre moves. -/
def turnFactor (g : ℂ → ℝ) (r : ℝ) : ℝ := slope g r * (Real.exp (-g r) * massFactor g r)

section Derivatives

variable {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) {r : ℝ} (hr : 0 < r)

include hg hr

/-- The derivative of the profile. -/
theorem hasDerivAt_profile : HasDerivAt (fun r : ℝ => g r) (r * slope g r) r := by
  have h1 : DifferentiableAt ℝ (fun r : ℝ => g r) r :=
    (hg.contDiff.comp Complex.ofRealCLM.contDiff).differentiable (by simp) r
  rw [slope, mul_div_cancel₀ _ hr.ne']
  exact h1.hasDerivAt

/-- The derivative of the mass. -/
theorem hasDerivAt_massFactor :
    HasDerivAt (massFactor g) (-(2 * r * Real.exp (g r) * moveFactor g r)) r := by
  refine ((((hasDerivAt_id r).mul (hasDerivAt_profile hg hr).exp).pow 2).const_sub 1).congr_deriv ?_
  simp only [moveFactor, id, Pi.mul_apply]
  ring

/-- The derivative of the change of the spinor. -/
theorem hasDerivAt_moveFactor : HasDerivAt (moveFactor g)
    (r * (slope g r * moveFactor g r - κ * massFactor g r * Real.exp (g r))) r := by
  refine ((hasDerivAt_profile hg hr).exp.mul (((hasDerivAt_pow 2 r).mul
    (hasDerivAt_slope hg hr)).const_add 1)).congr_deriv ?_
  rw [← massFactor]
  simp only [moveFactor, Pi.mul_apply]
  field_simp
  ring

/-- The derivative of the change of the small component. -/
theorem hasDerivAt_turnFactor : HasDerivAt (turnFactor g)
    ((-(κ * massFactor g r ^ 2 * Real.exp (-g r)) - 2 * turnFactor g r -
      r ^ 2 * slope g r * turnFactor g r - 2 * r ^ 2 * slope g r * moveFactor g r) / r) r := by
  refine ((hasDerivAt_slope hg hr).mul ((hasDerivAt_profile hg hr).neg.exp.mul
    (hasDerivAt_massFactor hg hr))).congr_deriv ?_
  have h1 : Real.exp (-g r) * Real.exp (g r) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← massFactor]
  simp only [turnFactor, Pi.neg_apply, Pi.mul_apply]
  field_simp
  linear_combination (-(2 * slope g r * r ^ 2 * moveFactor g r)) * h1

end Derivatives

/-- The gradient of a function of the radius. -/
theorem pathGradient_radial {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {σ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
    (hσ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2) (t, y))
    (h0 : σ t y ≠ 0) {ρ : ℝ} {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (ρ * ‖σ t y‖)) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => f (ρ * ‖σ p.1 p.2‖)) (t, y) ∧
      pathGradient e (fun s z => f (ρ * ‖σ s z‖)) t y =
        (ρ * f' / (2 * ‖σ t y‖)) • pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2)
      (t, y) := (hasStrictFDerivAt_norm_sq _).hasFDerivAt.differentiableAt.mdifferentiableAt.comp
    (t, y) hσ
  have h2 : HasDerivAt (fun x => f (ρ * √x)) (f' * (ρ * (1 / (2 * √(‖σ t y‖ ^ 2)))))
      (‖σ t y‖ ^ 2) := by
    refine HasDerivAt.comp _ ?_
      ((Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.2 h0) 2).ne').const_mul ρ)
    rwa [Real.sqrt_sq (norm_nonneg _)]
  have h3 (s : ℝ) (z : Y) : f (ρ * ‖σ s z‖) = f (ρ * √(‖σ s z‖ ^ 2)) := by
    rw [Real.sqrt_sq (norm_nonneg _)]
  simp only [h3]
  refine ⟨DifferentiableAt.comp_mdifferentiableAt (f := fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2)
    (x := (t, y)) h2.differentiableAt h1, pathGradient_eq_smul fun w => ?_⟩
  rw [pathDeriv_comp (f := fun s z => ‖σ s z‖ ^ 2) (g := fun x => f (ρ * √x)) h1
    h2.differentiableAt, fderiv_eq_smul_deriv, h2.deriv, Real.sqrt_sq (norm_nonneg _), smul_eq_mul]
  ring

section Sizes

/-- The decay of the variations of a vortex at the distance `r` of its centre. -/
def vortexDecay (δ r : ℝ) : ℝ := Real.exp (-(δ * r)) / (1 + r)

variable {g : ℂ → ℝ} {C δ : ℝ} (hC : HasRadialBounds g C δ) {ι : Type*} {l : Filter ι} {r : ι → ℝ}
  (hr : ∀ i, 0 ≤ r i)

include hr

private theorem isBigO_vortexDecay {a : ℝ → ℝ} {M : ℝ}
    (h : ∀ s, 0 ≤ s → (1 + s) * |a s| ≤ M * Real.exp (-(δ * s))) :
    (fun i => a (r i)) =O[l] fun i => vortexDecay δ (r i) := by
  refine isBigO_of_le' l (c := M) fun i => ?_
  have h1 := hr i
  have h2 : 0 ≤ vortexDecay δ (r i) := by
    rw [vortexDecay]
    positivity
  rw [Real.norm_of_nonneg h2, vortexDecay, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  exact h _ h1

include hC

/-- The mass decays exponentially. -/
theorem isBigO_massFactor : (fun i => massFactor g (r i)) =O[l] (fun i => vortexDecay δ (r i)) ∧
    (fun i => r i * massFactor g (r i)) =O[l] fun i => vortexDecay δ (r i) := by
  have h1 (s : ℝ) (hs : 0 ≤ s) : (1 + s) ^ 2 * |massFactor g s| ≤ C * Real.exp (-(δ * s)) := by
    have h2 := hC.one_sub_nonneg s hs
    refine le_trans ?_ (hC.mul_one_sub_le s hs)
    rw [massFactor, abs_of_nonneg h2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) h2
  refine ⟨isBigO_vortexDecay hr fun s hs => le_trans ?_ (h1 s hs),
    isBigO_vortexDecay (a := fun s => s * massFactor g s) hr fun s hs => le_trans ?_ (h1 s hs)⟩
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg hs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)

/-- The change of the spinor decays exponentially. -/
theorem isBigO_moveFactor : (fun i => moveFactor g (r i)) =O[l] (fun i => vortexDecay δ (r i)) ∧
    (fun i => r i * moveFactor g (r i)) =O[l] fun i => vortexDecay δ (r i) := by
  have h1 (s : ℝ) (hs : 0 ≤ s) : (1 + s) ^ 2 * |moveFactor g s| ≤ C ^ 2 * Real.exp (-(δ * s)) := by
    have h2 := hC.mul_one_add_le s hs
    have h3 := hC.exp_le hs
    calc (1 + s) ^ 2 * |moveFactor g s|
      _ ≤ (1 + s) ^ 4 * |moveFactor g s| := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (by norm_num)) (abs_nonneg _)
      _ = Real.exp (g s) * ((1 + s) ^ 4 * |1 + s ^ 2 * slope g s|) := by
        rw [moveFactor, abs_mul, abs_of_pos (Real.exp_pos _)]
        ring
      _ ≤ C * (C * Real.exp (-(δ * s))) := mul_le_mul h3 h2 (by positivity) hC.nonneg
      _ = _ := by ring
  refine ⟨isBigO_vortexDecay hr fun s hs => le_trans ?_ (h1 s hs),
    isBigO_vortexDecay (a := fun s => s * moveFactor g s) hr fun s hs => le_trans ?_ (h1 s hs)⟩
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg hs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)

/-- The change of the small component decays exponentially. -/
theorem isBigO_turnFactor :
    (fun i => turnFactor g (r i)) =O[l] fun i => vortexDecay δ (r i) := by
  refine isBigO_vortexDecay (M := C ^ 3) hr fun s hs => ?_
  have h2 := hC.mul_one_sub_le s hs
  have h3 := hC.mul_slope_le s hs
  have h4 := hC.exp_neg_le s hs
  have h5 := hC.one_sub_nonneg s hs
  have hC0 := hC.nonneg
  calc (1 + s) * |turnFactor g s|
    _ = (1 + s) * |slope g s| * (Real.exp (-g s) * (1 - (s * Real.exp (g s)) ^ 2)) := by
      rw [turnFactor, massFactor, abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h5)]
      ring
    _ ≤ (1 + s) * |slope g s| * (C * (1 + s) * (1 - (s * Real.exp (g s)) ^ 2)) := by gcongr
    _ = C * ((1 + s) ^ 2 * |slope g s|) * (1 - (s * Real.exp (g s)) ^ 2) := by ring
    _ ≤ C * C * ((1 + s) ^ 4 * (1 - (s * Real.exp (g s)) ^ 2)) := by
      gcongr
      exact le_mul_of_one_le_left h5 (one_le_pow₀ (by linarith))
    _ ≤ C * C * (C * Real.exp (-(δ * s))) := by gcongr
    _ = _ := by ring

/-- Bounded functions of the radius. -/
theorem isBigO_radius : (fun i => r i * Real.exp (g (r i))) =O[l] (fun _ => (1 : ℝ)) ∧
    (fun i => r i ^ 2 * slope g (r i)) =O[l] (fun _ => (1 : ℝ)) ∧
    (fun i => massFactor g (r i) * Real.exp (-g (r i))) =O[l] fun _ => (1 : ℝ) := by
  refine ⟨isBigO_of_le' l (c := C) fun i => ?_, isBigO_of_le' l (c := C) fun i => ?_,
    isBigO_of_le' l (c := C ^ 2) fun i => ?_⟩
  all_goals rw [norm_one, mul_one, Real.norm_eq_abs]
  · rw [abs_of_nonneg (mul_nonneg (hr i) (Real.exp_pos _).le)]
    exact hC.radius_mul_exp_le (hr i)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact hC.sq_mul_slope_le (hr i)
  · rw [massFactor, abs_of_nonneg (hC.one_sub_mul_exp_neg_nonneg (hr i))]
    exact hC.one_sub_mul_exp_neg_le_const (hr i)

end Sizes

end SeibergWitten.VortexSurface
