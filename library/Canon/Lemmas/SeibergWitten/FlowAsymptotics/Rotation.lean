/-
Rotations about a field of imaginary units, and the derivative they turn into the plain one.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Rotations about a field of imaginary units

For a field `n` of imaginary unit quaternions on a framed manifold and a one-form `a` the functions
with values in the quaternions have the derivative `∂ₖ σ - aₖ σ n`.  Where `a` is close to `dθ`, the
functions `v (cos θ + sin θ n)` with constant `v` are nearly parallel for it.

## Main definitions

* `SeibergWitten.FlowAsymptotics.rotation`: the quaternion `cos t + sin t n`.
* `SeibergWitten.FlowAsymptotics.twistedDeriv`: the derivative.
-/

open scoped Manifold ContDiff Quaternion
open Manifold

noncomputable section

namespace SeibergWitten.FlowAsymptotics

/-- The quaternion `cos t + sin t n`. -/
def rotation (n : ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] := Real.cos t • 1 + Real.sin t • n

section Quaternion

variable {n : ℍ[ℝ]} (hn : n * n = -1)

include hn

/-- A square root of `-1` has norm one. -/
theorem norm_eq_one_of_mul_self : ‖n‖ = 1 := by
  have h : ‖n‖ * ‖n‖ = 1 := by rw [← norm_mul, hn, norm_neg, norm_one]
  nlinarith [norm_nonneg n]

/-- A square root of `-1` has no real part. -/
theorem re_eq_zero_of_mul_self : n.re = 0 := by
  rw [← Quaternion.sq_eq_neg_normSq, sq, hn, Quaternion.normSq_eq_norm_mul_self,
    norm_eq_one_of_mul_self hn]
  simp

/-- Rotations by opposite angles are inverse. -/
theorem rotation_mul_rotation_neg (t : ℝ) : rotation n t * rotation n (-t) = 1 := by
  have h := Real.cos_sq_add_sin_sq t
  simp only [rotation, Real.cos_neg, Real.sin_neg, add_mul, mul_add, smul_mul_smul_comm, hn,
    mul_one, one_mul]
  have h1 : (Real.sin t * -Real.sin t) • (-1 : ℍ[ℝ]) = (Real.sin t ^ 2) • 1 := by
    rw [smul_neg, ← neg_smul]
    congr 1
    ring
  rw [h1, add_add_add_comm, ← sub_eq_zero]
  have h2 : (1 : ℍ[ℝ]) = (Real.cos t ^ 2 + Real.sin t ^ 2) • 1 := by rw [h, one_smul]
  conv_lhs => enter [2]; rw [h2]
  module

/-- Rotations are unit quaternions. -/
theorem norm_rotation (t : ℝ) : ‖rotation n t‖ = 1 := by
  have h : Quaternion.normSq (rotation n t) = 1 := by
    have h1 := Real.cos_sq_add_sin_sq t
    have h2 : n.imI ^ 2 + n.imJ ^ 2 + n.imK ^ 2 = 1 := by
      have := Quaternion.normSq_eq_norm_mul_self n
      rw [norm_eq_one_of_mul_self hn, Quaternion.normSq_def', re_eq_zero_of_mul_self hn] at this
      linarith
    rw [Quaternion.normSq_def']
    simp only [rotation, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_one,
      Quaternion.imI_add, Quaternion.imI_smul, Quaternion.imI_one, Quaternion.imJ_add,
      Quaternion.imJ_smul, Quaternion.imJ_one, Quaternion.imK_add, Quaternion.imK_smul,
      Quaternion.imK_one, re_eq_zero_of_mul_self hn, smul_eq_mul]
    linear_combination h1 + Real.sin t ^ 2 * h2
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (rotation n t)]

omit hn in
/-- Rotations about `n` commute with `n`. -/
theorem mul_rotation (t : ℝ) : n * rotation n t = rotation n t * n := by
  simp [rotation, mul_add, add_mul]

end Quaternion

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

variable (e) in
/-- The derivative `∂ₖ σ - aₖ σ n` of a quaternion valued function. -/
def twistedDeriv (n : Y → ℍ[ℝ]) (a : Fin 3 → Y → ℝ) (k : Fin 3) (σ : Y → ℍ[ℝ]) (y : Y) : ℍ[ℝ] :=
  frameDeriv e k σ y - a k y • (σ y * n y)

/-- The chain rule along a field of a frame. -/
theorem frameDeriv_comp_real {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : Fin 3) {h : ℝ → V} {h' : V} {θ : Y → ℝ} {y : Y} (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ) θ y)
    (hh : HasDerivAt h h' (θ y)) :
    frameDeriv e k (fun z => h (θ z)) y = frameDeriv e k θ y • h' := by
  simp only [frameDeriv]
  rw [show (fun z => h (θ z)) = h ∘ θ from rfl,
    (hh.hasFDerivAt.hasMFDerivAt.comp y hθ.hasMFDerivAt).mfderiv]
  rfl

variable {n σ : Y → ℍ[ℝ]} {θ φ : Y → ℝ} {y : Y}

/-- Rotations by smooth angles are smooth. -/
theorem contMDiff_rotation (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => rotation (n z) (θ z) :=
  ((Real.contDiff_cos.comp_contMDiff hθ).smul contMDiff_const).add
    ((Real.contDiff_sin.comp_contMDiff hθ).smul hn)

/-- The derivatives of a rotation. -/
theorem frameDeriv_rotation (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn1 : ∀ y, n y * n y = -1)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ) (k : Fin 3) :
    frameDeriv e k (fun z => rotation (n z) (θ z)) y =
      frameDeriv e k θ y • (rotation (n y) (θ y) * n y) + Real.sin (θ y) • frameDeriv e k n y := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hθd := (hθ y).mdifferentiableAt h0
  have hc := ((Real.contDiff_cos.comp_contMDiff hθ) y).mdifferentiableAt h0
  have hs := ((Real.contDiff_sin.comp_contMDiff hθ) y).mdifferentiableAt h0
  have h1 : frameDeriv e k (fun z => Real.cos (θ z) • (1 : ℍ[ℝ])) y =
      frameDeriv e k θ y • (-Real.sin (θ y) • (1 : ℍ[ℝ])) :=
    frameDeriv_comp_real k (h := fun t => Real.cos t • (1 : ℍ[ℝ])) hθd
      ((Real.hasDerivAt_cos _).smul_const _)
  have h2 : frameDeriv e k (fun z => Real.sin (θ z) • n z) y =
      (frameDeriv e k θ y * Real.cos (θ y)) • n y + Real.sin (θ y) • frameDeriv e k n y := by
    refine (frameDeriv_fun_bilin (e := e) (i := k) (ContinuousLinearMap.lsmul ℝ ℝ) hs
      ((hn y).mdifferentiableAt h0)).trans ?_
    have h3 : frameDeriv e k (fun z => Real.sin (θ z)) y =
        frameDeriv e k θ y • Real.cos (θ y) :=
      frameDeriv_comp_real k hθd (Real.hasDerivAt_sin _)
    exact congrArg (fun c : ℝ => c • n y + Real.sin (θ y) • frameDeriv e k n y) h3
  refine (frameDeriv_fun_add e k (hc.smul mdifferentiableAt_const) (hs.smul
    ((hn y).mdifferentiableAt h0))).trans ((congrArg₂ (· + ·) h1 h2).trans ?_)
  rw [rotation, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hn1]
  module

/-- **The derivatives of a function turned back by the angle** `θ`: they are small where the
function is nearly parallel and `a` is close to `dθ`. -/
theorem norm_frameDeriv_mul_rotation_neg_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n)
    (hn1 : ∀ y, n y * n y = -1) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ)
    (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ) (a : Fin 3 → Y → ℝ) (k : Fin 3) :
    ‖frameDeriv e k (fun z => σ z * rotation (n z) (-θ z)) y‖ ≤
      ‖twistedDeriv e n a k σ y‖ +
        ‖σ y‖ * (|a k y - frameDeriv e k θ y| + ‖frameDeriv e k n y‖) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hθ' : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun z => -θ z := hθ.neg
  have hd : frameDeriv e k (fun z => -θ z) y = -frameDeriv e k θ y :=
    frameDeriv_clm_apply e k (-ContinuousLinearMap.id ℝ ℝ) ((hθ y).mdifferentiableAt h0)
  have h1 : frameDeriv e k (fun z => σ z * rotation (n z) (-θ z)) y =
      twistedDeriv e n a k σ y * rotation (n y) (-θ y) +
        ((a k y - frameDeriv e k θ y) • (σ y * (rotation (n y) (-θ y) * n y)) +
          Real.sin (-θ y) • (σ y * frameDeriv e k n y)) := by
    rw [frameDeriv_fun_mul e k ((hσ y).mdifferentiableAt h0)
      ((contMDiff_rotation hn hθ' y).mdifferentiableAt h0), frameDeriv_rotation hn hn1 hθ' k, hd,
      twistedDeriv, sub_mul, smul_mul_assoc, mul_assoc, mul_rotation, mul_add, mul_smul_comm,
      mul_smul_comm]
    module
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
  · rw [norm_mul, norm_rotation (hn1 y), mul_one]
  · rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_mul, norm_rotation (hn1 y),
      norm_eq_one_of_mul_self (hn1 y), mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_add, mul_comm |_|]
    refine add_le_add le_rfl ?_
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)

/-- **Cut-off rotations are nearly parallel** where `a` is close to `dθ`. -/
theorem norm_twistedDeriv_smul_mul_rotation_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n)
    (hn1 : ∀ y, n y * n y = -1) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ)
    (v : ℍ[ℝ]) (a : Fin 3 → Y → ℝ) (k : Fin 3) :
    ‖twistedDeriv e n a k (fun z => φ z • (v * rotation (n z) (θ z))) y‖ ≤
      ‖v‖ * (|frameDeriv e k φ y| +
        |φ y| * (|a k y - frameDeriv e k θ y| + ‖frameDeriv e k n y‖)) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hr := contMDiff_rotation hn hθ
  have h1 : twistedDeriv e n a k (fun z => φ z • (v * rotation (n z) (θ z))) y =
      frameDeriv e k φ y • (v * rotation (n y) (θ y)) +
        φ y • ((frameDeriv e k θ y - a k y) • (v * (rotation (n y) (θ y) * n y)) +
          Real.sin (θ y) • (v * frameDeriv e k n y)) := by
    have h2 : frameDeriv e k (fun z => v * rotation (n z) (θ z)) y =
        v * frameDeriv e k (fun z => rotation (n z) (θ z)) y :=
      frameDeriv_clm_apply e k (ContinuousLinearMap.mul ℝ ℍ[ℝ] v) ((hr y).mdifferentiableAt h0)
    have h3 : frameDeriv e k (fun z => φ z • (v * rotation (n z) (θ z))) y =
        frameDeriv e k φ y • (v * rotation (n y) (θ y)) +
          φ y • frameDeriv e k (fun z => v * rotation (n z) (θ z)) y :=
      frameDeriv_fun_bilin e k (ContinuousLinearMap.lsmul ℝ ℝ) ((hφ y).mdifferentiableAt h0)
        (((ContinuousLinearMap.mul ℝ ℍ[ℝ] v).contDiff.comp_contMDiff hr y).mdifferentiableAt h0)
    rw [twistedDeriv, h3, h2, frameDeriv_rotation hn hn1 hθ k, smul_mul_assoc, mul_assoc, mul_add,
      mul_smul_comm, mul_smul_comm]
    module
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [mul_add, norm_smul, norm_mul, norm_rotation (hn1 y), mul_one, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_comm |frameDeriv e k φ y|, mul_left_comm ‖v‖]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _))
  rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_mul, norm_rotation (hn1 y),
    norm_eq_one_of_mul_self (hn1 y), mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_add, mul_comm |_|, abs_sub_comm]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _))

end SeibergWitten.FlowAsymptotics
