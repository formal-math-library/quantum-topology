/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.SmoothingStrip

/-!
# The plan of the strip of a smoothing, and pieces of strands

A strand of a picture in the cube is put together from reparametrised pieces of a few explicit
strips.  Whether the plan of its core runs against an axis, and whether the band is seen from
above, are read off piece by piece:

* `Skein.KCF.deriv_core_of_eventuallyEq`: if a strand is, near a point of its core, the strip `P`
  run through with the speed `α`, then the velocity of its core is `α` times that of `P`;
* `Skein.KCF.deriv_smoothingStrip_core`, `Skein.KCF.fderiv_smoothingStrip_transverse`: the
  velocity of the core and the transverse derivative of the strip
  `Skein.KauffmanSphere.smoothingStrip v v'` of a smoothing;
* `Skein.KCF.smoothingStrip_plan_det`, `Skein.KCF.smoothingStrip_plan_det_pos`: the plan
  determinant of the two is `(1 + turnStep' / 4) / 4`, so the band turns its corner seen from
  above;
* `Skein.KCF.smoothingStrip_vel_exit`, `Skein.KCF.smoothingStrip_vel_entry`: the core never
  runs against the direction in which it leaves the box, nor against the direction in which it
  enters it.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### Pieces of a strand -/

/-- The velocity of the core of a strand which is, near a point of its core, the strip `P` run
through with the speed `α`. -/
theorem deriv_core_of_eventuallyEq {σ P : ℝ × ℝ → E3} {α β ε t : ℝ} (hP : ContDiff ℝ ∞ P)
    (h : σ =ᶠ[𝓝 (t, 0)] fun q => P (α * q.1 + β, ε * q.2)) (k : Fin 3) :
    deriv (fun τ => σ (τ, 0) k) t = α * deriv (fun τ => P (τ, 0) k) (α * t + β) := by
  have hc : Filter.Tendsto (fun τ : ℝ => (τ, (0 : ℝ))) (𝓝 t) (𝓝 (t, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have h1 : (fun τ => σ (τ, 0) k) =ᶠ[𝓝 t] fun τ => P (α * τ + β, 0) k := by
    filter_upwards [hc.eventually h] with τ hτ
    simp only [hτ, mul_zero]
  rw [h1.deriv_eq]
  have hg : Differentiable ℝ fun τ : ℝ => P (τ, 0) k := by
    have h2 : ContDiff ℝ ∞ fun τ : ℝ => P (τ, 0) :=
      hP.comp (contDiff_id.prodMk contDiff_const)
    exact (contDiff_euclidean.1 h2 k).differentiable (by simp)
  have h3 : HasDerivAt (fun τ : ℝ => α * τ + β) α t := by
    simpa using ((hasDerivAt_id t).const_mul α).add_const β
  have h4 := (hg (α * t + β)).hasDerivAt.comp t h3
  rw [show (fun τ => P (α * τ + β, 0) k) = (fun τ : ℝ => P (τ, 0) k) ∘ fun τ : ℝ => α * τ + β
    from rfl, h4.deriv, mul_comm]

/-! ### The strip of a smoothing -/

/-- The turning function is differentiable, with a derivative which is nowhere negative. -/
theorem hasDerivAt_turnStep (T : ℝ) : HasDerivAt turnStep (deriv turnStep T) T ∧
    0 ≤ deriv turnStep T := by
  have h1 : ContDiff ℝ ∞ turnStep := by
    unfold turnStep
    exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const
  have h2 : Monotone turnStep := fun a b hab => by
    unfold turnStep
    have := Real.smoothTransition.monotone (show (a + 1) / 2 ≤ (b + 1) / 2 by linarith)
    linarith
  exact ⟨(h1.differentiable (by simp) T).hasDerivAt, h2.deriv_nonneg⟩

/-- The core of the strip of a smoothing. -/
theorem smoothingStrip_core (v v' : ℝ × ℝ) (τ : ℝ) (k : Fin 3) :
    smoothingStrip v v' (τ, 0) k =
      ![(smoothAbs (τ + turnStep τ / 4) - (τ + turnStep τ / 4)) / 2 * v.1 +
          (smoothAbs (τ + turnStep τ / 4) + (τ + turnStep τ / 4)) / 2 * v'.1,
        (smoothAbs (τ + turnStep τ / 4) - (τ + turnStep τ / 4)) / 2 * v.2 +
          (smoothAbs (τ + turnStep τ / 4) + (τ + turnStep τ / 4)) / 2 * v'.2, 0] k := by
  have e : τ + turnStep τ * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * 0 / 4) = τ + turnStep τ / 4 := by
    ring
  fin_cases k
  · show (smoothAbs (τ + turnStep τ * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * 0 / 4)) +
        -((v.1 * v'.2 - v.2 * v'.1) * 0) / 2 -
        (τ + turnStep τ * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * 0 / 4))) / 2 * v.1 +
      (smoothAbs (τ + turnStep τ * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * 0 / 4)) +
        -((v.1 * v'.2 - v.2 * v'.1) * 0) / 2 +
        (τ + turnStep τ * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * 0 / 4))) / 2 * v'.1 = _
    rw [e]
    simp
  · show (smoothAbs (τ + turnStep τ * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * 0 / 4)) +
        -((v.1 * v'.2 - v.2 * v'.1) * 0) / 2 -
        (τ + turnStep τ * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * 0 / 4))) / 2 * v.2 +
      (smoothAbs (τ + turnStep τ * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * 0 / 4)) +
        -((v.1 * v'.2 - v.2 * v'.1) * 0) / 2 +
        (τ + turnStep τ * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * 0 / 4))) / 2 * v'.2 = _
    rw [e]
    simp
  · rfl

/-- The velocity of the core of the strip of a smoothing. -/
theorem deriv_smoothingStrip_core (v v' : ℝ × ℝ) (T : ℝ) (k : Fin 3) :
    deriv (fun τ => smoothingStrip v v' (τ, 0) k) T =
      ![(1 + deriv turnStep T / 4) / 2 *
          ((deriv smoothAbs (T + turnStep T / 4) - 1) * v.1 +
            (deriv smoothAbs (T + turnStep T / 4) + 1) * v'.1),
        (1 + deriv turnStep T / 4) / 2 *
          ((deriv smoothAbs (T + turnStep T / 4) - 1) * v.2 +
            (deriv smoothAbs (T + turnStep T / 4) + 1) * v'.2), 0] k := by
  have hu : HasDerivAt (fun τ : ℝ => τ + turnStep τ / 4) (1 + deriv turnStep T / 4) T :=
    (hasDerivAt_id T).add ((hasDerivAt_turnStep T).1.div_const 4)
  have hs : HasDerivAt (fun τ : ℝ => smoothAbs (τ + turnStep τ / 4))
      (deriv smoothAbs (T + turnStep T / 4) * (1 + deriv turnStep T / 4)) T :=
    ((contDiff_smoothAbs.differentiable (by simp) _).hasDerivAt).comp T hu
  have hf : ∀ a b : ℝ, HasDerivAt (fun τ : ℝ =>
      (smoothAbs (τ + turnStep τ / 4) - (τ + turnStep τ / 4)) / 2 * a +
        (smoothAbs (τ + turnStep τ / 4) + (τ + turnStep τ / 4)) / 2 * b)
      ((1 + deriv turnStep T / 4) / 2 * ((deriv smoothAbs (T + turnStep T / 4) - 1) * a +
        (deriv smoothAbs (T + turnStep T / 4) + 1) * b)) T := fun a b => by
    have h1 := (((hs.sub hu).div_const 2).mul_const a).add (((hs.add hu).div_const 2).mul_const b)
    refine h1.congr_deriv ?_
    ring
  rw [funext fun τ => smoothingStrip_core v v' τ k]
  fin_cases k
  · exact (hf v.1 v'.1).deriv
  · exact (hf v.2 v'.2).deriv
  · simp

/-- The transverse derivative of the strip of a smoothing along its core. -/
theorem fderiv_smoothingStrip_transverse (v v' : ℝ × ℝ) (T : ℝ) (k : Fin 3) :
    fderiv ℝ (smoothingStrip v v') (T, 0) (0, 1) k =
      ![(v.1 * v'.2 - v.2 * v'.1) / 8 *
          ((deriv smoothAbs (T + turnStep T / 4) * turnStep T - 2 - turnStep T) * v.1 +
            (deriv smoothAbs (T + turnStep T / 4) * turnStep T - 2 + turnStep T) * v'.1),
        (v.1 * v'.2 - v.2 * v'.1) / 8 *
          ((deriv smoothAbs (T + turnStep T / 4) * turnStep T - 2 - turnStep T) * v.2 +
            (deriv smoothAbs (T + turnStep T / 4) * turnStep T - 2 + turnStep T) * v'.2), 0] k := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = v.1 * v'.2 - v.2 * v'.1 := ⟨_, rfl⟩
  rw [← hκ]
  have hS : DifferentiableAt ℝ (smoothingStrip v v') (T, 0) :=
    (contDiff_smoothingStrip v v').differentiable (by simp) _
  have hline : HasDerivAt (fun t : ℝ => (T, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 T).prodMk (hasDerivAt_id 0)
  have h1 : HasDerivAt (fun t : ℝ => smoothingStrip v v' (T, t) k)
      (fderiv ℝ (smoothingStrip v v') (T, 0) (0, 1) k) 0 :=
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hS.hasFDerivAt.comp_hasDerivAt 0 hline)
  have hU : HasDerivAt (fun t : ℝ => T + turnStep T * (1 / 4 + κ * t / 4))
      (turnStep T * (κ / 4)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => 1 / 4 + κ * t / 4) (κ / 4) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul κ).div_const 4).const_add (1 / 4)
      simpa using this
    exact (h2.const_mul (turnStep T)).const_add T
  have hW : HasDerivAt (fun t : ℝ => -(κ * t) / 2) (-κ / 2) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul κ).neg).div_const 2
    simpa using this
  have e0 : T + turnStep T * (1 / 4 + κ * 0 / 4) = T + turnStep T / 4 := by ring
  have hsa : HasDerivAt (fun t : ℝ => smoothAbs (T + turnStep T * (1 / 4 + κ * t / 4)))
      (deriv smoothAbs (T + turnStep T / 4) * (turnStep T * (κ / 4))) 0 := by
    have h3 : HasDerivAt smoothAbs (deriv smoothAbs (T + turnStep T / 4))
        (T + turnStep T * (1 / 4 + κ * 0 / 4)) := by
      rw [e0]
      exact (contDiff_smoothAbs.differentiable (by simp) _).hasDerivAt
    exact HasDerivAt.comp (h₂ := smoothAbs) 0 h3 hU
  have hf : ∀ a b : ℝ, HasDerivAt (fun t : ℝ =>
      (smoothAbs (T + turnStep T * (1 / 4 + κ * t / 4)) + -(κ * t) / 2 -
          (T + turnStep T * (1 / 4 + κ * t / 4))) / 2 * a +
        (smoothAbs (T + turnStep T * (1 / 4 + κ * t / 4)) + -(κ * t) / 2 +
          (T + turnStep T * (1 / 4 + κ * t / 4))) / 2 * b)
      (κ / 8 * ((deriv smoothAbs (T + turnStep T / 4) * turnStep T - 2 - turnStep T) * a +
        (deriv smoothAbs (T + turnStep T / 4) * turnStep T - 2 + turnStep T) * b)) 0 :=
    fun a b => by
    have h4 := ((((hsa.add hW).sub hU).div_const 2).mul_const a).add
      ((((hsa.add hW).add hU).div_const 2).mul_const b)
    refine h4.congr_deriv ?_
    ring
  fin_cases k
  · have h5 : (fun t : ℝ => smoothingStrip v v' (T, t) 0) = fun t : ℝ =>
        (smoothAbs (T + turnStep T * (1 / 4 + κ * t / 4)) + -(κ * t) / 2 -
            (T + turnStep T * (1 / 4 + κ * t / 4))) / 2 * v.1 +
          (smoothAbs (T + turnStep T * (1 / 4 + κ * t / 4)) + -(κ * t) / 2 +
            (T + turnStep T * (1 / 4 + κ * t / 4))) / 2 * v'.1 := by
      subst hκ
      rfl
    exact h1.unique (h5 ▸ hf v.1 v'.1)
  · have h5 : (fun t : ℝ => smoothingStrip v v' (T, t) 1) = fun t : ℝ =>
        (smoothAbs (T + turnStep T * (1 / 4 + κ * t / 4)) + -(κ * t) / 2 -
            (T + turnStep T * (1 / 4 + κ * t / 4))) / 2 * v.2 +
          (smoothAbs (T + turnStep T * (1 / 4 + κ * t / 4)) + -(κ * t) / 2 +
            (T + turnStep T * (1 / 4 + κ * t / 4))) / 2 * v'.2 := by
      subst hκ
      rfl
    exact h1.unique (h5 ▸ hf v.2 v'.2)
  · have h5 : (fun t : ℝ => smoothingStrip v v' (T, t) 2) = fun _ => (0 : ℝ) := rfl
    exact h1.unique (h5 ▸ hasDerivAt_const 0 0)

/-- **The plan determinant of the strip of a smoothing**: the velocity of the core and the
transverse derivative span the plan with the determinant `κ² (1 + turnStep' / 4) / 4`, where
`κ` is the determinant of the two directions. -/
theorem smoothingStrip_plan_det (v v' : ℝ × ℝ) (T : ℝ) :
    deriv (fun τ => smoothingStrip v v' (τ, 0) 0) T *
        fderiv ℝ (smoothingStrip v v') (T, 0) (0, 1) 1 -
      deriv (fun τ => smoothingStrip v v' (τ, 0) 1) T *
        fderiv ℝ (smoothingStrip v v') (T, 0) (0, 1) 0 =
      (v.1 * v'.2 - v.2 * v'.1) ^ 2 * (1 + deriv turnStep T / 4) / 4 := by
  rw [deriv_smoothingStrip_core, deriv_smoothingStrip_core, fderiv_smoothingStrip_transverse,
    fderiv_smoothingStrip_transverse]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The determinant of two consecutive axis directions has square `1`. -/
theorem axis_det_sq {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) :
    ((axis d).1 * (axis d').2 - (axis d).2 * (axis d').1) ^ 2 = 1 := by
  rcases h with rfl | rfl <;> fin_cases d <;> simp [axis]

/-- **The band of a smoothing is seen from above**: along the core of the strip of a smoothing
the plan of the transverse derivative is on the left of the velocity. -/
theorem smoothingStrip_plan_det_pos {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) (T : ℝ) :
    0 < deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 0) T *
        fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (0, 1) 1 -
      deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 1) T *
        fderiv ℝ (smoothingStrip (axis d) (axis d')) (T, 0) (0, 1) 0 := by
  rw [smoothingStrip_plan_det, axis_det_sq h]
  have := (hasDerivAt_turnStep T).2
  positivity

/-- The components of the velocity of the core of the strip of a smoothing along the direction
`v` in which it enters and along the direction `v'` in which it leaves: their difference is
positive. -/
theorem smoothingStrip_vel_dot {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) (T : ℝ) :
    ∃ a b : ℝ, a < b ∧
      deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 0) T * (axis d).1 +
        deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 1) T * (axis d).2 = a ∧
      deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 0) T * (axis d').1 +
        deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 1) T * (axis d').2 = b ∧
      deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 0) T =
        a * (axis d).1 + b * (axis d').1 ∧
      deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 1) T =
        a * (axis d).2 + b * (axis d').2 := by
  have hD := (hasDerivAt_turnStep T).2
  refine ⟨(1 + deriv turnStep T / 4) / 2 * (deriv smoothAbs (T + turnStep T / 4) - 1),
    (1 + deriv turnStep T / 4) / 2 * (deriv smoothAbs (T + turnStep T / 4) + 1), ?_, ?_, ?_, ?_,
    ?_⟩
  · nlinarith
  all_goals
    simp only [deriv_smoothingStrip_core, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases h with rfl | rfl <;> fin_cases d <;> simp [axis] <;> ring

/-- The core of the strip of a smoothing never runs against the direction in which it leaves
the box. -/
theorem smoothingStrip_vel_exit {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) (T : ℝ) :
    0 < deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 0) T * (axis d').1 +
        deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 1) T * (axis d').2 ∨
      deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 0) T * (axis d).1 +
        deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 1) T * (axis d).2 ≠ 0 := by
  obtain ⟨a, b, hab, ha, hb, -, -⟩ := smoothingStrip_vel_dot h T
  rw [ha, hb]
  by_cases h0 : a = 0
  · exact Or.inl (by linarith)
  · exact Or.inr h0

/-- The core of the strip of a smoothing never runs against the direction in which it enters
the box. -/
theorem smoothingStrip_vel_entry {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) (T : ℝ) :
    0 < -(deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 0) T * (axis d).1 +
        deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 1) T * (axis d).2) ∨
      deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 0) T * (axis d').1 +
        deriv (fun τ => smoothingStrip (axis d) (axis d') (τ, 0) 1) T * (axis d').2 ≠ 0 := by
  obtain ⟨a, b, hab, ha, hb, -, -⟩ := smoothingStrip_vel_dot h T
  rw [ha, hb]
  by_cases h0 : b = 0
  · exact Or.inl (by linarith)
  · exact Or.inr h0

end Skein.KCF
