/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleFrame
import Canon.Lemmas.QuantumTrace.Unique.AngleWinding
import Canon.Lemmas.QuantumTrace.Unique.CoreFrame

/-!
# The angle of the transversal of a band along its core

A band of a thickened triangle is read as a smooth map `β` of the plane into the product of the
plane of barycentric coordinates with the line of heights, its core `τ ↦ β (τ, 0)` lying over a
curve `γ` of barycentric coordinates.  Modulo the velocity of the core, the transversal
derivative of `β` has a direction in the frame made of the vertical and of the quarter turn of
the velocity of `γ`; this file computes the two coordinates of that direction, scaled as the
shadow of an angle band (`Skein.angleShadow`) is, and reads off the angle along a closed curve.

## Main definitions

* `Skein.frameCos γ β`, `Skein.frameSin γ β`: the two coordinates of the direction of the
  transversal derivative of `β` along its core.

## Main statements

* `Skein.frameCos_ne_zero_or`: the direction does not vanish over the open triangle.
* `Skein.exists_frame_eq_of_polar`: the transversal derivative of the angle band with the angle
  of the direction is a combination of the two partial derivatives of `β`, with a positive
  coefficient of the transversal one.
* `Skein.IsFaceLoop.exists_angle`: along a closed curve there is such an angle which is smooth
  and increases by a whole number of full turns over a period.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein

variable {β : ℝ × ℝ → (Fin 3 → ℝ) × ℝ} {γ : ℝ → Fin 3 → ℝ} {D : Set ℝ} {τ : ℝ}

/-- The first coordinate of the direction of the transversal derivative of the map `β` along
its core, in the frame made of the vertical and of the quarter turn of the velocity of the
curve `γ`, scaled by the factor of the shadow of an angle band over `γ`. -/
def frameCos (γ : ℝ → Fin 3 → ℝ) (β : ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (τ : ℝ) : ℝ :=
  γ τ 0 * γ τ 1 * γ τ 2 / (4 * (1 + ∑ i, deriv γ τ i ^ 2)) *
    ((∑ i, deriv γ τ i ^ 2) * (fderiv ℝ β (τ, 0) (0, 1)).2 -
      (∑ i, (fderiv ℝ β (τ, 0) (0, 1)).1 i * deriv γ τ i) * (fderiv ℝ β (τ, 0) (1, 0)).2)

/-- The second coordinate of the direction of the transversal derivative of the map `β` along
its core, in the frame made of the vertical and of the quarter turn of the velocity of the
curve `γ`. -/
def frameSin (γ : ℝ → Fin 3 → ℝ) (β : ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (τ : ℝ) : ℝ :=
  (∑ i, (fderiv ℝ β (τ, 0) (0, 1)).1 i * baryTurn (deriv γ τ) i) / 3

/-- The first coordinate of the direction of the transversal derivative is smooth along the
core. -/
theorem contDiff_frameCos (hγ : ∀ i, ContDiff ℝ ∞ fun τ => γ τ i) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (frameCos γ β) := by
  have hd : ∀ i, ContDiff ℝ ∞ fun τ => deriv γ τ i := contDiff_pi.1 (contDiff_baryCurve hγ).2
  have h01 := contDiff_fderiv_baryCore hβ (0, 1)
  have h10 := contDiff_fderiv_baryCore hβ (1, 0)
  have hw : ∀ i, ContDiff ℝ ∞ fun τ => (fderiv ℝ β (τ, 0) (0, 1)).1 i := contDiff_pi.1 h01.fst
  have hS : ContDiff ℝ ∞ fun τ => ∑ i, deriv γ τ i ^ 2 :=
    ContDiff.sum fun i _ => (hd i).pow 2
  have hden : ∀ τ, 4 * (1 + ∑ i, deriv γ τ i ^ 2) ≠ 0 := fun τ => by
    have : 0 ≤ ∑ i, deriv γ τ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    positivity
  exact ((((hγ 0).mul (hγ 1)).mul (hγ 2)).div (contDiff_const.mul (contDiff_const.add hS))
    hden).mul ((hS.mul h01.snd).sub
      ((ContDiff.sum fun i _ => (hw i).mul (hd i)).mul h10.snd))

/-- The second coordinate of the direction of the transversal derivative is smooth along the
core. -/
theorem contDiff_frameSin (hγ : ∀ i, ContDiff ℝ ∞ fun τ => γ τ i) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (frameSin γ β) := by
  have hd : ∀ i, ContDiff ℝ ∞ fun τ => deriv γ τ i := contDiff_pi.1 (contDiff_baryCurve hγ).2
  have h01 := contDiff_fderiv_baryCore hβ (0, 1)
  have hw : ∀ i, ContDiff ℝ ∞ fun τ => (fderiv ℝ β (τ, 0) (0, 1)).1 i := contDiff_pi.1 h01.fst
  exact (ContDiff.sum fun i _ => (hw i).mul ((hd (i + 2)).sub (hd (i + 1)))).div_const 3

/-- The derivative of `β` along its core is the pair of the velocity of the curve under the
core and of the derivative of the height. -/
theorem fderiv_baryCore_eq (hγ : ∀ i, ContDiff ℝ ∞ fun τ => γ τ i) (hβ : ContDiff ℝ ∞ β)
    (hD : UniqueDiffWithinAt ℝ D τ) (hτ : τ ∈ D) (hcore : ∀ τ' ∈ D, (β (τ', 0)).1 = γ τ') :
    ((deriv γ τ, (fderiv ℝ β (τ, 0) (1, 0)).2) : (Fin 3 → ℝ) × ℝ) = fderiv ℝ β (τ, 0) (1, 0) :=
  Prod.ext (fderiv_baryCore_fst (hβ.differentiable (by simp) _)
    ((contDiff_baryCurve hγ).1.differentiable (by simp) _) hD hτ hcore).symm rfl

/-- **The direction does not vanish.**  Over a point of the open triangle at which the curve
`γ` under the core is regular and the differential of `β` is injective, the direction of the
transversal derivative of `β` in the frame of the vertical and the quarter turn of the velocity
does not vanish. -/
theorem frameCos_ne_zero_or (hγ : ∀ i, ContDiff ℝ ∞ fun τ => γ τ i)
    (hsumγ : ∀ τ, γ τ 0 + γ τ 1 + γ τ 2 = 1) (hβ : ContDiff ℝ ∞ β)
    (hD : UniqueDiffWithinAt ℝ D τ) (hτ : τ ∈ D) (hcore : ∀ τ' ∈ D, (β (τ', 0)).1 = γ τ')
    (hsum : ∀ s, (β (τ, s)).1 0 + (β (τ, s)).1 1 + (β (τ, s)).1 2 = 1)
    (hinj : Function.Injective (fderiv ℝ β (τ, 0))) (hne : ∃ i, deriv (fun s => γ s i) τ ≠ 0)
    (hpos : ∀ i, 0 < γ τ i) : frameCos γ β τ ≠ 0 ∨ frameSin γ β τ ≠ 0 := by
  have hβd : DifferentiableAt ℝ β (τ, 0) := hβ.differentiable (by simp) _
  have hS : 0 ≤ ∑ i, deriv γ τ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hμ : γ τ 0 * γ τ 1 * γ τ 2 / (4 * (1 + ∑ i, deriv γ τ i ^ 2)) ≠ 0 := by
    have := mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)
    positivity
  have hne' : ∃ i, deriv γ τ i ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, by rwa [deriv_baryCurve_apply hγ]⟩
  refine angleFrame_ne_zero (sum_deriv_baryCurve hγ hsumγ τ)
    (sum_fderiv_baryTransversal hβd hsum) hμ hne' fun a b hab => ?_
  rw [fderiv_baryCore_eq hγ hβ hD hτ hcore, Prod.mk.eta, ← map_smul, ← map_smul, ← map_add]
    at hab
  have h0 : a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) = 0 :=
    hinj (hab.trans (map_zero _).symm)
  simpa using congrArg Prod.snd h0

/-- **The frame equation from the polar form.**  If the direction of the transversal derivative
of `β` at a time of its core, over a point of the open triangle at which the curve `γ` under
the core is regular, is `R > 0` times the direction of the angle `θ`, then the transversal
derivative of the angle band over `γ` with the angle `θ` is a combination of the two partial
derivatives of `β`, with a positive coefficient of the transversal one. -/
theorem exists_frame_eq_of_polar (hγ : ∀ i, ContDiff ℝ ∞ fun τ => γ τ i)
    (hsumγ : ∀ τ, γ τ 0 + γ τ 1 + γ τ 2 = 1) (hβ : ContDiff ℝ ∞ β)
    (hD : UniqueDiffWithinAt ℝ D τ) (hτ : τ ∈ D) (hcore : ∀ τ' ∈ D, (β (τ', 0)).1 = γ τ')
    (hsum : ∀ s, (β (τ, s)).1 0 + (β (τ, s)).1 1 + (β (τ, s)).1 2 = 1)
    (hne : ∃ i, deriv (fun s => γ s i) τ ≠ 0) (hpos : ∀ i, 0 < γ τ i) {R θ : ℝ} (hR : 0 < R)
    (hc : frameCos γ β τ = R * Real.cos θ) (hs : frameSin γ β τ = R * Real.sin θ) :
    ∃ a₀ r : ℝ, 0 < r ∧
      (((Real.sin θ * (γ τ 0 * γ τ 1 * γ τ 2) / (4 * (1 + ∑ i, deriv γ τ i ^ 2))) •
        baryTurn (deriv γ τ), Real.cos θ) : (Fin 3 → ℝ) × ℝ) =
        a₀ • fderiv ℝ β (τ, 0) (1, 0) + r • fderiv ℝ β (τ, 0) (0, 1) := by
  have hβd : DifferentiableAt ℝ β (τ, 0) := hβ.differentiable (by simp) _
  have hS : 0 < ∑ i, deriv γ τ i ^ 2 := by
    obtain ⟨i, hi⟩ := hne
    rw [← deriv_baryCurve_apply hγ] at hi
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  have hμ : 0 < γ τ 0 * γ τ 1 * γ τ 2 / (4 * (1 + ∑ i, deriv γ τ i ^ 2)) := by
    have := mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)
    positivity
  have key := angleFrame_eq (sum_deriv_baryCurve hγ hsumγ τ)
    (sum_fderiv_baryTransversal hβd hsum) hR hc hs
  rw [fderiv_baryCore_eq hγ hβ hD hτ hcore, Prod.mk.eta, ← mul_div_assoc] at key
  exact ⟨_, _, div_pos (mul_pos hμ hS) hR, key⟩

/-- **The angle of the transversal along a closed curve.**  Let `β` be a smooth map of the
plane, of period `1` in the first variable, into the product of the plane of barycentric
coordinates with the line of heights, whose core lies over the regular closed curve `γ` of the
open triangle and whose differential is injective along the core.  Then there is a smooth
angle, which increases by a whole number of full turns over a period, such that the transversal
derivative of the angle band over `γ` with this angle is, all along the core, a combination of
the two partial derivatives of `β` with a positive coefficient of the transversal one. -/
theorem IsFaceLoop.exists_angle (hγ : IsFaceLoop γ) (hβ : ContDiff ℝ ∞ β)
    (hper : ∀ τ s, β (τ + 1, s) = β (τ, s)) (hcore : ∀ τ, (β (τ, 0)).1 = γ τ)
    (hsum : ∀ p, (β p).1 0 + (β p).1 1 + (β p).1 2 = 1)
    (hinj : ∀ τ, Function.Injective (fderiv ℝ β (τ, 0))) :
    ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧ (∀ τ, φ (τ + 1) = φ τ + k * (2 * Real.pi)) ∧
      ∀ τ, ∃ a₀ r : ℝ, 0 < r ∧
        (((Real.sin (φ τ) * (γ τ 0 * γ τ 1 * γ τ 2) / (4 * (1 + ∑ i, deriv γ τ i ^ 2))) •
          baryTurn (deriv γ τ), Real.cos (φ τ)) : (Fin 3 → ℝ) × ℝ) =
          a₀ • fderiv ℝ β (τ, 0) (1, 0) + r • fderiv ℝ β (τ, 0) (0, 1) := by
  -- the curve, its velocity and the differential of the map have the period `1`
  have hγ1 : ∀ τ, γ (τ + 1) = γ τ := hγ.periodic
  have hd1 : ∀ τ, deriv γ (τ + 1) = deriv γ τ := fun τ => by
    rw [← deriv_comp_add_const, funext hγ1]
  have hf1 : ∀ τ, fderiv ℝ β (τ + 1, 0) = fderiv ℝ β (τ, 0) := fun τ => by
    have h1 : (fun q : ℝ × ℝ => β (q + (1, 0))) = β := by
      funext q
      rw [show q + ((1, 0) : ℝ × ℝ) = (q.1 + 1, q.2) from Prod.ext rfl (add_zero _)]
      exact hper q.1 q.2
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := β) (x := (τ, 0)) ((1, 0) : ℝ × ℝ)
    rw [h1] at h2
    rw [h2]
    simp
  have hne : ∀ τ, frameCos γ β τ ≠ 0 ∨ frameSin γ β τ ≠ 0 := fun τ =>
    frameCos_ne_zero_or (D := univ) hγ.contDiff hγ.sum_eq hβ uniqueDiffWithinAt_univ (mem_univ τ)
      (fun τ' _ => hcore τ') (fun s => hsum (τ, s)) (hinj τ) (hγ.deriv_ne τ) (hγ.pos τ)
  obtain ⟨φ, k, hφ, hk, hpol⟩ := exists_loopAngle (contDiff_frameCos hγ.contDiff hβ)
    (contDiff_frameSin hγ.contDiff hβ) hne fun τ => by
      simp only [frameCos, frameSin, hγ1, hd1, hf1, and_self]
  refine ⟨φ, k, hφ, hk, fun τ => ?_⟩
  obtain ⟨r, hr, hc, hs⟩ := hpol τ
  exact exists_frame_eq_of_polar (D := univ) hγ.contDiff hγ.sum_eq hβ uniqueDiffWithinAt_univ
    (mem_univ τ) (fun τ' _ => hcore τ') (fun s => hsum (τ, s)) (hγ.deriv_ne τ) (hγ.pos τ) hr hc hs

end Skein
