/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.BaryGermBasic

/-!
# A band in barycentric coordinates along its core

A band of a thickened triangle is read as a smooth map `β` of the plane into the product of the
plane of barycentric coordinates with the line of heights; its core is the curve
`τ ↦ β (τ, 0)`.  This file collects the calculus of such a map along its core, when the core
lies over a curve `γ` of barycentric coordinates.

## Main results

* `Skein.fderiv_baryCore_fst`: the derivative of `β` along the core has the velocity of `γ` as
  its barycentric part, also at an end of the interval of times on which the core lies over
  `γ`.
* `Skein.sum_fderiv_baryTransversal`: the coordinates of the barycentric part of the transversal
  derivative add up to zero when the transversal stays in the plane of barycentric coordinates.
* `Skein.contDiff_fderiv_baryCore`: the partial derivatives of `β` along the core are smooth.
* `Skein.contDiff_baryCurve`, `Skein.deriv_baryCurve_apply`, `Skein.sum_deriv_baryCurve`: a
  curve of barycentric coordinates with smooth coordinates is smooth with a smooth velocity,
  whose coordinates are the derivatives of the coordinates and add up to zero.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein

variable {β : ℝ × ℝ → (Fin 3 → ℝ) × ℝ} {γ : ℝ → Fin 3 → ℝ} {D : Set ℝ} {τ : ℝ}

/-- **The velocity of the core.**  If the core of `β` lies over the curve `γ` at the times of
a set `D`, then at a time of `D` at which `D` has unique differentials the derivative of `β`
along the core has the velocity of `γ` as its barycentric part. -/
theorem fderiv_baryCore_fst (hβ : DifferentiableAt ℝ β (τ, 0)) (hγ : DifferentiableAt ℝ γ τ)
    (hD : UniqueDiffWithinAt ℝ D τ) (hτ : τ ∈ D) (hcore : ∀ τ' ∈ D, (β (τ', 0)).1 = γ τ') :
    (fderiv ℝ β (τ, 0) (1, 0)).1 = deriv γ τ := by
  have h0 : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ 0)
  have h1 : HasDerivAt (fun t => β (t, 0)) (fderiv ℝ β (τ, 0) (1, 0)) τ :=
    hβ.hasFDerivAt.comp_hasDerivAt τ h0
  have h2 : HasDerivAt (fun t => (β (t, 0)).1) (fderiv ℝ β (τ, 0) (1, 0)).1 τ :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := β (τ, 0))).comp_hasDerivAt (f := fun t => β (t, 0)) τ h1
  rw [← h2.hasDerivWithinAt.derivWithin hD, derivWithin_congr hcore (hcore τ hτ),
    hγ.derivWithin hD]

/-- **The transversal derivative is a direction of the plane.**  If the transversal of `β` at
the time `τ` stays in the plane of barycentric coordinates, the coordinates of the barycentric
part of the transversal derivative add up to zero. -/
theorem sum_fderiv_baryTransversal (hβ : DifferentiableAt ℝ β (τ, 0))
    (hsum : ∀ s, (β (τ, s)).1 0 + (β (τ, s)).1 1 + (β (τ, s)).1 2 = 1) :
    (fderiv ℝ β (τ, 0) (0, 1)).1 0 + (fderiv ℝ β (τ, 0) (0, 1)).1 1 +
      (fderiv ℝ β (τ, 0) (0, 1)).1 2 = 0 := by
  have h0 : HasDerivAt (fun s : ℝ => (τ, s)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 τ).prodMk (hasDerivAt_id 0)
  have h1 : HasDerivAt (fun s => β (τ, s)) (fderiv ℝ β (τ, 0) (0, 1)) 0 :=
    hβ.hasFDerivAt.comp_hasDerivAt 0 h0
  have h2 : HasDerivAt (fun s => (β (τ, s)).1) (fderiv ℝ β (τ, 0) (0, 1)).1 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := β (τ, 0))).comp_hasDerivAt (f := fun s => β (τ, s)) 0 h1
  have h3 := hasDerivAt_pi.1 h2
  have h4 : HasDerivAt (fun s => (β (τ, s)).1 0 + (β (τ, s)).1 1 + (β (τ, s)).1 2)
      ((fderiv ℝ β (τ, 0) (0, 1)).1 0 + (fderiv ℝ β (τ, 0) (0, 1)).1 1 +
        (fderiv ℝ β (τ, 0) (0, 1)).1 2) 0 := ((h3 0).add (h3 1)).add (h3 2)
  rw [funext hsum] at h4
  exact h4.unique (hasDerivAt_const 0 1)

/-- The partial derivatives of a smooth map of the plane along its core are smooth. -/
theorem contDiff_fderiv_baryCore (hβ : ContDiff ℝ ∞ β) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ fun τ : ℝ => fderiv ℝ β (τ, 0) v := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ β) := hβ.fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ fun τ : ℝ => fderiv ℝ β (τ, 0) :=
    h1.comp (contDiff_id.prodMk contDiff_const)
  exact h2.clm_apply contDiff_const

/-- A curve of barycentric coordinates with smooth coordinates is smooth, and so is its
velocity. -/
theorem contDiff_baryCurve (hγ : ∀ i, ContDiff ℝ ∞ fun τ => γ τ i) :
    ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ (deriv γ) := by
  have h : ContDiff ℝ ∞ γ := contDiff_pi.2 hγ
  exact ⟨h, (contDiff_infty_iff_deriv.1 h).2⟩

/-- The coordinates of the velocity of a curve of barycentric coordinates are the derivatives
of its coordinates. -/
theorem deriv_baryCurve_apply (hγ : ∀ i, ContDiff ℝ ∞ fun τ => γ τ i) (τ : ℝ) (i : Fin 3) :
    deriv γ τ i = deriv (fun s => γ s i) τ := by
  rw [deriv_pi fun j => (hγ j).differentiable (by simp) τ]

/-- The velocity of a curve of the plane of barycentric coordinates is a direction of the
plane: its coordinates add up to zero. -/
theorem sum_deriv_baryCurve (hγ : ∀ i, ContDiff ℝ ∞ fun τ => γ τ i)
    (hsum : ∀ τ, γ τ 0 + γ τ 1 + γ τ 2 = 1) (τ : ℝ) :
    deriv γ τ 0 + deriv γ τ 1 + deriv γ τ 2 = 0 := by
  have h3 : ∀ i, HasDerivAt (fun s => γ s i) (deriv γ τ i) τ := fun i => by
    rw [deriv_baryCurve_apply hγ]
    exact ((hγ i).differentiable (by simp) τ).hasDerivAt
  have h4 : HasDerivAt (fun s => γ s 0 + γ s 1 + γ s 2)
      (deriv γ τ 0 + deriv γ τ 1 + deriv γ τ 2) τ := ((h3 0).add (h3 1)).add (h3 2)
  rw [funext hsum] at h4
  exact h4.unique (hasDerivAt_const τ 1)

end Skein
