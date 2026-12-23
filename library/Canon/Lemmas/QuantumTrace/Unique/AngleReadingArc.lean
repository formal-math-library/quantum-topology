/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleReadingLoop

/-!
# The angle of a band along an arc of a diagram

A band of a thickened triangle whose core lies over a regular strand `γ` of the face is read as
a smooth map `β` of the plane into the product of the plane of barycentric coordinates with the
line of heights.  Near the two ends of the strand the band is vertical.  We find a smooth angle
along the strand, `0` near the first end and a whole number of turns near the second, such that
the transversal derivative of the band with this angle (`Skein.angleBand`) is a combination of
the two partial derivatives of `β` along the core, with a positive coefficient of the
transversal one.

The direction `(Skein.frameCos γ β, Skein.frameSin γ β)` of the transversal is only under
control for the times of `[0, 1]`, and it vanishes at the two ends, where the strand reaches
the sides of the triangle.  A cut-off replaces it near the ends and outside `[0, 1]` by the
vertical direction `(1, 0)`; where the band is vertical both directions are nonnegative
multiples of `(1, 0)`, so the curve of directions stays off the origin.

## Main results

* `Skein.fderiv_snd_of_vertical`: the transversal derivative of a band at a time at which its
  transversal is the vertical segment run through at the speed `ρ`.
* `Skein.IsFaceStrand.exists_angle`: the angle along an arc.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open KRel Surface

variable {β : ℝ × ℝ → (Fin 3 → ℝ) × ℝ} {γ : ℝ → Fin 3 → ℝ}

/-- The transversal derivative of a map `β` of the plane at a time `τ` at which the transversal
`s ↦ β (τ, s)` is vertical, over the point `c`, with the height `h₀ + ρ * bandClamp s`: it is
the vertical vector `(0, ρ)`. -/
theorem fderiv_snd_of_vertical {τ h₀ ρ : ℝ} {c : Fin 3 → ℝ}
    (hβ : DifferentiableAt ℝ β (τ, 0)) (h : ∀ s, β (τ, s) = (c, h₀ + ρ * bandClamp s)) :
    fderiv ℝ β (τ, 0) (0, 1) = (0, ρ) := by
  have h0 : HasDerivAt (fun s : ℝ => (τ, s)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 τ).prodMk (hasDerivAt_id 0)
  have h1 : HasDerivAt (fun s => β (τ, s)) (fderiv ℝ β (τ, 0) (0, 1)) 0 :=
    hβ.hasFDerivAt.comp_hasDerivAt 0 h0
  have h2 : HasDerivAt bandClamp 1 0 :=
    (hasDerivAt_id 0).congr_of_eventuallyEq bandClamp_eventuallyEq
  have h3 : HasDerivAt (fun s => (c, h₀ + ρ * bandClamp s)) ((0 : Fin 3 → ℝ), ρ * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) c).prodMk ((h2.const_mul ρ).const_add h₀)
  rw [funext h] at h1
  rw [h1.unique h3, mul_one]

/-- **The angle along an arc.**  A smooth reading `β` of a band whose core lies, for
`0 ≤ τ ≤ 1`, over the regular strand `γ`, with injective differential along the core, and which
near both ends is vertical: there is a smooth angle, `0` near `0` and a multiple of `2π` near
`1`, such that the transversal derivative of the angle band is, along the core, a combination of
the partial derivatives of `β` with a positive coefficient of the transversal one. -/
theorem IsFaceStrand.exists_angle {F E : Type*} {side : F → Fin 3 → E} {f : F}
    (hγ : IsFaceStrand side f γ) (hβ : ContDiff ℝ ∞ β)
    (hcore : ∀ τ ∈ Icc (0 : ℝ) 1, (β (τ, 0)).1 = γ τ)
    (hsum : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, (β (τ, s)).1 0 + (β (τ, s)).1 1 + (β (τ, s)).1 2 = 1)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, Function.Injective (fderiv ℝ β (τ, 0)))
    (hzone : ∀ b : Bool, ∃ δ h₀ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      |τ - endParam b| ≤ δ → ∀ s, β (τ, s) = (γ τ, h₀ + ρ * bandClamp s)) :
    ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧
      (∃ δ : ℝ, 0 < δ ∧ (∀ τ ≤ δ, φ τ = 0) ∧ ∀ τ, 1 - δ ≤ τ → φ τ = k * (2 * Real.pi)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∃ a₀ r : ℝ, 0 < r ∧
        (((Real.sin (φ τ) * (γ τ 0 * γ τ 1 * γ τ 2) / (4 * (1 + ∑ i, deriv γ τ i ^ 2))) •
          baryTurn (deriv γ τ), Real.cos (φ τ)) : (Fin 3 → ℝ) × ℝ) =
          a₀ • fderiv ℝ β (τ, 0) (1, 0) + r • fderiv ℝ β (τ, 0) (0, 1) := by
  obtain ⟨δ₀, h₀, ρ₀, hδ₀, hρ₀, hz₀⟩ := hzone false
  obtain ⟨δ₁, h₁, ρ₁, hδ₁, hρ₁, hz₁⟩ := hzone true
  rw [endParam_false] at hz₀
  rw [endParam_true] at hz₁
  -- a common width of the two zones
  obtain ⟨δ, hδ, hδ₀', hδ₁', hδ4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ ≤ 1 / 4 :=
    ⟨min δ₀ (min δ₁ (1 / 4)), lt_min hδ₀ (lt_min hδ₁ (by norm_num)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hdiff : ∀ τ, DifferentiableAt ℝ β (τ, 0) := fun τ => hβ.differentiable (by simp) _
  -- inside the open interval the strand is in the open triangle
  have hpos : ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < γ τ i := by
    intro τ hτ i
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
    refine lt_of_le_of_ne ((hγ.mem τ hτ').1.1 i) fun h0 => ?_
    rcases (hγ.eq_zero_iff τ hτ').1 ⟨i, h0.symm⟩ with h | h
    · exact hτ.1.ne' h
    · exact hτ.2.ne h
  -- the speed of the strand
  have hv : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < ∑ i, deriv γ τ i ^ 2 := by
    intro τ hτ
    obtain ⟨i, hi⟩ := hγ.deriv_ne τ hτ
    rw [← deriv_baryCurve_apply hγ.contDiff] at hi
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (fun j _ => sq_nonneg (deriv γ τ j)) (Finset.mem_univ i))
  -- in the zones the transversal derivative is vertical
  have hzd : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≤ δ ∨ 1 - δ ≤ τ →
      ∃ ρ : ℝ, 0 < ρ ∧ fderiv ℝ β (τ, 0) (0, 1) = (0, ρ) := by
    rintro τ hτ (h | h)
    · refine ⟨ρ₀, hρ₀, fderiv_snd_of_vertical (hdiff τ) (hz₀ τ hτ ?_)⟩
      rw [sub_zero, abs_of_nonneg hτ.1]
      exact h.trans hδ₀'
    · refine ⟨ρ₁, hρ₁, fderiv_snd_of_vertical (hdiff τ) (hz₁ τ hτ ?_)⟩
      rw [abs_of_nonpos (by linarith [hτ.2])]
      linarith
  -- the cut-off: `1` between the zones, `0` near the ends and outside `[0, 1]`
  have hη : (0 : ℝ) < δ / 2 := by positivity
  set κ : ℝ → ℝ := fun τ => (1 - endCutoff (δ / 2) false τ) * (1 - endCutoff (δ / 2) true τ)
    with hκ
  have hκs : ContDiff ℝ ∞ κ :=
    (contDiff_const.sub (contDiff_endCutoff _ _)).mul (contDiff_const.sub (contDiff_endCutoff _ _))
  have hκ0 : ∀ τ, 0 ≤ κ τ := fun τ =>
    mul_nonneg (sub_nonneg.2 (endCutoff_mem_Icc _ _ τ).2) (sub_nonneg.2 (endCutoff_mem_Icc _ _ τ).2)
  have hκ1 : ∀ τ, κ τ ≤ 1 := fun τ =>
    mul_le_one₀ (by linarith [(endCutoff_mem_Icc (δ / 2) false τ).1])
      (sub_nonneg.2 (endCutoff_mem_Icc _ _ τ).2)
      (by linarith [(endCutoff_mem_Icc (δ / 2) true τ).1])
  have hκout : ∀ τ, τ ≤ δ / 2 ∨ 1 - δ / 2 ≤ τ → κ τ = 0 := by
    rintro τ (h | h)
    · have : endCutoff (δ / 2) false τ = 1 :=
        endCutoff_of_le hη (by rw [endSign_false, endParam_false]; linarith)
      simp [hκ, this]
    · have : endCutoff (δ / 2) true τ = 1 :=
        endCutoff_of_le hη (by rw [endSign_true, endParam_true]; linarith)
      simp [hκ, this]
  have hκin : ∀ τ, δ ≤ τ → τ ≤ 1 - δ → κ τ = 1 := by
    intro τ h h'
    have e0 : endCutoff (δ / 2) false τ = 0 :=
      endCutoff_of_ge hη (by rw [endSign_false, endParam_false]; linarith)
    have e1 : endCutoff (δ / 2) true τ = 0 :=
      endCutoff_of_ge hη (by rw [endSign_true, endParam_true]; linarith)
    simp [hκ, e0, e1]
  -- the curve of directions
  set p : ℝ → ℝ := fun τ => κ τ * frameCos γ β τ + (1 - κ τ) with hp
  set q : ℝ → ℝ := fun τ => κ τ * frameSin γ β τ with hq
  have hps : ContDiff ℝ ∞ p :=
    (hκs.mul (contDiff_frameCos hγ.contDiff hβ)).add (contDiff_const.sub hκs)
  have hqs : ContDiff ℝ ∞ q := hκs.mul (contDiff_frameSin hγ.contDiff hβ)
  have hpq : ∀ τ, τ ≤ δ ∨ 1 - δ ≤ τ → 0 < p τ ∧ q τ = 0 := by
    intro τ hτ
    by_cases hin : τ ∈ Ioo (0 : ℝ) 1
    · have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hin.1.le, hin.2.le⟩
      obtain ⟨ρ, hρ, hd⟩ := hzd τ hτ' hτ
      have hs : frameSin γ β τ = 0 := by simp [frameSin, hd]
      have hc : 0 < frameCos γ β τ := by
        have h3 := hv τ hτ'
        have h4 : 0 < γ τ 0 * γ τ 1 * γ τ 2 :=
          mul_pos (mul_pos (hpos τ hin 0) (hpos τ hin 1)) (hpos τ hin 2)
        simp only [frameCos, hd, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
        positivity
      refine ⟨?_, by simp [hq, hs]⟩
      have h5 := mul_nonneg (hκ0 τ) hc.le
      rcases (hκ1 τ).lt_or_eq with h6 | h6
      · simp only [hp]
        linarith
      · simp only [hp, h6, one_mul, sub_self, add_zero]
        exact hc
    · have h0 : κ τ = 0 := by
        refine hκout τ ?_
        rcases not_and_or.1 hin with h | h
        · exact Or.inl (by linarith [not_lt.1 h])
        · exact Or.inr (by linarith [not_lt.1 h])
      simp [hp, hq, h0]
  have hmid : ∀ τ, ¬(τ ≤ δ ∨ 1 - δ ≤ τ) →
      τ ∈ Ioo (0 : ℝ) 1 ∧ p τ = frameCos γ β τ ∧ q τ = frameSin γ β τ := by
    intro τ hτ
    rw [not_or, not_le, not_le] at hτ
    have h1 : κ τ = 1 := hκin τ hτ.1.le hτ.2.le
    exact ⟨⟨by linarith, by linarith⟩, by simp [hp, h1], by simp [hq, h1]⟩
  have hne : ∀ τ, p τ ≠ 0 ∨ q τ ≠ 0 := by
    intro τ
    by_cases hτ : τ ≤ δ ∨ 1 - δ ≤ τ
    · exact Or.inl (hpq τ hτ).1.ne'
    · obtain ⟨hin, e1, e2⟩ := hmid τ hτ
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hin.1.le, hin.2.le⟩
      rw [e1, e2]
      exact frameCos_ne_zero_or hγ.contDiff hγ.sum_eq hβ (uniqueDiffOn_Icc_zero_one τ hτ') hτ'
        hcore (hsum τ hτ') (hinj τ hτ') (hγ.deriv_ne τ hτ') (hpos τ hin)
  obtain ⟨φ, k, hφ, hφ0, hφ1, hpolar⟩ := exists_arcAngle hps hqs hne
    (fun τ hτ => hpq τ (Or.inl hτ)) fun τ hτ => hpq τ (Or.inr hτ)
  refine ⟨φ, k, hφ, ⟨δ, hδ, hφ0, hφ1⟩, fun τ hτ => ?_⟩
  by_cases hz : τ ≤ δ ∨ 1 - δ ≤ τ
  · -- in a zone the angle is a whole number of turns and the transversal is vertical
    obtain ⟨ρ, hρ, hd⟩ := hzd τ hτ hz
    have hsc : Real.sin (φ τ) = 0 ∧ Real.cos (φ τ) = 1 := by
      rcases hz with h | h
      · rw [hφ0 τ h]
        exact ⟨Real.sin_zero, Real.cos_zero⟩
      · rw [hφ1 τ h]
        refine ⟨?_, Real.cos_int_mul_two_pi k⟩
        rw [← mul_assoc]
        exact_mod_cast Real.sin_int_mul_pi (k * 2)
    refine ⟨0, 1 / ρ, by positivity, ?_⟩
    rw [hd, hsc.1, hsc.2]
    refine Prod.ext ?_ ?_
    · simp
    · simp [hρ.ne']
  · -- between the zones: the frame equation from the polar form
    obtain ⟨hin, e1, e2⟩ := hmid τ hz
    obtain ⟨r, hr, hpr, hqr⟩ := hpolar τ
    rw [e1] at hpr
    rw [e2] at hqr
    exact exists_frame_eq_of_polar hγ.contDiff hγ.sum_eq hβ (uniqueDiffOn_Icc_zero_one τ hτ) hτ
      hcore (hsum τ hτ) (hγ.deriv_ne τ hτ) (hpos τ hin) hr hpr hqr

end Skein
