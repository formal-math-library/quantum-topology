/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.CanonBand
import Canon.Lemmas.Skein.Curl.Slide

/-!
# The standard band is an immersion

The standard band `Skein.RelKauffmanCylinder.canonBand` has injective differential at every
point at which the arcs of circles at its ends are shorter than a half circle, whatever the
twist angle is; so the standard rectangles of a matching are smooth immersions of the rectangle
of their parameters.

The coordinate `τ` along the band is cut into three overlapping zones.

* For `τ < 1/16` and for `τ > 15/16` the band is a polar map
  `(x, y) ↦ ((c + e x) cos (θ + e w y), (c + e x) sin (θ + e w y), h x)` of nonzero radius
  (`injective_fderiv_of_polar`).
* For `τ` in `(-1/32, 33/32)` the height is affine in `τ` with the positive slope
  `slabStep n`, and constant across the band, while the horizontal velocity across the band has
  a positive component along the direction of the straight cross-sections
  (`canonBand_cross_pos`, `injective_fderiv_of_height`).

## Main results

* `injective_fderiv_canonBand`, `injective_fderiv_canonBand_of_abs_le`: the standard band is an
  immersion.
* `contMDiffOn_modelArcs`, `injective_fderiv_modelArcs`, `injective_mfderivWithin_modelArcs`:
  the standard rectangles of a matching are smooth immersions.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

/-! ### The standard band is an immersion -/

/-- The differential of a map of the plane to `ℝ³` is injective at a point as soon as the
vectors of the partial derivatives of its coordinates there are linearly independent. -/
theorem injective_fderiv_of_partials_at {F : ℝ × ℝ → E3} {τ s : ℝ}
    (hF : DifferentiableAt ℝ F (τ, s)) {T Q : Fin 3 → ℝ}
    (hT : ∀ k, HasDerivAt (fun x => F (x, s) k) (T k) τ)
    (hQ : ∀ k, HasDerivAt (fun y => F (τ, y) k) (Q k) s)
    (h : ∀ a b : ℝ, (∀ k, a * T k + b * Q k = 0) → a = 0 ∧ b = 0) :
    Function.Injective (fderiv ℝ F (τ, s)) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have hp' : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have key : ∀ k, p.1 * T k + p.2 * Q k = 0 := by
    intro k
    have e1 := (StripSlide.hasDerivAt_fst_coord hF k).unique (hT k)
    have e2 := (StripSlide.hasDerivAt_snd_coord hF k).unique (hQ k)
    have := congrArg (fun v : E3 => v k) hp
    rw [hp'] at this
    simp only [map_add, map_smul] at this
    simpa [e1, e2] using this
  obtain ⟨h1, h2⟩ := h p.1 p.2 key
  exact Prod.ext h1 h2

/-- A differentiable map of the plane to `ℝ³` has injective differential at a point where its
height has a nonzero derivative along the first variable and is constant along the second one,
while one of its two horizontal coordinates has a nonzero derivative along the second
variable. -/
theorem injective_fderiv_of_height {F : ℝ × ℝ → E3} {τ s η q₀ q₁ : ℝ}
    (hF : DifferentiableAt ℝ F (τ, s)) (hη : η ≠ 0)
    (h2 : HasDerivAt (fun x => F (x, s) 2) η τ) (h2' : HasDerivAt (fun y => F (τ, y) 2) 0 s)
    (h0 : HasDerivAt (fun y => F (τ, y) 0) q₀ s) (h1 : HasDerivAt (fun y => F (τ, y) 1) q₁ s)
    (hq : q₀ ≠ 0 ∨ q₁ ≠ 0) : Function.Injective (fderiv ℝ F (τ, s)) := by
  refine injective_fderiv_of_partials_at hF (T := fun k => fderiv ℝ F (τ, s) (1, 0) k)
    (Q := ![q₀, q₁, 0]) (fun k => StripSlide.hasDerivAt_fst_coord hF k) (fun k => ?_)
    fun a b hab => ?_
  · fin_cases k
    · simpa using h0
    · simpa using h1
    · simpa using h2'
  · have e2 : fderiv ℝ F (τ, s) (1, 0) 2 = η := (StripSlide.hasDerivAt_fst_coord hF 2).unique h2
    have ha : a = 0 := by
      have h := hab 2
      simp only [e2] at h
      simpa [hη] using h
    refine ⟨ha, ?_⟩
    have hb0 := hab 0
    have hb1 := hab 1
    rw [ha] at hb0 hb1
    rcases hq with hq | hq
    · simpa [hq] using hb0
    · simpa [hq] using hb1

/-- A differentiable map of the plane to `ℝ³` which, along the two coordinate lines through a
point, is the polar map `(x, y) ↦ ((c + e x) cos (θ + e w y), (c + e x) sin (θ + e w y), h x)`
of nonzero radius there, has injective differential at the point. -/
theorem injective_fderiv_of_polar {F : ℝ × ℝ → E3} {τ s c e θ w : ℝ} {h : ℝ → ℝ}
    (hF : DifferentiableAt ℝ F (τ, s)) (hh : DifferentiableAt ℝ h τ)
    (hx : ∀ᶠ x in nhds τ, F (x, s) = !₂[(c + e * x) * Real.cos (θ + e * w * s),
      (c + e * x) * Real.sin (θ + e * w * s), h x])
    (hy : ∀ y, F (τ, y) = !₂[(c + e * τ) * Real.cos (θ + e * w * y),
      (c + e * τ) * Real.sin (θ + e * w * y), h τ])
    (he : e ≠ 0) (hw : w ≠ 0) (hc : c + e * τ ≠ 0) :
    Function.Injective (fderiv ℝ F (τ, s)) := by
  have hr : HasDerivAt (fun x : ℝ => c + e * x) e τ := by
    simpa using ((hasDerivAt_id τ).const_mul e).const_add c
  have ha : HasDerivAt (fun y : ℝ => θ + e * w * y) (e * w) s := by
    simpa using ((hasDerivAt_id s).const_mul (e * w)).const_add θ
  refine injective_fderiv_of_partials_at hF
    (T := ![e * Real.cos (θ + e * w * s), e * Real.sin (θ + e * w * s), deriv h τ])
    (Q := ![(c + e * τ) * (-Real.sin (θ + e * w * s) * (e * w)),
      (c + e * τ) * (Real.cos (θ + e * w * s) * (e * w)), 0]) (fun k => ?_) (fun k => ?_) ?_
  · fin_cases k
    · refine (hr.mul_const (Real.cos (θ + e * w * s))).congr_of_eventuallyEq ?_
      filter_upwards [hx] with x hx
      simp [hx]
    · refine (hr.mul_const (Real.sin (θ + e * w * s))).congr_of_eventuallyEq ?_
      filter_upwards [hx] with x hx
      simp [hx]
    · refine hh.hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [hx] with x hx
      simp [hx]
  · fin_cases k
    · have := ha.cos.const_mul (c + e * τ)
      simpa [hy] using this
    · have := ha.sin.const_mul (c + e * τ)
      simpa [hy] using this
    · simpa [hy] using hasDerivAt_const s (h τ)
  · refine StripSlide.eq_zero_of_det_ne_zero ?_
    have e1 : (![e * Real.cos (θ + e * w * s), e * Real.sin (θ + e * w * s), deriv h τ] :
          Fin 3 → ℝ) 0 *
        (![(c + e * τ) * (-Real.sin (θ + e * w * s) * (e * w)),
          (c + e * τ) * (Real.cos (θ + e * w * s) * (e * w)), 0] : Fin 3 → ℝ) 1 -
        (![e * Real.cos (θ + e * w * s), e * Real.sin (θ + e * w * s), deriv h τ] :
          Fin 3 → ℝ) 1 *
        (![(c + e * τ) * (-Real.sin (θ + e * w * s) * (e * w)),
          (c + e * τ) * (Real.cos (θ + e * w * s) * (e * w)), 0] : Fin 3 → ℝ) 0 =
        e * e * w * (c + e * τ) := by
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination e * e * w * (c + e * τ) * Real.sin_sq_add_cos_sq (θ + e * w * s)
    rw [e1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero he he) hw) hc

variable {θa θb w : ℝ} {n g : ℕ} {γ : ℝ → ℝ}

/-- Before `τ = 1/16` the standard band is an immersion: it is a polar map there. -/
theorem injective_fderiv_canonBand_of_lt (hw : w ≠ 0) (hγ : ContDiff ℝ ∞ γ) {τ : ℝ}
    (h : τ < 1 / 16) (s : ℝ) :
    Function.Injective (fderiv ℝ (canonBand θa θb w n g γ) (τ, s)) := by
  refine injective_fderiv_of_polar (c := 5 / 8) (e := -1) (θ := θa) (w := w)
    (h := canonHeight n g) ((contDiff_canonBand θa θb w n g hγ).differentiable (by simp) _)
    ((contDiff_canonHeight n g).differentiable (by simp) _) ?_ (fun y => ?_) (by norm_num) hw
    (by linarith)
  · filter_upwards [Iio_mem_nhds h] with x hx
    rw [canonBand_of_le (le_of_lt hx)]
    congr 3 <;> ring_nf
  · rw [canonBand_of_le h.le]
    congr 3 <;> ring_nf

/-- After `τ = 15/16` the standard band is an immersion: it is a polar map there. -/
theorem injective_fderiv_canonBand_of_gt (hw : w ≠ 0) (hγ : ContDiff ℝ ∞ γ) {τ : ℝ}
    (h : 15 / 16 < τ) (s : ℝ) :
    Function.Injective (fderiv ℝ (canonBand θa θb w n g γ) (τ, s)) := by
  refine injective_fderiv_of_polar (c := -(3 / 8)) (e := 1) (θ := θb) (w := w)
    (h := canonHeight n g) ((contDiff_canonBand θa θb w n g hγ).differentiable (by simp) _)
    ((contDiff_canonHeight n g).differentiable (by simp) _) ?_ (fun y => ?_) one_ne_zero hw
    (by linarith)
  · filter_upwards [Ioi_mem_nhds h] with x hx
    rw [canonBand_of_ge (le_of_lt hx)]
    congr 3 <;> ring_nf
  · rw [canonBand_of_ge h.le]
    congr 3 <;> ring_nf

/-- The derivative across the standard band of its first coordinate. -/
theorem hasDerivAt_canonBand_zero (θa θb w : ℝ) (n g : ℕ) (γ : ℝ → ℝ) (τ s : ℝ) :
    HasDerivAt (fun y => canonBand θa θb w n g γ (τ, y) 0)
      (radLow τ * (1 - straighten τ) * w * Real.sin (θa - w * s) -
        radLow (1 - τ) * (1 - straighten τ) * w * Real.sin (θb + w * s) +
        1 / 32 * straighten τ * Real.sin (θa + γ τ)) s := by
  have ha : HasDerivAt (fun y : ℝ => θa - w * y) (-w) s := by
    simpa using ((hasDerivAt_id s).const_mul w).const_sub θa
  have hb : HasDerivAt (fun y : ℝ => θb + w * y) w s := by
    simpa using ((hasDerivAt_id s).const_mul w).const_add θb
  have h1 := (((ha.cos.const_mul (1 - straighten τ)).add_const
    (straighten τ * Real.cos θa)).const_mul (radLow τ)).add
    (((hb.cos.const_mul (1 - straighten τ)).add_const
      (straighten τ * Real.cos θb)).const_mul (radLow (1 - τ)))
  have h2 := (((hasDerivAt_id s).mul_const (1 / 32 : ℝ)).mul_const (straighten τ)).mul_const
    (Real.sin (θa + γ τ))
  have h3 := h1.add h2
  have e : (fun y => canonBand θa θb w n g γ (τ, y) 0) = fun y : ℝ =>
      radLow τ * ((1 - straighten τ) * Real.cos (θa - w * y) + straighten τ * Real.cos θa) +
        radLow (1 - τ) *
          ((1 - straighten τ) * Real.cos (θb + w * y) + straighten τ * Real.cos θb) +
        id y * (1 / 32) * straighten τ * Real.sin (θa + γ τ) := by
    funext y
    simp [canonBand]
  rw [e]
  exact h3.congr_deriv (by ring)

/-- The derivative across the standard band of its second coordinate. -/
theorem hasDerivAt_canonBand_one (θa θb w : ℝ) (n g : ℕ) (γ : ℝ → ℝ) (τ s : ℝ) :
    HasDerivAt (fun y => canonBand θa θb w n g γ (τ, y) 1)
      (-(radLow τ * (1 - straighten τ) * w * Real.cos (θa - w * s)) +
        radLow (1 - τ) * (1 - straighten τ) * w * Real.cos (θb + w * s) -
        1 / 32 * straighten τ * Real.cos (θa + γ τ)) s := by
  have ha : HasDerivAt (fun y : ℝ => θa - w * y) (-w) s := by
    simpa using ((hasDerivAt_id s).const_mul w).const_sub θa
  have hb : HasDerivAt (fun y : ℝ => θb + w * y) w s := by
    simpa using ((hasDerivAt_id s).const_mul w).const_add θb
  have h1 := (((ha.sin.const_mul (1 - straighten τ)).add_const
    (straighten τ * Real.sin θa)).const_mul (radLow τ)).add
    (((hb.sin.const_mul (1 - straighten τ)).add_const
      (straighten τ * Real.sin θb)).const_mul (radLow (1 - τ)))
  have h2 := (((hasDerivAt_id s).mul_const (1 / 32 : ℝ)).mul_const (straighten τ)).mul_const
    (Real.cos (θa + γ τ))
  have h3 := h1.sub h2
  have e : (fun y => canonBand θa θb w n g γ (τ, y) 1) = fun y : ℝ =>
      radLow τ * ((1 - straighten τ) * Real.sin (θa - w * y) + straighten τ * Real.sin θa) +
        radLow (1 - τ) *
          ((1 - straighten τ) * Real.sin (θb + w * y) + straighten τ * Real.sin θb) -
        id y * (1 / 32) * straighten τ * Real.cos (θa + γ τ) := by
    funext y
    simp [canonBand]
  rw [e]
  exact h3.congr_deriv (by ring)

/-- Up to `τ = 3/8` the arc of circle and the straight segment which are blended into the
cross-section of the standard band have a positive combined speed. -/
theorem radLow_mul_mul_add_straighten_pos {τ c : ℝ} (hτ : τ ≤ 3 / 8) (hc : 0 < c) :
    0 < radLow τ * (1 - straighten τ) * c + 1 / 32 * straighten τ := by
  rcases le_or_gt (1 / 8) τ with h | h
  · rw [straighten_of_mem h (by linarith)]
    norm_num
  · have hA : 0 < radLow τ * c := mul_pos (radLow_pos (by linarith)) hc
    have h0 := straighten_nonneg τ
    have h1 := straighten_le_one τ
    rcases le_total (straighten τ) (1 / 2) with h2 | h2
    · nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - straighten τ) hA]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - straighten τ) hA.le]

/-- The velocity across the standard band has a positive component along the direction of its
straight cross-sections, as long as the arcs of circles at its ends are shorter than a half
circle. -/
theorem canonBand_cross_pos (hw : 0 < w) (hγ : IsTwistAngle θa θb γ) (τ : ℝ) {s : ℝ}
    (hs : 0 < Real.cos (w * s)) :
    0 < (radLow τ * (1 - straighten τ) * w * Real.sin (θa - w * s) -
        radLow (1 - τ) * (1 - straighten τ) * w * Real.sin (θb + w * s) +
        1 / 32 * straighten τ * Real.sin (θa + γ τ)) * Real.sin (θa + γ τ) -
      (-(radLow τ * (1 - straighten τ) * w * Real.cos (θa - w * s)) +
        radLow (1 - τ) * (1 - straighten τ) * w * Real.cos (θb + w * s) -
        1 / 32 * straighten τ * Real.cos (θa + γ τ)) * Real.cos (θa + γ τ) := by
  obtain ⟨-, hγ0, k, hγ1⟩ := hγ
  have key : (radLow τ * (1 - straighten τ) * w * Real.sin (θa - w * s) -
        radLow (1 - τ) * (1 - straighten τ) * w * Real.sin (θb + w * s) +
        1 / 32 * straighten τ * Real.sin (θa + γ τ)) * Real.sin (θa + γ τ) -
      (-(radLow τ * (1 - straighten τ) * w * Real.cos (θa - w * s)) +
        radLow (1 - τ) * (1 - straighten τ) * w * Real.cos (θb + w * s) -
        1 / 32 * straighten τ * Real.cos (θa + γ τ)) * Real.cos (θa + γ τ) =
      radLow τ * (1 - straighten τ) * w * Real.cos (θa - w * s - (θa + γ τ)) -
        radLow (1 - τ) * (1 - straighten τ) * w * Real.cos (θb + w * s - (θa + γ τ)) +
        1 / 32 * straighten τ := by
    rw [Real.cos_sub (θa - w * s) (θa + γ τ), Real.cos_sub (θb + w * s) (θa + γ τ)]
    linear_combination 1 / 32 * straighten τ * Real.sin_sq_add_cos_sq (θa + γ τ)
  rw [key]
  have hwc : 0 < w * Real.cos (w * s) := mul_pos hw hs
  rcases le_total τ (1 / 2) with h | h
  · rw [radLow_of_ge (τ := 1 - τ) (by linarith)]
    rcases le_total τ (3 / 8) with h' | h'
    · rw [hγ0 τ h', show θa - w * s - (θa + 0) = -(w * s) by ring, Real.cos_neg]
      have := radLow_mul_mul_add_straighten_pos h' hwc
      linarith
    · rw [radLow_of_ge h', straighten_of_mem (by linarith) (by linarith)]
      norm_num
  · rw [radLow_of_ge (τ := τ) (by linarith)]
    rcases le_total (5 / 8) τ with h' | h'
    · rw [hγ1 τ h', show θb + w * s - (θa + (θb - θa + Real.pi + 2 * Real.pi * k)) =
          w * s - Real.pi - (k : ℝ) * (2 * Real.pi) by ring,
        Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi]
      have := radLow_mul_mul_add_straighten_pos (τ := 1 - τ) (by linarith) hwc
      rw [straighten_one_sub] at this
      linarith
    · rw [radLow_of_ge (τ := 1 - τ) (by linarith), straighten_of_mem (by linarith) (by linarith)]
      norm_num

/-- For `τ` in `(-1/32, 33/32)` the standard band is an immersion: its height has a positive
derivative along the band, and its cross-sections are horizontal curves of nonzero velocity. -/
theorem injective_fderiv_canonBand_of_mem (hw : 0 < w) (hγ : IsTwistAngle θa θb γ) {τ s : ℝ}
    (h0 : -(1 / 32) < τ) (h1 : τ < 33 / 32) (hs : 0 < Real.cos (w * s)) :
    Function.Injective (fderiv ℝ (canonBand θa θb w n g γ) (τ, s)) := by
  refine injective_fderiv_of_height
    ((contDiff_canonBand θa θb w n g hγ.1).differentiable (by simp) _) (slabStep_pos n).ne'
    (by simpa using hasDerivAt_canonHeight (n := n) (g := g) h0 h1)
    (by simpa using hasDerivAt_const s (canonHeight n g τ))
    (hasDerivAt_canonBand_zero θa θb w n g γ τ s) (hasDerivAt_canonBand_one θa θb w n g γ τ s) ?_
  by_contra hq
  rw [not_or, not_not, not_not] at hq
  have := canonBand_cross_pos hw hγ τ hs
  rw [hq.1, hq.2] at this
  simp at this

/-- **The standard band is an immersion** at every point at which the arcs of circles at its
ends are shorter than a half circle. -/
theorem injective_fderiv_canonBand (hw : 0 < w) (hγ : IsTwistAngle θa θb γ) (τ : ℝ) {s : ℝ}
    (hs : 0 < Real.cos (w * s)) :
    Function.Injective (fderiv ℝ (canonBand θa θb w n g γ) (τ, s)) := by
  rcases lt_or_ge τ (1 / 16) with h | h
  · exact injective_fderiv_canonBand_of_lt hw.ne' hγ.1 h s
  rcases lt_or_ge (15 / 16) τ with h' | h'
  · exact injective_fderiv_canonBand_of_gt hw.ne' hγ.1 h' s
  · exact injective_fderiv_canonBand_of_mem hw hγ (by linarith) (by linarith) hs

/-- The standard band of angular half-width less than a quarter turn is an immersion of the
strip `|s| ≤ 1`. -/
theorem injective_fderiv_canonBand_of_abs_le (hw : 0 < w) (hw' : w < Real.pi / 2)
    (hγ : IsTwistAngle θa θb γ) (τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    Function.Injective (fderiv ℝ (canonBand θa θb w n g γ) (τ, s)) := by
  obtain ⟨hs0, hs1⟩ := abs_le.1 hs
  exact injective_fderiv_canonBand hw hγ τ
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)

/-! ### The standard rectangles of a matching are immersions -/

section ModelArcs

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ}

/-- The angular half-width of standard framed points, of which there are at least two, is less
than a quarter turn. -/
theorem IsStdAngles.lt_pi_div_two (hθ : IsStdAngles θ w) (hn : 0 < n) : w < Real.pi / 2 := by
  have h0 : (⟨0, by omega⟩ : Fin (2 * n)) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  have h1 := hθ.gap _ _ h0
  have h2 := hθ.wrap ⟨0, by omega⟩ ⟨1, by omega⟩
  linarith

/-- The `j`-th pair of a matching is numbered by its smaller point. -/
theorem pairLo_lt (m : Matching n) (j : Fin n) : pairLo m j < m.1 (pairLo m j) :=
  (Classical.choose_spec (exists_pairs m)).2.1 j

/-- The standard rectangles are smooth maps as soon as the twist angles of the smaller points
of the pairs are smooth. -/
theorem contDiff_modelArcs_of_lt (θ : Fin (2 * n) → ℝ) (w : ℝ) (m : Matching n)
    {γ : Fin (2 * n) → ℝ → ℝ} (hγ : ∀ g, g < m.1 g → ContDiff ℝ ∞ (γ g)) (j : Fin n) :
    ContDiff ℝ ∞ (modelArcs θ w m γ j) :=
  contDiff_canonBand_comp (X := ℝ × ℝ) _ _ w n _ (Γ := fun _ => γ (pairLo m j))
    ((hγ _ (pairLo_lt m j)).comp contDiff_snd)
    (contDiff_const.add (contDiff_const.mul contDiff_fst)) contDiff_snd

/-- The standard rectangles of a matching are smooth on the rectangle of their parameters. -/
theorem contMDiffOn_modelArcs (m : Matching n) {γ : Fin (2 * n) → ℝ → ℝ}
    (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g)) (j : Fin n) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) ∞ (modelArcs θ w m γ j) (Icc 0 1 ×ˢ Icc (-1) 1) :=
  (contDiff_modelArcs_of_lt θ w m (fun g hg => (hγ g hg).1) j).contMDiff.contMDiffOn

/-- **The standard rectangles of a matching are immersions** of the strip `|t| ≤ 1`, whatever
the twist angles are. -/
theorem injective_fderiv_modelArcs (hθ : IsStdAngles θ w) (m : Matching n)
    {γ : Fin (2 * n) → ℝ → ℝ} (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g))
    (j : Fin n) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    Function.Injective (fderiv ℝ (modelArcs θ w m γ j) p) := by
  have hj := pairLo_lt m j
  have hA : HasFDerivAt (fun q : ℝ × ℝ => (-(3 / 8 : ℝ) + 7 / 4 * q.1, q.2))
      (((7 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((hasFDerivAt_fst.const_mul (7 / 4 : ℝ)).const_add _).prodMk hasFDerivAt_snd
  have hF : DifferentiableAt ℝ (canonBand (θ (pairLo m j)) (θ (m.1 (pairLo m j))) w n
      (pairLo m j) (γ (pairLo m j))) (-(3 / 8 : ℝ) + 7 / 4 * p.1, p.2) :=
    (contDiff_canonBand _ _ w n _ (hγ _ hj).1).differentiable (by simp) _
  have hc : HasFDerivAt (modelArcs θ w m γ j) _ p := hF.hasFDerivAt.comp p hA
  rw [hc.fderiv, ContinuousLinearMap.coe_comp]
  refine (injective_fderiv_canonBand_of_abs_le hθ.pos (hθ.lt_pi_div_two (Fin.pos j)) (hγ _ hj)
    _ hp).comp fun u v huv => ?_
  have h1 : (7 / 4 : ℝ) * u.1 = 7 / 4 * v.1 := by simpa using congrArg Prod.fst huv
  have h2 : u.2 = v.2 := by simpa using congrArg Prod.snd huv
  exact Prod.ext (by linarith) h2

/-- The differentials of the standard rectangles of a matching, within the rectangle of their
parameters, are injective. -/
theorem injective_mfderivWithin_modelArcs (hθ : IsStdAngles θ w) (m : Matching n)
    {γ : Fin (2 * n) → ℝ → ℝ} (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g))
    (j : Fin n) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) (modelArcs θ w m γ j)
      (Icc 0 1 ×ˢ Icc (-1) 1) p) := by
  have hd : DifferentiableAt ℝ (modelArcs θ w m γ j) p :=
    (contDiff_modelArcs_of_lt θ w m (fun g hg => (hγ g hg).1) j).differentiable (by simp) p
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) p hp
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv hu hd]
  exact injective_fderiv_modelArcs hθ m hγ j (abs_le.2 hp.2)

end ModelArcs

end RelKauffmanCylinder

end Skein
