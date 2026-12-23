/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CurlShears

/-!
# The first leg of the passage of a curl through the wall

A curl (`Skein.KRel.IsCurl`) placed at `dL`, on the left of the wall `x = 0`, is first moved
towards the wall and flattened near its first turning point: along this first leg the first
coordinate of the strand at the parameter `x` of the window is a convex combination of
`dL + X (x - dL)` and of `Skein.KRel.flatFst X sE rf (-δ₁) (-δf) (σ x)`, where `σ` is the
parameter of the curl after the translation.  This file shows that the strand crosses the wall
once and transversally along the whole leg, beyond the second turning point.

## Main results

* `Skein.KRel.IsCurl.firstLeg_zeros`: every convex combination of the two first coordinates has
  a positive derivative at its zeros and at most one zero, and at the zero of the flattened
  curl the height is above the height of the second turning point.
-/

open scoped ContDiff Topology
open Set

namespace Skein.KRel

variable {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ}

/-- A convex combination of two negative numbers is negative. -/
theorem combo_neg {a b u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : a < 0) (hb : b < 0) :
    (1 - u) * a + u * b < 0 := by
  have h := convex_Iio (0 : ℝ) (mem_Iio.2 ha) (mem_Iio.2 hb) (sub_nonneg.2 hu.2) hu.1 (by ring)
  simpa only [smul_eq_mul, mem_Iio] using h

/-- **Zeros along the first leg.**  Let `σ` be the parameter of the curl after the translation
which brings the first turning point to `-δ₁`.  For every `u ∈ [0, 1]` the convex combination
of the first coordinates `dL + X (x - dL)` of the curl at `dL` and
`flatFst X sE rf (-δ₁) (-δf) (σ x)` of the flattened curl near the wall has a positive derivative
at its zeros and at most one zero; and at the zero of the flattened curl the height is above the
height of the second turning point.

Up to the second turning point both functions are negative; beyond it the flattening has not
moved the curl and both functions increase. -/
theorem IsCurl.firstLeg_zeros (hc : IsCurl X Y Z sE sW ρ) {dL δ₁ δf rf sa sb : ℝ}
    (hdL : dL + 2 < 0) (hsa : sa < sE) (hsb : sW < sb) (hZ : StrictMonoOn Z (Icc sa sb))
    (hδf : 0 < δf) (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ < 1) (hδb : δ₁ < X sb - X sE) (hrf : 0 < rf)
    (hrρ : 2 * rf ≤ ρ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ x, 0 < deriv σ x)
    (hσB : ∀ x, |x - dL| ≤ 3 → σ x = x - dL) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∀ x, (1 - u) * (dL + X (x - dL)) + u * flatFst X sE rf (-δ₁) (-δf) (σ x) = 0 →
      0 < deriv (fun x => (1 - u) * (dL + X (x - dL)) +
        u * flatFst X sE rf (-δ₁) (-δf) (σ x)) x) ∧
    (∀ x x', (1 - u) * (dL + X (x - dL)) + u * flatFst X sE rf (-δ₁) (-δf) (σ x) = 0 →
      (1 - u) * (dL + X (x' - dL)) + u * flatFst X sE rf (-δ₁) (-δf) (σ x') = 0 → x = x') ∧
    ∀ x, flatFst X sE rf (-δ₁) (-δf) (σ x) = 0 → Z sW < Z (x - dL) := by
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσ'
  have hσW : σ (dL + sW) = sW := by
    rw [hσB _ (by rw [add_sub_cancel_left]; exact hc.abs_sW_lt.le.trans (by norm_num))]
    ring
  have hzone : sE + 2 * rf < sW := by linarith [hc.zones.2.1, hc.radius_pos]
  have hXE : X sE ≤ 2 := (abs_le.1 (hc.abs_fst_le sE hc.abs_sE_lt.le)).2
  -- up to the second turning point both functions are negative
  have hQ₀ : ∀ x, x ≤ dL + sW → dL + X (x - dL) < 0 := fun x hx => by
    have := hc.fst_le_fst_sE (s := x - dL) (by linarith)
    linarith
  have hQ₁ : ∀ x, x ≤ dL + sW → flatFst X sE rf (-δ₁) (-δf) (σ x) < 0 := fun x hx => by
    have h1 : σ x ≤ sW := hσW ▸ hσm.monotone hx
    have h2 := hc.fst_le_fst_sE h1
    exact combo_neg (bumpCut_mem_Icc rf (2 * rf) (σ x - sE)) (by linarith) (by linarith)
  -- beyond it the flattening has not moved the curl
  have hσr : ∀ x, dL + sW < x → sW < σ x := fun x hx => hσW ▸ hσm hx
  have hQ₁r : ∀ x, dL + sW < x →
      flatFst X sE rf (-δ₁) (-δf) (σ x) = X (σ x) - X sE + -δ₁ := fun x hx =>
    flatFst_of_le_abs hrf (le_abs.2 (Or.inl (by linarith [hσr x hx])))
  have hright : ∀ x, (1 - u) * (dL + X (x - dL)) + u * flatFst X sE rf (-δ₁) (-δf) (σ x) = 0 →
      dL + sW < x := fun x hx => by
    by_contra h
    exact (combo_neg hu (hQ₀ x (not_lt.1 h)) (hQ₁ x (not_lt.1 h))).ne hx
  -- the derivative of the combination beyond the second turning point
  have hX : ∀ s, HasDerivAt X (deriv X s) s := fun s =>
    (hc.contDiff_fst.differentiable (by simp) s).hasDerivAt
  have hd : ∀ x, HasDerivAt (fun x => (1 - u) * (dL + X (x - dL)) + u * (X (σ x) - X sE + -δ₁))
      ((1 - u) * deriv X (x - dL) + u * (deriv X (σ x) * deriv σ x)) x := fun x => by
    have h1 : HasDerivAt (fun x => X (x - dL)) (deriv X (x - dL)) x :=
      (hX (x - dL)).comp_sub_const x dL
    have h2 : HasDerivAt (fun x => X (σ x)) (deriv X (σ x) * deriv σ x) x :=
      (hX (σ x)).comp x (hσ.differentiable (by simp) x).hasDerivAt
    exact ((h1.const_add dL).const_mul (1 - u)).add
      (((h2.sub_const (X sE)).add_const (-δ₁)).const_mul u)
  have hpos : ∀ x, dL + sW < x →
      0 < (1 - u) * deriv X (x - dL) + u * (deriv X (σ x) * deriv σ x) := fun x hx => by
    have h1 : 0 < deriv X (x - dL) := hc.deriv_pos_right _ (by linarith)
    have h2 : 0 < deriv X (σ x) * deriv σ x := mul_pos (hc.deriv_pos_right _ (hσr x hx)) (hσ' x)
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using h1
    · have := mul_nonneg (sub_nonneg.2 hu.2) h1.le
      have := mul_pos hu0 h2
      linarith
  refine ⟨fun x hx => ?_, fun x x' hx hx' => ?_, fun x hx => ?_⟩
  · have hxr := hright x hx
    have heq : (fun x => (1 - u) * (dL + X (x - dL)) +
        u * flatFst X sE rf (-δ₁) (-δf) (σ x)) =ᶠ[𝓝 x]
        fun x => (1 - u) * (dL + X (x - dL)) + u * (X (σ x) - X sE + -δ₁) := by
      filter_upwards [isOpen_Ioi.mem_nhds hxr] with x' hx'
      rw [hQ₁r x' hx']
    rw [heq.deriv_eq, (hd x).deriv]
    exact hpos x hxr
  · have hxr := hright x hx
    have hxr' := hright x' hx'
    have hmono : StrictMonoOn
        (fun x => (1 - u) * (dL + X (x - dL)) + u * (X (σ x) - X sE + -δ₁)) (Ioi (dL + sW)) :=
      strictMonoOn_of_deriv_pos (convex_Ioi _)
        (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy => by
          rw [interior_Ioi] at hy
          rw [(hd y).deriv]
          exact hpos y hy
    refine hmono.injOn hxr hxr' ?_
    rw [← hQ₁r x hxr, ← hQ₁r x' hxr', hx, hx']
  · have hxr : dL + sW < x := by
      by_contra h
      exact (hQ₁ x (not_lt.1 h)).ne hx
    have hsW := hσr x hxr
    rw [hQ₁r x hxr] at hx
    -- the parameter of the zero lies before `sb`
    have hsb' : σ x < sb := by
      by_contra h
      have := hc.strictMonoOn_Ici.monotoneOn (mem_Ici.2 hsb.le) (mem_Ici.2 hsW.le) (not_lt.1 h)
      linarith
    -- and it is the parameter of the window
    have h3 : x - dL ≤ 3 := by
      by_contra h
      have h4 : σ (dL + 3) < σ x := hσm (by linarith)
      rw [hσB (dL + 3) (by rw [add_sub_cancel_left]; norm_num)] at h4
      have h5 : X (σ x) = σ x :=
        (hc.eq_of_two_le_abs (σ x) (le_abs.2 (Or.inl (by linarith)))).1
      linarith
    have hσx : σ x = x - dL :=
      hσB x (abs_le.2 ⟨by linarith [(abs_lt.1 hc.abs_sW_lt).1], h3⟩)
    rw [← hσx]
    exact hZ ⟨by linarith [hc.sE_lt_sW], hsb.le⟩ ⟨by linarith [hc.sE_lt_sW], hsb'.le⟩ hsW
