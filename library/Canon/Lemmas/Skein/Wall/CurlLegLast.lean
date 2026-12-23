/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CurlShears

/-!
# Zeros along the last leg of the passage of a curl through the wall

On the last leg of its passage through the wall of a wall chart, a curl whose second turning
point has been brought close to the wall on its right, and flattened there
(`Skein.KRel.flatFst`), is moved to its final place on the right of the wall.  Along the convex
combinations of the first coordinates of the two positions, the strand meets the wall in one
point only, transversally: this is the analysis which the wall isotopy along the last leg
uses.

## Main results

* `Skein.KRel.IsCurl.lastLeg_zeros`: every convex combination of the first coordinate of the
  flattened curl near the wall and of the first coordinate of the curl on the right of the wall
  has positive derivative at its zeros and at most one zero; the zero of the flattened curl has
  its height below the height of the first turning point.
-/

open scoped ContDiff Topology
open Set

namespace Skein.KRel

variable {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ}

/-- **Zeros along the last leg.**  `σ` is the parameter of the curl after the translation which
brings the second turning point to `δ₁`, and `σ'` after the translation to `dR`.  For every
`u ∈ [0, 1]` the convex combination of the first coordinates of the flattened curl near the wall
and of the curl at `dR` has positive derivative at its zeros and at most one zero; and at the
zero of the first coordinate of the flattened curl the height is below the height of the first
turning point.

From the first turning point on both functions are positive; before it the flattening has not
touched the curve, and both functions increase. -/
theorem IsCurl.lastLeg_zeros (hc : IsCurl X Y Z sE sW ρ) {dL dR δ₁ δf rf sa sb : ℝ}
    (hdR : 2 < dR) (hsa : sa < sE) (hsb : sW < sb) (hZ : StrictMonoOn Z (Icc sa sb))
    (hδf : 0 < δf) (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ < 1) (hδa : δ₁ < X sW - X sa) (hrf : 0 < rf)
    (hrρ : 2 * rf ≤ ρ) {σ σ' : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσd : ∀ x, 0 < deriv σ x)
    (hσB : ∀ x, |x - dL| ≤ 3 → σ x = x - dL) (hσ' : ContDiff ℝ ∞ σ')
    (hσ'd : ∀ x, 0 < deriv σ' x) (hσ'B : ∀ x, |x - dL| ≤ 3 → σ' x = x - dL) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (∀ x, (1 - u) * flatFst X sW rf δ₁ δf (σ x) + u * (dR + X (σ' x)) = 0 →
      0 < deriv (fun x => (1 - u) * flatFst X sW rf δ₁ δf (σ x) + u * (dR + X (σ' x))) x) ∧
    (∀ x x', (1 - u) * flatFst X sW rf δ₁ δf (σ x) + u * (dR + X (σ' x)) = 0 →
      (1 - u) * flatFst X sW rf δ₁ δf (σ x') + u * (dR + X (σ' x')) = 0 → x = x') ∧
    ∀ x, flatFst X sW rf δ₁ δf (σ x) = 0 → Z (x - dL) < Z sE := by
  -- a convex combination of two positive numbers is positive
  have combo : ∀ {v a b : ℝ}, v ∈ Icc (0 : ℝ) 1 → 0 < a → 0 < b → 0 < (1 - v) * a + v * b := by
    intro v a b hv ha hb
    rcases le_or_gt v (1 / 2) with h | h
    · have h1 : 0 < (1 - v) * a := mul_pos (by linarith) ha
      have h2 : 0 ≤ v * b := mul_nonneg hv.1 hb.le
      linarith
    · have h1 : 0 ≤ (1 - v) * a := mul_nonneg (by linarith [hv.2]) ha.le
      have h2 : 0 < v * b := mul_pos (by linarith) hb
      linarith
  have hsE := abs_lt.1 hc.abs_sE_lt
  have hEW := hc.sE_lt_sW
  -- the two changes of the parameter increase and take `dL + sE` to `sE`
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσd
  have hσ'm : StrictMono σ' := strictMono_of_deriv_pos hσ'd
  have hE3 : |dL + sE - dL| ≤ 3 := by
    rw [add_sub_cancel_left, abs_le]
    constructor <;> linarith
  have hσE : σ (dL + sE) = sE := by
    rw [hσB _ hE3]
    ring
  have hσ'E : σ' (dL + sE) = sE := by
    rw [hσ'B _ hE3]
    ring
  -- from `dL + sE` on both functions are positive
  have hQ4pos : ∀ x, dL + sE ≤ x → 0 < flatFst X sW rf δ₁ δf (σ x) := by
    intro x hx
    have hs : sE ≤ σ x := by
      rw [← hσE]
      exact hσm.monotone hx
    have h1 : 0 < X (σ x) - X sW + δ₁ := by linarith [hc.fst_sW_le_fst hs]
    have h2 := combo (bumpCut_mem_Icc rf (2 * rf) (σ x - sW)) h1 hδf
    rw [flatFst]
    exact h2
  have hXge : ∀ s, sE ≤ s → -2 ≤ X s := by
    intro s hs
    rcases le_total |s| 2 with h | h
    · exact (abs_le.1 (hc.abs_fst_le s h)).1
    · rw [(hc.eq_of_two_le_abs s h).1]
      linarith
  have hQ5pos : ∀ x, dL + sE ≤ x → 0 < dR + X (σ' x) := by
    intro x hx
    have hs : sE ≤ σ' x := by
      rw [← hσ'E]
      exact hσ'm.monotone hx
    linarith [hXge _ hs]
  -- before `dL + sE` the flattening has not touched the curve
  have hlt : ∀ x, x < dL + sE → σ x < sE ∧ σ' x < sE := fun x hx =>
    ⟨by rw [← hσE]; exact hσm hx, by rw [← hσ'E]; exact hσ'm hx⟩
  have hflat : ∀ x, x < dL + sE → flatFst X sW rf δ₁ δf (σ x) = X (σ x) - X sW + δ₁ := by
    intro x hx
    refine flatFst_of_le_abs hrf ?_
    have h1 := (hlt x hx).1
    have h2 := hc.zones.2.1
    have h3 := hc.radius_pos
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  -- the combination before `dL + sE`
  set G : ℝ → ℝ := fun x => (1 - u) * (X (σ x) - X sW + δ₁) + u * (dR + X (σ' x)) with hG
  have hPG : ∀ x, x < dL + sE →
      (1 - u) * flatFst X sW rf δ₁ δf (σ x) + u * (dR + X (σ' x)) = G x := fun x hx => by
    rw [hflat x hx]
  have hXd : Differentiable ℝ X := hc.contDiff_fst.differentiable (by simp)
  have hσD : Differentiable ℝ σ := hσ.differentiable (by simp)
  have hσ'D : Differentiable ℝ σ' := hσ'.differentiable (by simp)
  have hGd : ∀ x, HasDerivAt G
      ((1 - u) * (deriv X (σ x) * deriv σ x) + u * (deriv X (σ' x) * deriv σ' x)) x := by
    intro x
    have h1 : HasDerivAt (fun x => X (σ x)) (deriv X (σ x) * deriv σ x) x :=
      (hXd (σ x)).hasDerivAt.comp x (hσD x).hasDerivAt
    have h2 : HasDerivAt (fun x => X (σ' x)) (deriv X (σ' x) * deriv σ' x) x :=
      (hXd (σ' x)).hasDerivAt.comp x (hσ'D x).hasDerivAt
    exact (((h1.sub_const (X sW)).add_const δ₁).const_mul (1 - u)).add
      ((h2.const_add dR).const_mul u)
  have hGpos : ∀ x, x < dL + sE →
      0 < (1 - u) * (deriv X (σ x) * deriv σ x) + u * (deriv X (σ' x) * deriv σ' x) :=
    fun x hx => combo hu (mul_pos (hc.deriv_pos_left _ (hlt x hx).1) (hσd x))
      (mul_pos (hc.deriv_pos_left _ (hlt x hx).2) (hσ'd x))
  have hGmono : StrictMonoOn G (Iio (dL + sE)) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio _)
      (fun x _ => (hGd x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Iio] at hx
    rw [(hGd x).deriv]
    exact hGpos x hx
  have hzero : ∀ x, (1 - u) * flatFst X sW rf δ₁ δf (σ x) + u * (dR + X (σ' x)) = 0 →
      x < dL + sE := by
    intro x h0
    by_contra hx
    exact (combo hu (hQ4pos x (not_lt.1 hx)) (hQ5pos x (not_lt.1 hx))).ne' h0
  refine ⟨fun x h0 => ?_, fun x x' h0 h0' => ?_, fun x h0 => ?_⟩
  · have hx := hzero x h0
    have hev : (fun x => (1 - u) * flatFst X sW rf δ₁ δf (σ x) + u * (dR + X (σ' x)))
        =ᶠ[𝓝 x] G := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact hPG y hy
    rw [hev.deriv_eq, (hGd x).deriv]
    exact hGpos x hx
  · have hx := hzero x h0
    have hx' := hzero x' h0'
    rw [hPG x hx] at h0
    rw [hPG x' hx'] at h0'
    exact hGmono.injOn hx hx' (h0.trans h0'.symm)
  · have hx : x < dL + sE := by
      by_contra hx
      exact (hQ4pos x (not_lt.1 hx)).ne' h0
    rw [hflat x hx] at h0
    have hs := (hlt x hx).1
    -- the parameter lies after `sa`
    have hsa' : sa < σ x := by
      by_contra hle
      have := hc.strictMonoOn_Iic.monotoneOn (mem_Iic.2 ((not_lt.1 hle).trans hsa.le))
        (mem_Iic.2 hsa.le) (not_lt.1 hle)
      linarith
    -- and after `-3`, so that it is the parameter of the curl at `dL`
    have h3 : -3 < σ x := by
      by_contra hle
      have h2 : 2 ≤ |σ x| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      have hXeq := (hc.eq_of_two_le_abs _ h2).1
      have hW := (abs_le.1 (hc.abs_fst_le sW hc.abs_sW_lt.le)).1
      linarith
    have hxL : |x - dL| ≤ 3 := by
      have e1 : σ (dL - 3) = -3 := by
        rw [hσB _ (by rw [sub_sub_cancel_left, abs_neg]; norm_num)]
        ring
      have e2 : dL - 3 < x := by
        by_contra hle
        have := hσm.monotone (not_lt.1 hle)
        rw [e1] at this
        linarith
      rw [abs_le]
      constructor <;> linarith
    rw [← hσB x hxL]
    exact hZ ⟨hsa'.le, by linarith⟩ ⟨hsa.le, by linarith⟩ hs

end Skein.KRel
