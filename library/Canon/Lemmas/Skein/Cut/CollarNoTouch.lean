/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.BoundaryTangle
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-!
# Two half bands of a strip which meet in their ends do not touch the edge there

Let two immersed rectangles of the strip `ℝ × [-1, 1]` meet only in points of their ends
`t = 0`.  This file shows that a common interior point of the two ends is not on the edge of the
strip: at a point of the edge the end of a rectangle is tangent to the edge, the rectangle fills
one side of its end near the point, and so do both rectangles, which then meet off their ends.

## Main results

* `Skein.eventually_exists_mem_bandRect_eq_add_smul`: an immersed rectangle of the strip whose
  end touches the edge of the strip at an interior point of the end contains the points of the
  strip just below the point of contact, off its end.
* `Skein.abs_snd_lt_one_of_meet`: two immersed rectangles of the strip which meet only in their
  ends have no common interior point of their ends on the edge of the strip.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein

/-- A real function which vanishes at `0` with a positive derivative is positive at the small
positive numbers. -/
theorem eventually_pos_of_hasDerivAt_zero {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (hd : 0 < d) (h0 : f 0 = 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε := by
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), 0 < slope f 0 ε :=
    (hasDerivAt_iff_tendsto_slope.mp hf).eventually (eventually_gt_nhds hd)
  filter_upwards [h1.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx),
    self_mem_nhdsWithin] with ε hε hpos
  exact pos_of_slope_pos hpos hε h0

/-- Let `θ` be a smooth map of the rectangle into the strip `ℝ × [-1, 1]` whose end `t = 0`
touches the edge `e = ± 1` of the strip at the parameter `s`, an interior point of the end at
which the differential of `θ` is injective.  Then the points of the strip just below the point
of contact are points of the rectangle off its end. -/
theorem eventually_exists_mem_bandRect_eq_add_smul {θ : ℝ × ℝ → ℝ × ℝ}
    (hθ : ContDiffOn ℝ ∞ θ bandRect) (hle : ∀ p ∈ bandRect, |(θ p).2| ≤ 1) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hd : Injective (fderivWithin ℝ θ bandRect (0, s))) {e : ℝ}
    (he : e = 1 ∨ e = -1) (h : (θ (0, s)).2 = e) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ p ∈ bandRect, 0 < p.1 ∧ θ p = θ (0, s) + ε • ((0 : ℝ), -e) := by
  obtain ⟨g, hg, hgθ⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn θ hθ
  have hmem : ((0 : ℝ), s) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs.1.le, hs.2.le⟩
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have heabs : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  -- the extension has the differential of `θ` at the point
  have hfd : fderiv ℝ g (0, s) = fderivWithin ℝ θ bandRect (0, s) := by
    have hu : UniqueDiffWithinAt ℝ bandRect ((0 : ℝ), s) :=
      (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) _ hmem
    rw [← (hg.differentiable (by simp) _).fderivWithin hu]
    exact fderivWithin_congr (fun q hq => hgθ q hq) (hgθ _ hmem)
  have hLinj : Injective (fderiv ℝ g (0, s)) := by
    rw [hfd]
    exact hd
  have hgd : HasStrictFDerivAt g (fderiv ℝ g (0, s)) (0, s) :=
    hg.contDiffAt.hasStrictFDerivAt (by simp)
  have hgs : g (0, s) = θ (0, s) := hgθ _ hmem
  -- the height, with the sign of the edge
  have hφ : HasFDerivAt (fun q : ℝ × ℝ => e * (g q).2)
      (e • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g (0, s))) (0, s) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (0, s) hgd.hasFDerivAt).const_mul e
  have hφle : ∀ q ∈ bandRect, e * (g q).2 ≤ 1 := by
    intro q hq
    rw [hgθ q hq]
    calc e * (θ q).2 ≤ |e * (θ q).2| := le_abs_self _
      _ = |(θ q).2| := by rw [abs_mul, heabs, one_mul]
      _ ≤ 1 := hle q hq
  have hφ0 : e * (g (0, s)).2 = 1 := by rw [hgs, h, hee]
  -- the end is tangent to the edge
  have ha : (fderiv ℝ g (0, s) (0, 1)).2 = 0 := by
    have h1 : HasDerivAt (fun σ : ℝ => e * (g (0, σ)).2)
        ((e • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g (0, s))) (0, 1)) s :=
      hφ.comp_hasDerivAt s ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))
    have h2 : IsLocalMax (fun σ : ℝ => e * (g (0, σ)).2) s := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ
      rw [hφ0]
      exact hφle (0, σ) ⟨⟨le_rfl, zero_le_one⟩, hσ.1.le, hσ.2.le⟩
    have h3 := h2.hasDerivAt_eq_zero h1
    simpa [he0] using h3
  -- the rectangle leaves the edge
  have hb : e * (fderiv ℝ g (0, s) (1, 0)).2 < 0 := by
    have h1 : HasDerivAt (fun t : ℝ => e * (g (t, s)).2 - 1)
        ((e • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g (0, s))) (1, 0)) 0 :=
      (hφ.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk
        (hasDerivAt_const (0 : ℝ) s))).sub_const 1
    have h2 : (e • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g (0, s))) (1, 0) =
        e * (fderiv ℝ g (0, s) (1, 0)).2 := by
      simp
    rw [h2] at h1
    rcases lt_trichotomy (e * (fderiv ℝ g (0, s) (1, 0)).2) 0 with h3 | h3 | h3
    · exact h3
    · -- the differential would not be injective
      exfalso
      have hb2 : (fderiv ℝ g (0, s) (1, 0)).2 = 0 := by
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact absurd h4 he0
        · exact h4
      have h5 : fderiv ℝ g (0, s) ((fderiv ℝ g (0, s) (0, 1)).1, -(fderiv ℝ g (0, s) (1, 0)).1) =
          0 := by
        have h6 : (((fderiv ℝ g (0, s) (0, 1)).1, -(fderiv ℝ g (0, s) (1, 0)).1) : ℝ × ℝ) =
            (fderiv ℝ g (0, s) (0, 1)).1 • ((1 : ℝ), (0 : ℝ)) +
              (-(fderiv ℝ g (0, s) (1, 0)).1) • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [h6, map_add, map_smul, map_smul]
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, hb2, ha]
          ring
      have h7 := hLinj (h5.trans (map_zero _).symm)
      have h8 : (fderiv ℝ g (0, s) (0, 1)).1 = 0 := congrArg Prod.fst h7
      have h9 : fderiv ℝ g (0, s) (0, 1) = 0 := Prod.ext h8 ha
      have h10 := hLinj (h9.trans (map_zero _).symm)
      exact one_ne_zero (congrArg Prod.snd h10)
    · -- the rectangle would leave the strip
      exfalso
      have h4 := eventually_pos_of_hasDerivAt_zero h1 h3 (by simp [hφ0])
      obtain ⟨t, ht, ht1⟩ := (h4.and (Ioc_mem_nhdsGT zero_lt_one)).exists
      have h5 := hφle (t, s) ⟨⟨ht1.1.le, ht1.2⟩, hs.1.le, hs.2.le⟩
      linarith
  -- the local inverse of the extension
  have hsurj : Surjective (fderiv ℝ g (0, s)) :=
    LinearMap.injective_iff_surjective.mp hLinj
  set L' : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofBijective (fderiv ℝ g (0, s))
    (LinearMap.ker_eq_bot.2 hLinj) (LinearMap.range_eq_top.2 hsurj) with hL'
  have hcoe : (L' : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ g (0, s) :=
    ContinuousLinearMap.ext fun x => rfl
  have hgd' : HasStrictFDerivAt g (L' : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, s) := by
    rw [hcoe]
    exact hgd
  have hinv := hgd'.to_localInverse
  have himg := hgd'.localInverse_apply_image
  have hright := hgd'.eventually_right_inverse
  set hloc : ℝ × ℝ → ℝ × ℝ := hgd'.localInverse g L' (0, s) with hlocdef
  -- the segment below the point of contact
  have hγ : HasDerivAt (fun ε : ℝ => g (0, s) + ε • ((0 : ℝ), -e)) ((0 : ℝ), -e) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), -e)).const_add (g (0, s))
    simpa using h1
  have hγ0 : g (0, s) + (0 : ℝ) • ((0 : ℝ), -e) = g (0, s) := by simp
  have hcomp : HasDerivAt (fun ε : ℝ => hloc (g (0, s) + ε • ((0 : ℝ), -e)))
      (L'.symm ((0 : ℝ), -e)) 0 := by
    have h1 : HasFDerivAt hloc (L'.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ)
        (g (0, s) + (0 : ℝ) • ((0 : ℝ), -e)) := by
      rw [hγ0]
      exact hinv.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hγ
  have hw : 0 < (L'.symm ((0 : ℝ), -e)).1 := by
    have h1 : fderiv ℝ g (0, s) (L'.symm ((0 : ℝ), -e)) = ((0 : ℝ), -e) := by
      rw [← hcoe]
      exact L'.apply_symm_apply _
    have h2 : (L'.symm ((0 : ℝ), -e) : ℝ × ℝ) =
        (L'.symm ((0 : ℝ), -e)).1 • ((1 : ℝ), (0 : ℝ)) +
          (L'.symm ((0 : ℝ), -e)).2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [h2, map_add, map_smul, map_smul] at h1
    have h3 := congrArg Prod.snd h1
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ha, mul_zero, add_zero] at h3
    by_contra hneg
    rw [not_lt] at hneg
    have h4 : 0 ≤ (L'.symm ((0 : ℝ), -e)).1 * (e * (fderiv ℝ g (0, s) (1, 0)).2) :=
      mul_nonneg_of_nonpos_of_nonpos hneg hb.le
    have h5 : (L'.symm ((0 : ℝ), -e)).1 * (e * (fderiv ℝ g (0, s) (1, 0)).2) = -1 := by
      calc (L'.symm ((0 : ℝ), -e)).1 * (e * (fderiv ℝ g (0, s) (1, 0)).2)
          = e * ((L'.symm ((0 : ℝ), -e)).1 * (fderiv ℝ g (0, s) (1, 0)).2) := by ring
        _ = e * -e := by rw [h3]
        _ = -1 := by rw [mul_neg, hee]
    linarith
  -- near the point of contact, the points of the segment are points of the rectangle
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (hloc (g (0, s) + ε • ((0 : ℝ), -e))).1 := by
    have h1 : HasDerivAt (fun ε : ℝ => (hloc (g (0, s) + ε • ((0 : ℝ), -e))).1)
        (L'.symm ((0 : ℝ), -e)).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    refine eventually_pos_of_hasDerivAt_zero h1 hw ?_
    rw [hγ0, himg]
  have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      hloc (g (0, s) + ε • ((0 : ℝ), -e)) ∈ Iio (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1 := by
    have h1 : ContinuousAt (fun ε : ℝ => hloc (g (0, s) + ε • ((0 : ℝ), -e))) 0 :=
      hcomp.continuousAt
    have h2 : (Iio (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1) ∈
        𝓝 (hloc (g (0, s) + (0 : ℝ) • ((0 : ℝ), -e))) := by
      rw [hγ0, himg]
      exact (isOpen_Iio.prod isOpen_Ioo).mem_nhds ⟨show (0 : ℝ) < 1 from zero_lt_one, hs⟩
    exact nhdsWithin_le_nhds (h1 h2)
  have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g (hloc (g (0, s) + ε • ((0 : ℝ), -e))) =
      g (0, s) + ε • ((0 : ℝ), -e) := by
    have h1 : ContinuousAt (fun ε : ℝ => g (0, s) + ε • ((0 : ℝ), -e)) 0 := hγ.continuousAt
    have h2 : ∀ᶠ y in 𝓝 (g (0, s) + (0 : ℝ) • ((0 : ℝ), -e)), g (hloc y) = y := by
      rw [hγ0]
      exact hright
    exact nhdsWithin_le_nhds (h1.eventually h2)
  filter_upwards [e1, e2, e3] with ε h1 h2 h3
  have hp : hloc (g (0, s) + ε • ((0 : ℝ), -e)) ∈ bandRect :=
    ⟨⟨h1.le, (mem_Iio.1 h2.1).le⟩, h2.2.1.le, h2.2.2.le⟩
  exact ⟨_, hp, h1, by rw [← hgθ _ hp, h3, hgs]⟩

/-- **Two half bands which meet in their ends do not touch the edge there.**  Let `θ`, `θ'` be
smooth maps of the rectangle into the strip `ℝ × [-1, 1]` with injective differential, which
meet only in points of their ends `t = 0`.  If an interior point of the end of `θ` is an
interior point of the end of `θ'`, it is not on the edge of the strip. -/
theorem abs_snd_lt_one_of_meet {θ θ' : ℝ × ℝ → ℝ × ℝ}
    (hθ : ContDiffOn ℝ ∞ θ bandRect) (hθ' : ContDiffOn ℝ ∞ θ' bandRect)
    (hd : ∀ p ∈ bandRect, Injective (fderivWithin ℝ θ bandRect p))
    (hd' : ∀ p ∈ bandRect, Injective (fderivWithin ℝ θ' bandRect p))
    (hle : ∀ p ∈ bandRect, |(θ p).2| ≤ 1) (hle' : ∀ p ∈ bandRect, |(θ' p).2| ≤ 1)
    (hmeet : ∀ p ∈ bandRect, ∀ p' ∈ bandRect, θ p = θ' p' → p.1 = 0 ∧ p'.1 = 0)
    {s s' : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (hs' : s' ∈ Ioo (-1 : ℝ) 1)
    (h : θ (0, s) = θ' (0, s')) : |(θ (0, s)).2| < 1 := by
  have hmem : ((0 : ℝ), s) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs.1.le, hs.2.le⟩
  have hmem' : ((0 : ℝ), s') ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs'.1.le, hs'.2.le⟩
  by_contra hcon
  have habs : |(θ (0, s)).2| = 1 := le_antisymm (hle _ hmem) (not_lt.1 hcon)
  obtain ⟨e, he, hval⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (θ (0, s)).2 = e := by
    rcases (abs_eq zero_le_one).1 habs with h1 | h1
    · exact ⟨1, Or.inl rfl, h1⟩
    · exact ⟨-1, Or.inr rfl, h1⟩
  have ev := eventually_exists_mem_bandRect_eq_add_smul hθ hle hs (hd _ hmem) he hval
  have ev' := eventually_exists_mem_bandRect_eq_add_smul hθ' hle' hs' (hd' _ hmem') he
    (by rw [← h]; exact hval)
  obtain ⟨ε, ⟨p, hp, hp0, hpε⟩, ⟨p', hp', -, hpε'⟩⟩ := (ev.and ev').exists
  exact hp0.ne' (hmeet p hp p' hp' (by rw [hpε, hpε', h])).1

end Skein
