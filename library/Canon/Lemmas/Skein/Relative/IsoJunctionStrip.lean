/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SameBands.CollarLevels
import Canon.Lemmas.Skein.SubBand
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening a thin band near the upper edge of a strip immersion

Let `ψ` be a strip immersion (`Skein.IsStripImmersion`) which commutes with the translation by
`T > 0` along the strip: the change of parameters between two parametrisations of one annulus.
Near the upper edge the levels of the strip are mapped to graphs over the first coordinate, and
these graphs are stacked in the order of the levels
(`Skein.IsStripImmersion.snd_lt_snd_of_fst_eq`).  So the image of a thin band about a level near
the upper edge can be moved to a band about the middle line of the strip by moving every point
vertically: `Skein.KRel.levelStraighten`.  This file has no manifold in it.

## Main definitions

* `Skein.KRel.stripClamp`: a smooth bounded function which is the identity on `[-3/2, 3/2]`.
* `Skein.KRel.topLevel η t`: the level `1 - η / 2 + η / 8 * t`, for the clamped width `t`.
* `Skein.KRel.liftLevel η c v`: the change of the width variable which moves the band of width
  `c` about the middle line (`v = 0`) to the thin band about the level `1 - η / 2` (`v = 1`).
* `Skein.KRel.levelStraighten ψ η c v`: the map which moves the image under `ψ` of the thin band
  about the level `1 - η / 2` (`v = 0`) vertically to the band of width `c` about the middle
  line (`v = 1`).
* `Skein.KRel.levelSlide ψ η c v`: the map which then moves every point along its level, from the
  first coordinate given by `ψ` (`v = 0`) to the first coordinate of the parameter (`v = 1`).

## Main results

* `Skein.IsStripImmersion.exists_graph_collar`: a collar of the upper edge on which the first
  coordinate increases along the levels and the Jacobian is positive.
* `Skein.IsStripImmersion.snd_lt_snd_of_fst_eq`: on the collar, of two points of the image with
  the same first coordinate the one from the higher level is higher.
* `Skein.KRel.contDiff_levelStraighten`, `Skein.KRel.injective_fderiv_levelStraighten`,
  `Skein.KRel.levelStraighten_injective`: the straightening is smooth, an immersion and injective.
* `Skein.KRel.contDiff_levelSlide`, `Skein.KRel.injective_fderiv_levelSlide`,
  `Skein.KRel.levelSlide_injective`: so is the slide along the levels.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Skein

namespace KRel

/-! ### The clamped width -/

/-- A smooth bounded function of the width variable which is the identity on `[-3/2, 3/2]` and
vanishes outside `[-2, 2]`. -/
def stripClamp (t : ℝ) : ℝ :=
  t * Real.smoothTransition (4 - t ^ 2)

/-- The clamped width is smooth. -/
theorem contDiff_stripClamp : ContDiff ℝ ∞ stripClamp :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))

/-- On `[-3/2, 3/2]` the clamped width is the width. -/
theorem stripClamp_of_abs_le {t : ℝ} (ht : |t| ≤ 3 / 2) : stripClamp t = t := by
  have h1 : t ^ 2 ≤ (3 / 2) ^ 2 := by
    have := abs_le.1 ht
    nlinarith
  rw [stripClamp, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The clamped width is bounded by `2`. -/
theorem abs_stripClamp_le (t : ℝ) : |stripClamp t| ≤ 2 := by
  rw [stripClamp, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  by_cases ht : |t| ≤ 2
  · exact (mul_le_of_le_one_right (abs_nonneg t) (Real.smoothTransition.le_one _)).trans ht
  · have h1 : (2 : ℝ) ^ 2 < t ^ 2 := by
      have := not_le.1 ht
      rw [← sq_abs t]
      nlinarith
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    norm_num

/-- Near a point of `[-1, 1]` the clamped width is the width. -/
theorem stripClamp_eventuallyEq {t : ℝ} (ht : |t| ≤ 1) : stripClamp =ᶠ[𝓝 t] id := by
  have h1 : Ioo (-(3 / 2) : ℝ) (3 / 2) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith [(abs_le.1 ht).1]) (by linarith [(abs_le.1 ht).2])
  filter_upwards [h1] with x hx
  exact stripClamp_of_abs_le (abs_le.2 ⟨hx.1.le, hx.2.le⟩)

/-! ### The levels near the upper edge -/

/-- The level `1 - η / 2 + η / 8 * t` near the upper edge of the strip, for the clamped width
`t`: it stays between `1 - 3 η / 4` and `1 - η / 4`. -/
def topLevel (η t : ℝ) : ℝ :=
  1 - η / 2 + η / 8 * stripClamp t

/-- The level near the upper edge is a smooth function of the width. -/
theorem contDiff_topLevel (η : ℝ) : ContDiff ℝ ∞ (topLevel η) :=
  contDiff_const.add (contDiff_const.mul contDiff_stripClamp)

/-- For a width in `[-3/2, 3/2]` the level near the upper edge is `1 - η / 2 + η / 8 * t`. -/
theorem topLevel_of_abs_le (η : ℝ) {t : ℝ} (ht : |t| ≤ 3 / 2) :
    topLevel η t = 1 - η / 2 + η / 8 * t := by
  rw [topLevel, stripClamp_of_abs_le ht]

/-- The levels near the upper edge lie between `1 - 3 η / 4` and `1 - η / 4`. -/
theorem topLevel_mem {η : ℝ} (hη : 0 < η) (t : ℝ) :
    topLevel η t ∈ Icc (1 - 3 * η / 4) (1 - η / 4) := by
  have h := abs_le.1 (abs_stripClamp_le t)
  constructor
  · rw [topLevel]
    nlinarith [h.1]
  · rw [topLevel]
    nlinarith [h.2]

/-- For `0 < η < 1` the levels near the upper edge lie inside the open strip. -/
theorem abs_topLevel_lt {η : ℝ} (hη : 0 < η) (hη1 : η < 1) (t : ℝ) : |topLevel η t| < 1 := by
  have h := topLevel_mem hη t
  exact abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The levels near the upper edge lie in the collar of size `η` of the upper edge. -/
theorem topLevel_mem_collar {η : ℝ} (hη : 0 < η) (t : ℝ) : topLevel η t ∈ Icc (1 - η) 1 := by
  have h := topLevel_mem hη t
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end KRel

/-! ### The collar of the upper edge -/

namespace IsStripImmersion

variable {ψ : ℝ × ℝ → ℝ × ℝ} {T : ℝ}

/-- **Across the upper edge the second coordinate increases to first order.** -/
theorem fderivWithin_top_pos (hψ : IsStripImmersion ψ) (s : ℝ) :
    0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, 1) (0, 1)).2 := by
  have hp : ((s, 1) : ℝ × ℝ) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := ⟨mem_univ _, by simp⟩
  have hmax : IsLocalMaxOn (fun p => (ψ p).2) (univ ×ˢ Icc (-1 : ℝ) 1) (s, 1) := by
    refine IsMaxOn.localize fun q hq => ?_
    change (ψ q).2 ≤ (ψ (s, 1)).2
    rw [hψ.snd_top]
    exact (abs_le.1 (hψ.abs_snd_le (abs_le.2 hq.2))).2
  set D := fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, 1) with hD
  have h0' : (D (0, -1)).2 ≤ 0 :=
    hmax.hasFDerivWithinAt_nonpos (hψ.hasFDerivWithinAt hp).snd
      (mem_posTangentConeAt_of_segment_subset
        (convex_closedStrip.segment_subset hp ⟨mem_univ _, by simp⟩))
  have h0 : 0 ≤ (D (0, 1)).2 := by
    have e : ((0, -1) : ℝ × ℝ) = -((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [e, map_neg, Prod.snd_neg] at h0'
    linarith
  refine lt_of_le_of_ne h0 fun hne => ?_
  -- otherwise the derivative kills a nonzero vector
  have h1 := hψ.fderivWithin_top_snd s
  rw [← hD] at h1
  have hinj : ∀ v : ℝ × ℝ, D v = 0 → v = 0 := fun v hv =>
    hψ.injective_fderivWithin _ hp (hv.trans (map_zero D).symm)
  have h2 : D ((D (0, 1)).1, -(D (1, 0)).1) = 0 := by
    have e : (((D (0, 1)).1, -(D (1, 0)).1) : ℝ × ℝ) =
        (D (0, 1)).1 • ((1, 0) : ℝ × ℝ) + (-(D (1, 0)).1) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, h1, ← hne]
      ring
  have h4 : (D (1, 0)).1 = 0 := by simpa using congrArg Prod.snd (hinj _ h2)
  have h6 := hinj (1, 0) (Prod.ext h4 h1)
  simpa using congrArg Prod.fst h6

/-- **The collar of graphs.**  For a strip immersion which commutes with the translation by
`T > 0` along the strip there is a collar of the upper edge on which the first coordinate of the
image increases along the levels and the Jacobian determinant is positive. -/
theorem exists_graph_collar (hψ : IsStripImmersion ψ) (hT : 0 < T)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2)) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 ∧
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 *
            (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (0, 1)).2 -
          (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (0, 1)).1 *
            (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).2 := by
  obtain ⟨η₁, hη₁, hη₁', hA⟩ := hψ.exists_collar_fst_deriv_pos hT hper
  have hc : ∀ v : ℝ × ℝ, ContinuousOn
      (fun p => fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p v) (univ ×ˢ Icc (-1 : ℝ) 1) :=
    hψ.continuousOn_fderivWithin_apply
  have hdet : ContinuousOn (fun p : ℝ × ℝ =>
      (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p (1, 0)).1 *
          (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p (0, 1)).2 -
        (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p (0, 1)).1 *
          (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p (1, 0)).2) (univ ×ˢ Icc (-1 : ℝ) 1) :=
    ((continuous_fst.comp_continuousOn (hc (1, 0))).mul
      (continuous_snd.comp_continuousOn (hc (0, 1)))).sub
      ((continuous_fst.comp_continuousOn (hc (0, 1))).mul
        (continuous_snd.comp_continuousOn (hc (1, 0))))
  obtain ⟨η₂, hη₂, hη₂', hB⟩ := exists_collar_lt_of_periodic hT hdet (a := 0)
    (fun s u hu => by
      show (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s + T, u) (1, 0)).1 *
          (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s + T, u) (0, 1)).2 -
        (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s + T, u) (0, 1)).1 *
          (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s + T, u) (1, 0)).2 = _
      rw [fderivWithin_closedStrip_add_period hper (p := (s, u)) hu])
    (fun s => by
      show 0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, 1) (1, 0)).1 *
          (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, 1) (0, 1)).2 -
        (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, 1) (0, 1)).1 *
          (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, 1) (1, 0)).2
      rw [hψ.fderivWithin_top_snd s, mul_zero, sub_zero]
      exact mul_pos (hψ.fderivWithin_top_fst_pos hT hper s) (hψ.fderivWithin_top_pos s))
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, (min_le_left _ _).trans_lt hη₁', fun u hu s => ⟨?_, ?_⟩⟩
  · exact hA u ⟨by linarith [hu.1, min_le_left η₁ η₂], hu.2⟩ s
  · exact hB u ⟨by linarith [hu.1, min_le_right η₁ η₂], hu.2⟩ s

/-- A strip immersion which commutes with the translation by `T` along the strip commutes with
the translations by the integer multiples of `T`. -/
theorem apply_add_int_mul
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2)) (k : ℤ)
    {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : ψ (p.1 + k * T, p.2) = ((ψ p).1 + k * T, (ψ p).2) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 := hper (p.1 + (n : ℤ) * T, p.2) hp
    rw [ih] at h1
    have e : p.1 + ((n : ℤ) + 1 : ℤ) * T = p.1 + (n : ℤ) * T + T := by push_cast; ring
    rw [e, h1]
    ext
    · push_cast
      ring
    · rfl
  | pred n ih =>
    have h1 := hper (p.1 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T, p.2) hp
    have e : p.1 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + T = p.1 + ((-(n : ℤ) : ℤ) : ℝ) * T := by
      push_cast
      ring
    rw [e, ih] at h1
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only at h2 h3
    ext
    · change (ψ (p.1 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T, p.2)).1 =
        (ψ p).1 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T
      push_cast at h2 ⊢
      linarith
    · exact h3.symm

/-- The derivative of the first coordinate of a strip immersion along a level. -/
theorem hasDerivAt_level_fst (hψ : IsStripImmersion ψ) {u : ℝ} (hu : |u| ≤ 1) (s : ℝ) :
    HasDerivAt (fun r => (ψ (r, u)).1)
      (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 s := by
  have hmem : ∀ r : ℝ, ((r, u) : ℝ × ℝ) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := fun r =>
    mem_closedStrip hu
  have hγ : HasDerivAt (fun r : ℝ => ((r, u) : ℝ × ℝ)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s u)
  exact hasFDerivAt_fst.comp_hasDerivAt s
    ((hψ.hasFDerivWithinAt (hmem s)).comp_hasDerivAt s hγ (Eventually.of_forall hmem))

/-- On a collar of graphs the rate at which the first coordinate increases along the levels is
bounded below. -/
theorem exists_level_fst_deriv_ge (hψ : IsStripImmersion ψ) (hT : 0 < T)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2)) {η : ℝ}
    (hη1 : η < 1)
    (hA : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      a₀ ≤ (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 := by
  have hsub : Icc (0 : ℝ) T ×ˢ Icc (1 - η) 1 ⊆ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
    prod_mono (subset_univ _) (Icc_subset_Icc (by linarith) le_rfl)
  have hc : ContinuousOn (fun p => (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p (1, 0)).1)
      (Icc (0 : ℝ) T ×ˢ Icc (1 - η) 1) :=
    (continuous_fst.comp_continuousOn (hψ.continuousOn_fderivWithin_apply (1, 0))).mono hsub
  obtain ⟨a₀, ha₀, hle⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) T ×ˢ Icc (1 - η) 1)).exists_forall_le' (a := 0) hc
    (fun p hp => by
      rw [show p = (p.1, p.2) from rfl]
      exact hA p.2 hp.2 p.1)
  refine ⟨a₀, ha₀, fun u hu s => ?_⟩
  have hu1 : |u| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
  have hperf : Function.Periodic
      (fun s => (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1) T := fun s => by
    change (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s + T, u) (1, 0)).1 = _
    rw [fderivWithin_closedStrip_add_period hper (p := (s, u)) hu1]
  obtain ⟨t, ht, hst⟩ := hperf.exists_mem_Ico₀ hT s
  rw [show (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 =
    (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (t, u) (1, 0)).1 from hst]
  exact hle (t, u) ⟨Ico_subset_Icc_self ht, hu⟩

/-- Along a level of a collar of graphs the first coordinate is strictly increasing. -/
theorem strictMono_level_fst (hψ : IsStripImmersion ψ) {η : ℝ} (hη1 : η < 1)
    (hA : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1)
    {u : ℝ} (hu : u ∈ Icc (1 - η) 1) : StrictMono fun r => (ψ (r, u)).1 :=
  strictMono_of_hasDerivAt_pos
    (fun s => hψ.hasDerivAt_level_fst (abs_le.2 ⟨by linarith [hu.1], hu.2⟩) s) (hA u hu)

/-- Along a level of the closed strip the first coordinate of a strip immersion which commutes
with the translation by `T > 0` takes every value. -/
theorem surjective_level_fst (hψ : IsStripImmersion ψ) (hT : 0 < T)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2))
    {u : ℝ} (hu : |u| ≤ 1) : Surjective fun r => (ψ (r, u)).1 := by
  intro x
  have hcont : Continuous fun r => (ψ (r, u)).1 :=
    continuous_iff_continuousAt.2 fun s => (hψ.hasDerivAt_level_fst hu s).continuousAt
  obtain ⟨k, hk⟩ := exists_nat_ge (|x - (ψ (0, u)).1| / T)
  have hkT : |x - (ψ (0, u)).1| ≤ k * T := (div_le_iff₀ hT).1 hk
  have h1 := congrArg Prod.fst (apply_add_int_mul hper (k : ℤ) (p := (0, u)) hu)
  have h2 := congrArg Prod.fst (apply_add_int_mul hper (-(k : ℤ)) (p := (0, u)) hu)
  simp only [zero_add, Int.cast_natCast, Int.cast_neg] at h1 h2
  have hle : -((k : ℝ) * T) ≤ (k : ℝ) * T := by
    have : 0 ≤ (k : ℝ) * T := by positivity
    linarith
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc hle hcont.continuousOn
    (show x ∈ Icc ((ψ (-((k : ℝ) * T), u)).1) ((ψ ((k : ℝ) * T, u)).1) by
      rw [h1, ← neg_mul, h2]
      have := abs_le.1 hkT
      constructor <;> linarith [this.1, this.2])
  exact ⟨r, hr⟩

/-- Along a level of a collar of graphs on which the first coordinate increases at the rate
`a₀` at least, two points are no farther apart than their images, up to the factor `a₀`. -/
theorem mul_abs_sub_le_level_fst (hψ : IsStripImmersion ψ) {η a₀ : ℝ} (hη1 : η < 1)
    (ha₀ : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      a₀ ≤ (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1)
    {u : ℝ} (hu : u ∈ Icc (1 - η) 1) (s s' : ℝ) :
    a₀ * |s' - s| ≤ |(ψ (s', u)).1 - (ψ (s, u)).1| := by
  have hu1 : |u| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
  have hmono : Monotone fun r => (ψ (r, u)).1 - a₀ * r := by
    refine monotone_of_hasDerivAt_nonneg
      (f' := fun r => (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (r, u) (1, 0)).1 - a₀)
      (fun r => ?_) (fun r => sub_nonneg.2 (ha₀ u hu r))
    have h1 : HasDerivAt (fun r => (ψ (r, u)).1 - a₀ * r)
        ((fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (r, u) (1, 0)).1 - a₀ * 1) r :=
      (hψ.hasDerivAt_level_fst hu1 r).fun_sub ((hasDerivAt_id' r).const_mul a₀)
    rwa [mul_one] at h1
  rcases le_total s s' with h | h
  · have h1 := hmono h
    simp only at h1
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact le_trans (by linarith) (le_abs_self _)
  · have h1 := hmono h
    simp only at h1
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    exact le_trans (by linarith) (neg_le_abs _)

/-- **The graphs of the collar are stacked in the order of the levels.**  On a collar of the
upper edge on which the first coordinate increases along the levels, of two points of the image
with the same first coordinate the one from the higher level is higher. -/
theorem snd_lt_snd_of_fst_eq (hψ : IsStripImmersion ψ) (hT : 0 < T)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2)) {η : ℝ}
    (hη1 : η < 1)
    (hA : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1)
    {u u' : ℝ} (hu : u ∈ Icc (1 - η) 1) (hu' : u' ∈ Icc (1 - η) 1) (huu' : u < u') {s s' : ℝ}
    (h : (ψ (s, u)).1 = (ψ (s', u')).1) : (ψ (s, u)).2 < (ψ (s', u')).2 := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨a₀, ha₀pos, ha₀⟩ := hψ.exists_level_fst_deriv_ge hT hper hη1 hA
  have habs : ∀ ρ ∈ Icc (1 - η) 1, |ρ| ≤ 1 := fun ρ hρ => abs_le.2 ⟨by linarith [hρ.1], hρ.2⟩
  have hstrip : ∀ (r : ℝ), ∀ ρ ∈ Icc (1 - η) 1,
      ((r, ρ) : ℝ × ℝ) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := fun r ρ hρ =>
    mem_closedStrip (habs ρ hρ)
  -- the point of each level of the collar over the first coordinate of `ψ (s, u)`
  have hex : ∀ ρ : ℝ, ∃ r : ℝ, ρ ∈ Icc (1 - η) 1 → (ψ (r, ρ)).1 = (ψ (s, u)).1 := by
    intro ρ
    by_cases hρ : ρ ∈ Icc (1 - η) 1
    · obtain ⟨r, hr⟩ := hψ.surjective_level_fst hT hper (habs ρ hρ) (ψ (s, u)).1
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h' => (hρ h').elim⟩
  choose σ hσ using hex
  -- it depends continuously on the level
  have hσc : ContinuousOn σ (Icc (1 - η) 1) := by
    intro ρ₀ hρ₀
    have hc : ContinuousWithinAt (fun ρ => (ψ (σ ρ₀, ρ)).1) (Icc (1 - η) 1) ρ₀ := by
      have h1 : ContinuousWithinAt (fun ρ : ℝ => ((σ ρ₀, ρ) : ℝ × ℝ)) (Icc (1 - η) 1) ρ₀ :=
        (continuous_const.prodMk continuous_id).continuousWithinAt
      exact continuous_fst.continuousAt.comp_continuousWithinAt
        ((hψ.continuousOn _ (hstrip _ ρ₀ hρ₀)).comp h1 fun ρ hρ => hstrip _ ρ hρ)
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hc' : Tendsto (fun ρ => a₀⁻¹ * dist ((ψ (σ ρ₀, ρ)).1) ((ψ (σ ρ₀, ρ₀)).1))
        (𝓝[Icc (1 - η) 1] ρ₀) (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.1 hc).const_mul a₀⁻¹
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun ρ => dist_nonneg)
      (eventually_nhdsWithin_of_forall fun ρ hρ => ?_) hc'
    have h1 := hψ.mul_abs_sub_le_level_fst hη1 ha₀ hρ (σ ρ₀) (σ ρ)
    rw [hσ ρ hρ, ← hσ ρ₀ hρ₀] at h1
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm ((ψ (σ ρ₀, ρ)).1), inv_mul_eq_div,
      le_div_iff₀ ha₀pos, mul_comm]
    exact h1
  -- the height of this point
  have hsub : Icc u' 1 ⊆ Icc (1 - η) 1 := Icc_subset_Icc hu'.1 le_rfl
  have hg : ContinuousOn (fun ρ => (ψ (σ ρ, ρ)).2) (Icc u' 1) := by
    have h1 : ContinuousOn (fun ρ : ℝ => ((σ ρ, ρ) : ℝ × ℝ)) (Icc u' 1) :=
      (hσc.mono hsub).prodMk continuousOn_id
    exact continuous_snd.comp_continuousOn
      (hψ.continuousOn.comp h1 fun ρ hρ => hstrip _ ρ (hsub hρ))
  have hσu' : σ u' = s' :=
    (hψ.strictMono_level_fst hη1 hA hu').injective ((hσ u' hu').trans h)
  have hu1 : |u| < 1 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu'.2]⟩
  have hy : (ψ (s, u)).2 < 1 := (abs_lt.1 (hψ.abs_snd_lt (s, u) hu1)).2
  obtain ⟨ρ, hρ, hρy⟩ := intermediate_value_Icc hu'.2 hg
    (show (ψ (s, u)).2 ∈ Icc ((ψ (σ u', u')).2) ((ψ (σ 1, 1)).2) by
      rw [hσu', hψ.snd_top]
      exact ⟨hcon, hy.le⟩)
  have heq : ψ (σ ρ, ρ) = ψ (s, u) := Prod.ext (hσ ρ (hsub hρ)) hρy
  have h2 := hψ.injOn (hstrip _ ρ (hsub hρ)) (hstrip s u hu) heq
  have h3 : ρ = u := congrArg Prod.snd h2
  linarith [hρ.1]

end IsStripImmersion

namespace KRel

/-! ### From the middle line to a level near the upper edge -/

/-- The change of the width variable which moves the band of width `c` about the middle line of
the strip, for `v = 0`, to the thin band about the level `1 - η / 2`, for `v = 1`. -/
def liftLevel (η c v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, v * (1 - η / 2) + (1 - v) * c * p.2 + v * (η / 8) * stripClamp p.2)

/-- At the time `0` the change of the width variable is the band of width `c` about the
middle line. -/
theorem liftLevel_zero (η c : ℝ) (p : ℝ × ℝ) : liftLevel η c 0 p = (p.1, c * p.2) := by
  simp [liftLevel]

/-- At the time `1` the change of the width variable is the thin band about the level
`1 - η / 2`. -/
theorem liftLevel_one (η c : ℝ) (p : ℝ × ℝ) : liftLevel η c 1 p = (p.1, topLevel η p.2) := by
  simp [liftLevel, topLevel]

/-- The change of the width variable is smooth, jointly in the time and the point. -/
theorem contDiff_liftLevel (η c : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => liftLevel η c q.1 q.2 := by
  unfold liftLevel
  exact contDiff_snd.fst.prodMk (((contDiff_fst.mul contDiff_const).add
    (((contDiff_const.sub contDiff_fst).mul contDiff_const).mul contDiff_snd.snd)).add
    ((contDiff_fst.mul contDiff_const).mul (contDiff_stripClamp.comp contDiff_snd.snd)))

/-- Near the closed strip the change of the width variable is affine in the width. -/
theorem liftLevel_of_abs_le (η c v : ℝ) {p : ℝ × ℝ} (hp : |p.2| ≤ 3 / 2) :
    liftLevel η c v p = widthAffine (v * (1 - η / 2)) ((1 - v) * c + v * (η / 8)) p := by
  rw [liftLevel, stripClamp_of_abs_le hp, widthAffine]
  ext
  · rfl
  · change _ = v * (1 - η / 2) + ((1 - v) * c + v * (η / 8)) * p.2
    ring

/-- Near a point of the closed strip the change of the width variable is affine in the
width. -/
theorem liftLevel_eventuallyEq (η c v : ℝ) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    liftLevel η c v =ᶠ[𝓝 p] widthAffine (v * (1 - η / 2)) ((1 - v) * c + v * (η / 8)) := by
  have h1 : {q : ℝ × ℝ | q.2 ∈ Ioo (-(3 / 2) : ℝ) (3 / 2)} ∈ 𝓝 p :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds
      ⟨by linarith [(abs_le.1 hp).1], by linarith [(abs_le.1 hp).2]⟩
  filter_upwards [h1] with q hq
  exact liftLevel_of_abs_le η c v (abs_le.2 ⟨hq.1.le, hq.2.le⟩)

/-- The slope of the change of the width variable is positive. -/
theorem liftLevel_slope_pos {η c v : ℝ} (hη : 0 < η) (hc : 0 < c) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < (1 - v) * c + v * (η / 8) := by
  rcases hv.1.eq_or_lt with h | h
  · rw [← h]
    simpa using hc
  · have h1 : 0 ≤ (1 - v) * c := mul_nonneg (by linarith [hv.2]) hc.le
    have h2 : 0 < v * (η / 8) := by positivity
    linarith

/-- The change of the width variable keeps the closed strip. -/
theorem abs_liftLevel_snd_le {η c v : ℝ} (hη : 0 < η) (hη1 : η < 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (hv : v ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : |t| ≤ 1) :
    |v * (1 - η / 2) + ((1 - v) * c + v * (η / 8)) * t| ≤ 1 := by
  have hs := liftLevel_slope_pos hη hc hv
  have h1 : |((1 - v) * c + v * (η / 8)) * t| ≤ (1 - v) * c + v * (η / 8) := by
    rw [abs_mul, abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le ht
  have h2 := abs_le.1 h1
  have h3 : (1 - v) * c ≤ 1 - v := mul_le_of_le_one_right (by linarith [hv.2]) hc1
  have h4 : 0 ≤ v * η := mul_nonneg hv.1 hη.le
  have h5 : v * η ≤ v := mul_le_of_le_one_right hv.1 hη1.le
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [h2.1, hv.1, hv.2]
  · nlinarith [h2.2, hv.1, hv.2]

/-! ### The vertical straightening -/

/-- The vertical straightening of the image under `ψ` of the thin band about the level
`1 - η / 2`: for `v = 0` the point of parameter `(s, t)` is `ψ (s, topLevel η t)`, and for
`v = 1` it has the same first coordinate and the height `c * t`. -/
def levelStraighten (ψ : ℝ × ℝ → ℝ × ℝ) (η c v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((ψ (p.1, topLevel η p.2)).1, (1 - v) * (ψ (p.1, topLevel η p.2)).2 + v * (c * p.2))

/-- The vertical straightening starts at the image under `ψ` of the thin band. -/
theorem levelStraighten_zero (ψ : ℝ × ℝ → ℝ × ℝ) (η c : ℝ) (p : ℝ × ℝ) :
    levelStraighten ψ η c 0 p = ψ (p.1, topLevel η p.2) := by
  simp [levelStraighten]

/-- The vertical straightening ends at the band with the first coordinates of the image
under `ψ` and the heights `c * t`. -/
theorem levelStraighten_one (ψ : ℝ × ℝ → ℝ × ℝ) (η c : ℝ) (p : ℝ × ℝ) :
    levelStraighten ψ η c 1 p = ((ψ (p.1, topLevel η p.2)).1, c * p.2) := by
  simp [levelStraighten]

variable {ψ : ℝ × ℝ → ℝ × ℝ} {T η : ℝ}

/-- The map `(s, t) ↦ ψ (s, topLevel η t)` is smooth on the plane. -/
theorem contDiff_comp_topLevel (hψ : IsStripImmersion ψ) (hη : 0 < η) (hη1 : η < 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => ψ (p.1, topLevel η p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ((p.1, topLevel η p.2) : ℝ × ℝ)) p :=
    (contDiff_fst.prodMk ((contDiff_topLevel η).comp contDiff_snd)).contDiffAt
  exact (hψ.contDiffAt (p := (p.1, topLevel η p.2)) (abs_topLevel_lt hη hη1 p.2)).comp p h1

/-- The straightening is smooth, jointly in the time and the point. -/
theorem contDiff_levelStraighten (hψ : IsStripImmersion ψ) (hη : 0 < η) (hη1 : η < 1) (c : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => levelStraighten ψ η c q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ψ (q.2.1, topLevel η q.2.2) :=
    (contDiff_comp_topLevel hψ hη hη1).comp contDiff_snd
  unfold levelStraighten
  exact h1.fst.prodMk (((contDiff_const.sub contDiff_fst).mul h1.snd).add
    (contDiff_fst.mul (contDiff_const.mul contDiff_snd.snd)))

/-- The straightening keeps the closed strip. -/
theorem abs_levelStraighten_snd_le (hψ : IsStripImmersion ψ) (hη : 0 < η) (hη1 : η < 1) {c v : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hv : v ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    |(levelStraighten ψ η c v p).2| ≤ 1 := by
  have h1 : |(ψ (p.1, topLevel η p.2)).2| ≤ 1 :=
    (hψ.abs_snd_lt (p.1, topLevel η p.2) (abs_topLevel_lt hη hη1 p.2)).le
  have h2 : |c * p.2| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_of_le_one_right hc hp).trans hc1
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  have hv1 : 0 ≤ 1 - v := by linarith [hv.2]
  change |(1 - v) * (ψ (p.1, topLevel η p.2)).2 + v * (c * p.2)| ≤ 1
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h3.1 hv1, mul_le_mul_of_nonneg_left h4.1 hv.1]
  · nlinarith [mul_le_mul_of_nonneg_left h3.2 hv1, mul_le_mul_of_nonneg_left h4.2 hv.1]

/-- The straightening commutes with the translations by the integer multiples of the period. -/
theorem levelStraighten_add_int_mul (hη : 0 < η) (hη1 : η < 1)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2)) (c v : ℝ)
    (k : ℤ) (p : ℝ × ℝ) :
    levelStraighten ψ η c v (p.1 + k * T, p.2) =
      ((levelStraighten ψ η c v p).1 + k * T, (levelStraighten ψ η c v p).2) := by
  have h1 := IsStripImmersion.apply_add_int_mul hper k (p := (p.1, topLevel η p.2))
    (abs_topLevel_lt hη hη1 p.2).le
  simp only at h1
  simp only [levelStraighten, h1]

/-- The derivative of the level at a width of `[-1, 1]`. -/
theorem hasDerivAt_topLevel (η : ℝ) {t : ℝ} (ht : |t| ≤ 1) : HasDerivAt (topLevel η) (η / 8) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - η / 2 + η / 8 * t) (η / 8) t := by
    simpa using ((hasDerivAt_id t).const_mul (η / 8)).const_add (1 - η / 2)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [stripClamp_eventuallyEq ht] with x hx
  rw [topLevel, hx, id]

/-- **The straightening is an immersion** at the points of the closed strip, on a collar of the
upper edge on which the first coordinate increases along the levels and the Jacobian is
positive. -/
theorem injective_fderiv_levelStraighten (hψ : IsStripImmersion ψ) (hη : 0 < η) (hη1 : η < 1)
    (hcol : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 ∧
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 *
            (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (0, 1)).2 -
          (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (0, 1)).1 *
            (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).2)
    {c v : ℝ} (hc : 0 < c) (hv : v ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    Injective (fderiv ℝ (levelStraighten ψ η c v) p) := by
  set D := fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (p.1, topLevel η p.2) with hDdef
  have hD : HasFDerivAt ψ D (p.1, topLevel η p.2) :=
    hψ.hasFDerivAt (p := (p.1, topLevel η p.2)) (abs_topLevel_lt hη hη1 p.2)
  set ι' : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((η / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ) with hι'
  have hι : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, topLevel η p.2) : ℝ × ℝ)) ι' p :=
    hasFDerivAt_fst.prodMk ((hasDerivAt_topLevel η hp).comp_hasFDerivAt p hasFDerivAt_snd)
  have hcomp : HasFDerivAt (fun p : ℝ × ℝ => ψ (p.1, topLevel η p.2)) (D.comp ι') p :=
    hD.comp p hι
  have hstr : HasFDerivAt (levelStraighten ψ η c v)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (D.comp ι')).prod
        ((1 - v) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (D.comp ι') +
          v • c • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hcomp.fst.prodMk ((hcomp.snd.const_mul (1 - v)).add
      ((hasFDerivAt_snd.const_mul c).const_mul v))
  rw [hstr.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨hA, hdet⟩ := hcol _ (topLevel_mem_collar hη p.2) p.1
  rw [← hDdef] at hA hdet
  have e : ι' w = w.1 • ((1, 0) : ℝ × ℝ) + (η / 8 * w.2) • ((0, 1) : ℝ × ℝ) := by
    rw [hι']
    ext <;> simp
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero, e, map_add, map_smul] at h1 h2
  set A := (D (1, 0)).1
  set C := (D (1, 0)).2
  set B := (D (0, 1)).1
  set Dd := (D (0, 1)).2
  have hpos : 0 < (1 - v) * (η / 8) * (A * Dd - B * C) + v * c * A := by
    rcases hv.2.eq_or_lt with h | h
    · rw [h]
      have : 0 < c * A := mul_pos hc hA
      linarith
    · have h3 : 0 < (1 - v) * (η / 8) * (A * Dd - B * C) :=
        mul_pos (mul_pos (by linarith) (by positivity)) hdet
      have h4 : 0 ≤ v * c * A := mul_nonneg (mul_nonneg hv.1 hc.le) hA.le
      linarith
  have hy : w.2 = 0 := by
    have h3 : w.2 * ((1 - v) * (η / 8) * (A * Dd - B * C) + v * c * A) = 0 := by
      linear_combination A * h2 - (1 - v) * C * h1
    exact (mul_eq_zero.1 h3).resolve_right hpos.ne'
  have hx : w.1 = 0 := by
    rw [hy] at h1
    have h3 : w.1 * A = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h3).resolve_right hA.ne'
  exact Prod.ext hx hy

/-- **The straightening is injective** on the closed strip, on a collar of the upper edge on
which the first coordinate increases along the levels. -/
theorem levelStraighten_injective (hψ : IsStripImmersion ψ) (hT : 0 < T)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2))
    (hη : 0 < η) (hη1 : η < 1)
    (hA : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1)
    {c v : ℝ} (hc : 0 < c) (hv : v ∈ Icc (0 : ℝ) 1) {p p' : ℝ × ℝ} (hp : |p.2| ≤ 1)
    (hp' : |p'.2| ≤ 1) (h : levelStraighten ψ η c v p = levelStraighten ψ η c v p') : p = p' := by
  have h1 : (ψ (p.1, topLevel η p.2)).1 = (ψ (p'.1, topLevel η p'.2)).1 := by
    have := congrArg Prod.fst h
    exact this
  have h2 : (1 - v) * (ψ (p.1, topLevel η p.2)).2 + v * (c * p.2) =
      (1 - v) * (ψ (p'.1, topLevel η p'.2)).2 + v * (c * p'.2) := by
    have := congrArg Prod.snd h
    exact this
  have hlev : ∀ {t : ℝ}, |t| ≤ 1 → topLevel η t = 1 - η / 2 + η / 8 * t := fun ht =>
    topLevel_of_abs_le η (ht.trans (by norm_num))
  -- two different widths give different heights
  have key : ∀ {q q' : ℝ × ℝ}, |q.2| ≤ 1 → |q'.2| ≤ 1 → q.2 < q'.2 →
      (ψ (q.1, topLevel η q.2)).1 = (ψ (q'.1, topLevel η q'.2)).1 →
      (1 - v) * (ψ (q.1, topLevel η q.2)).2 + v * (c * q.2) <
        (1 - v) * (ψ (q'.1, topLevel η q'.2)).2 + v * (c * q'.2) := by
    intro q q' hq hq' hlt hfst
    have hlt' : topLevel η q.2 < topLevel η q'.2 := by
      rw [hlev hq, hlev hq']
      nlinarith
    have h3 := hψ.snd_lt_snd_of_fst_eq hT hper hη1 hA (topLevel_mem_collar hη q.2)
      (topLevel_mem_collar hη q'.2) hlt' hfst
    rcases hv.2.eq_or_lt with h | h
    · rw [h]
      nlinarith
    · have h4 : (1 - v) * (ψ (q.1, topLevel η q.2)).2 <
          (1 - v) * (ψ (q'.1, topLevel η q'.2)).2 :=
        mul_lt_mul_of_pos_left h3 (by linarith)
      have h5 : v * (c * q.2) ≤ v * (c * q'.2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt.le hc.le) hv.1
      linarith
  have hsnd : p.2 = p'.2 := by
    rcases lt_trichotomy p.2 p'.2 with hlt | heq | hgt
    · exact absurd h2 (key hp hp' hlt h1).ne
    · exact heq
    · exact absurd h2.symm (key hp' hp hgt h1.symm).ne
  rw [← hsnd] at h1
  exact Prod.ext ((hψ.strictMono_level_fst hη1 hA (topLevel_mem_collar hη p.2)).injective h1) hsnd

/-! ### The slide along the levels -/

/-- The slide along the levels of the straightened image under `ψ` of the thin band about the
level `1 - η / 2`: for `v = 0` the point of parameter `(s, t)` has the first coordinate of
`ψ (s, topLevel η t)`, for `v = 1` it has the first coordinate `s`, and its height is `c * t`
throughout. -/
def levelSlide (ψ : ℝ × ℝ → ℝ × ℝ) (η c v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - v) * (ψ (p.1, topLevel η p.2)).1 + v * p.1, c * p.2)

/-- The slide along the levels starts at the band with the first coordinates of the image
under `ψ`. -/
theorem levelSlide_zero (ψ : ℝ × ℝ → ℝ × ℝ) (η c : ℝ) (p : ℝ × ℝ) :
    levelSlide ψ η c 0 p = ((ψ (p.1, topLevel η p.2)).1, c * p.2) := by
  simp [levelSlide]

/-- The slide along the levels ends at the band of width `c` about the middle line. -/
theorem levelSlide_one (ψ : ℝ × ℝ → ℝ × ℝ) (η c : ℝ) (p : ℝ × ℝ) :
    levelSlide ψ η c 1 p = (p.1, c * p.2) := by
  simp [levelSlide]

/-- The slide is smooth, jointly in the time and the point. -/
theorem contDiff_levelSlide (hψ : IsStripImmersion ψ) (hη : 0 < η) (hη1 : η < 1) (c : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => levelSlide ψ η c q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ψ (q.2.1, topLevel η q.2.2) :=
    (contDiff_comp_topLevel hψ hη hη1).comp contDiff_snd
  unfold levelSlide
  exact (((contDiff_const.sub contDiff_fst).mul h1.fst).add
    (contDiff_fst.mul contDiff_snd.fst)).prodMk (contDiff_const.mul contDiff_snd.snd)

/-- The slide commutes with the translations by the integer multiples of the period. -/
theorem levelSlide_add_int_mul (hη : 0 < η) (hη1 : η < 1)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2)) (c v : ℝ)
    (k : ℤ) (p : ℝ × ℝ) :
    levelSlide ψ η c v (p.1 + k * T, p.2) =
      ((levelSlide ψ η c v p).1 + k * T, (levelSlide ψ η c v p).2) := by
  have h1 := IsStripImmersion.apply_add_int_mul hper k (p := (p.1, topLevel η p.2))
    (abs_topLevel_lt hη hη1 p.2).le
  simp only at h1
  simp only [levelSlide, h1]
  refine Prod.ext ?_ rfl
  change (1 - v) * ((ψ (p.1, topLevel η p.2)).1 + k * T) + v * (p.1 + k * T) =
    (1 - v) * (ψ (p.1, topLevel η p.2)).1 + v * p.1 + k * T
  ring

/-- **The slide is an immersion** at the points of the closed strip, on a collar of the upper
edge on which the first coordinate increases along the levels. -/
theorem injective_fderiv_levelSlide (hψ : IsStripImmersion ψ) (hη : 0 < η) (hη1 : η < 1)
    (hA : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1)
    {c v : ℝ} (hc : c ≠ 0) (hv : v ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    Injective (fderiv ℝ (levelSlide ψ η c v) p) := by
  set D := fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (p.1, topLevel η p.2) with hDdef
  have hD : HasFDerivAt ψ D (p.1, topLevel η p.2) :=
    hψ.hasFDerivAt (p := (p.1, topLevel η p.2)) (abs_topLevel_lt hη hη1 p.2)
  set ι' : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((η / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ) with hι'
  have hι : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, topLevel η p.2) : ℝ × ℝ)) ι' p :=
    hasFDerivAt_fst.prodMk ((hasDerivAt_topLevel η hp).comp_hasFDerivAt p hasFDerivAt_snd)
  have hcomp : HasFDerivAt (fun p : ℝ × ℝ => ψ (p.1, topLevel η p.2)) (D.comp ι') p :=
    hD.comp p hι
  have hsl : HasFDerivAt (levelSlide ψ η c v)
      (((1 - v) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (D.comp ι') +
          v • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((hcomp.fst.const_mul (1 - v)).add (hasFDerivAt_fst.const_mul v)).prodMk
      (hasFDerivAt_snd.const_mul c)
  rw [hsl.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hApos := hA _ (topLevel_mem_collar hη p.2) p.1
  rw [← hDdef] at hApos
  have e : ι' w = w.1 • ((1, 0) : ℝ × ℝ) + (η / 8 * w.2) • ((0, 1) : ℝ × ℝ) := by
    rw [hι']
    ext <;> simp
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero, e, map_add, map_smul] at h1 h2
  have hy : w.2 = 0 := (mul_eq_zero.1 h2).resolve_left hc
  set A := (D (1, 0)).1
  have hpos : 0 < (1 - v) * A + v := by
    rcases hv.2.eq_or_lt with h | h
    · rw [h]
      norm_num
    · have h3 : 0 < (1 - v) * A := mul_pos (by linarith) hApos
      linarith [hv.1]
  have hx : w.1 = 0 := by
    rw [hy] at h1
    have h3 : w.1 * ((1 - v) * A + v) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h3).resolve_right hpos.ne'
  exact Prod.ext hx hy

/-- **The slide is injective**, on a collar of the upper edge on which the first coordinate
increases along the levels. -/
theorem levelSlide_injective (hψ : IsStripImmersion ψ) (hη : 0 < η) (hη1 : η < 1)
    (hA : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1)
    {c v : ℝ} (hc : c ≠ 0) (hv : v ∈ Icc (0 : ℝ) 1) {p p' : ℝ × ℝ}
    (h : levelSlide ψ η c v p = levelSlide ψ η c v p') : p = p' := by
  have h2 : p.2 = p'.2 := mul_left_cancel₀ hc (congrArg Prod.snd h)
  have h1 : (1 - v) * (ψ (p.1, topLevel η p.2)).1 + v * p.1 =
      (1 - v) * (ψ (p'.1, topLevel η p'.2)).1 + v * p'.1 := congrArg Prod.fst h
  rw [← h2] at h1
  have hmono := hψ.strictMono_level_fst hη1 hA (topLevel_mem_collar hη p.2)
  have key : ∀ {s s' : ℝ}, s < s' →
      (1 - v) * (ψ (s, topLevel η p.2)).1 + v * s <
        (1 - v) * (ψ (s', topLevel η p.2)).1 + v * s' := by
    intro s s' hss
    have h3 : (ψ (s, topLevel η p.2)).1 < (ψ (s', topLevel η p.2)).1 := hmono hss
    rcases hv.2.eq_or_lt with h | h
    · rw [h]
      linarith
    · have h4 : (1 - v) * (ψ (s, topLevel η p.2)).1 < (1 - v) * (ψ (s', topLevel η p.2)).1 :=
        mul_lt_mul_of_pos_left h3 (by linarith)
      have h5 : v * s ≤ v * s' := mul_le_mul_of_nonneg_left hss.le hv.1
      linarith
  rcases lt_trichotomy p.1 p'.1 with hlt | heq | hgt
  · exact absurd h1 (key hlt).ne
  · exact Prod.ext heq h2
  · exact absurd h1.symm (key hgt).ne

end KRel

end Skein
