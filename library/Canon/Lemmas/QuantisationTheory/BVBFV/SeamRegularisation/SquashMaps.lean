/-
The maps which squash a strip onto a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SeamCollar
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Squash

/-!
# Squashing maps

In a collar of a seam the heights are squashed, keeping their signs; outside a strip the map is
the identity.  With a width varying in an interval this is one smooth family, and at each point
off the seam it is the identity for all small widths.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.signedSquash`: the height kept with its sign.
* `QuantisationTheory.BVBFV.SeamRegularisation.seamSquash`: the map.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.contMDiffOn_seamSquash`
* `QuantisationTheory.BVBFV.SeamRegularisation.signedSquash_of_nonneg`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- The squashed height with the sign of the height. -/
def signedSquash (ε a : ℝ) : ℝ :=
  squashHeight ε a 0 - squashHeight ε (-a) 0

/-- Without offset the height on the other side is squashed to zero. -/
theorem squashHeight_of_nonpos {ε a : ℝ} (hε : 0 < ε) (ha : a ≤ 0) : squashHeight ε a 0 = 0 := by
  have h0 : a / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hε.le
  have h1 := abs_profile_sub_le one_pos (a / ε) 0
  have h2 : profile 1 0 ≤ 1 := by
    have h4 := abs_le_profile one_pos (0 : ℝ)
    have h5 := abs_profile_sub_abs_le one_pos 0
    have h6 : unitProfile 0 ≤ 1 := by
      rw [unitProfile_apply, ← smoothingBump.integral_normed (μ := MeasureTheory.volume)]
      refine MeasureTheory.integral_mono (integrable_normed_mul (by fun_prop))
        smoothingBump.integrable_normed fun s => ?_
      by_cases hs : smoothingBump.normed MeasureTheory.volume s = 0
      · simp [hs]
      · refine mul_le_of_le_one_right (smoothingBump.nonneg_normed s) ?_
        have hmem := subset_tsupport _ hs
        rw [smoothingBump.tsupport_normed_eq] at hmem
        simpa [smoothingBump, Real.dist_eq] using hmem
    rw [abs_zero, sub_zero, abs_of_nonneg ((abs_nonneg _).trans h4), one_mul] at h5
    exact h5.trans h6
  rw [sub_zero, abs_of_nonpos h0] at h1
  rw [squashHeight, unitSquashHeight, squash_of_le_half ?_, mul_zero]
  have h3 := le_abs_self (profile 1 (a / ε) - profile 1 0)
  simp only [mul_zero, zero_mul, add_zero]
  linarith

/-- On the positive side it is the squashed height. -/
theorem signedSquash_of_nonneg {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) :
    signedSquash ε a = squashHeight ε a 0 := by
  rw [signedSquash, squashHeight_of_nonpos hε (neg_nonpos.2 ha), sub_zero]

/-- On the negative side it is the squashed height, reversed. -/
theorem signedSquash_of_nonpos {ε a : ℝ} (hε : 0 < ε) (ha : a ≤ 0) :
    signedSquash ε a = -squashHeight ε (-a) 0 := by
  rw [signedSquash, squashHeight_of_nonpos hε ha, zero_sub]

/-- Without offset the height is kept beyond one width. -/
theorem squashHeight_of_width_le {ε a : ℝ} (hε : 0 < ε) (ha : ε ≤ a) :
    squashHeight ε a 0 = a := by
  have h1 : 1 ≤ a / ε := (one_le_div hε).2 ha
  rw [squashHeight, unitSquashHeight,
    profile_of_le_abs one_pos (by rw [abs_of_nonneg (by linarith)]; exact h1),
    abs_of_nonneg (by linarith)]
  simp only [mul_zero, zero_mul, add_zero, add_self_div_two]
  rw [squash_of_one_le h1, mul_div_cancel₀ a hε.ne']

/-- Beyond one width it is the height. -/
theorem signedSquash_of_le_abs {ε a : ℝ} (hε : 0 < ε) (ha : ε ≤ |a|) :
    signedSquash ε a = a := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at ha
    rw [signedSquash_of_nonneg hε h, squashHeight_of_width_le hε ha]
  · rw [abs_of_nonpos h] at ha
    rw [signedSquash_of_nonpos hε h, squashHeight_of_width_le hε ha, neg_neg]

/-- It is smooth in width and height. -/
theorem contDiffOn_signedSquash :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => signedSquash p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have h := isFlat_squashHeight.1
  exact (h.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun p hp => hp.1).sub
    (h.comp (contDiff_fst.prodMk (contDiff_snd.neg.prodMk contDiff_const)).contDiffOn
      fun p hp => hp.1)

/-- It does not increase heights beyond a bound of at least four widths. -/
theorem abs_signedSquash_lt {ε a δ : ℝ} (hε : 0 < ε) (hεδ : 8 * ε < δ) (ha : |a| < δ) :
    |signedSquash ε a| < δ := by
  rcases le_or_gt (4 * ε) |a| with h | h
  · rwa [signedSquash_of_le_abs hε (by linarith)]
  · have hb : ∀ b, |b| < 4 * ε → squashHeight ε b 0 ≤ 6 * ε := fun b hb => by
      have h1 : |b / ε| < 4 := by rwa [abs_div, abs_of_pos hε, div_lt_iff₀ hε]
      have h2 := abs_profile_sub_abs_le one_pos (b / ε)
      rw [squashHeight, unitSquashHeight, squash, mul_comm (6 : ℝ) ε]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      simp only [mul_zero, zero_mul, add_zero]
      set x := (profile 1 (b / ε) + b / ε) / 2 with hx
      have hp := abs_le_profile one_pos (b / ε)
      have hle : x ≤ 6 := by
        have h3 := abs_profile_sub_le one_pos (b / ε) 0
        have h4 := abs_profile_sub_le one_pos 0 1
        rw [profile_of_le_abs one_pos (show (1 : ℝ) ≤ |(1 : ℝ)| by norm_num), abs_one] at h4
        have := le_abs_self (profile 1 (b / ε) - profile 1 0)
        have := le_abs_self (profile 1 0 - 1)
        rw [sub_zero] at h3
        norm_num at h4
        linarith [le_abs_self (b / ε)]
      rcases le_or_gt x 0 with h0 | h0
      · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Real.smoothTransition.nonneg _)).trans (by norm_num)
      · exact (mul_le_of_le_one_right h0.le (Real.smoothTransition.le_one _)).trans hle
    have h1 := squashHeight_nonneg hε.le a 0
    have h2 := squashHeight_nonneg hε.le (-a) 0
    have h3 := hb a h
    have h4 := hb (-a) (by rwa [abs_neg])
    rw [signedSquash, abs_lt]
    constructor <;> linarith

/-- With offset one the height is below a bound of at least eight widths above the given one. -/
theorem squashHeight_one_lt {ε a δ : ℝ} (hε : 0 < ε) (hεδ : 8 * ε < δ) (ha : |a| < δ) :
    squashHeight ε a 1 < δ := by
  rcases le_or_gt (4 * ε) a with h | h
  · rw [squashHeight_of_le hε h]
    exact (le_abs_self a).trans_lt ha
  · have hb : a / ε < 4 := (div_lt_iff₀ hε).2 h
    set x := (profile 1 (a / ε) + a / ε) / 2 + 2 * 1 * offsetWeight (a / ε) with hx
    have h0 : profile 1 (0 : ℝ) ≤ 2 := by
      have h3 := abs_profile_sub_le one_pos 0 1
      rw [profile_of_le_abs one_pos (show (1 : ℝ) ≤ |(1 : ℝ)| by norm_num), abs_one] at h3
      norm_num at h3
      linarith [le_abs_self (profile 1 (0 : ℝ) - 1)]
    have hw : 2 * 1 * offsetWeight (a / ε) ≤ 2 := by
      have := Real.smoothTransition.nonneg (a / ε - 3)
      rw [offsetWeight]
      linarith
    have hp : (profile 1 (a / ε) + a / ε) / 2 ≤ 5 := by
      have h3 := abs_profile_sub_le one_pos (a / ε) 0
      rw [sub_zero] at h3
      have := le_abs_self (profile 1 (a / ε) - profile 1 0)
      rcases le_total 0 (a / ε) with h4 | h4
      · rw [abs_of_nonneg h4] at h3
        linarith
      · rw [abs_of_nonpos h4] at h3
        linarith
    have hle : squash x ≤ 7 := by
      rw [squash]
      rcases le_or_gt x 0 with h4 | h4
      · exact (mul_nonpos_of_nonpos_of_nonneg h4 (Real.smoothTransition.nonneg _)).trans
          (by norm_num)
      · exact (mul_le_of_le_one_right h4.le (Real.smoothTransition.le_one _)).trans
          (by linarith)
    rw [squashHeight, unitSquashHeight]
    exact (mul_le_mul_of_nonneg_left hle hε.le).trans_lt (by linarith)

variable {k : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [CompactSpace S]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]

open scoped Classical in
/-- The map with the squashed heights on the collar `B` of domain `V`. -/
def seamSquash (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ) (ε : ℝ) (x : M) : M :=
  if x ∈ V then B (p x, signedSquash ε (t x)) else x

variable {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ ε : ℝ}
  (hinv : ∀ x ∈ V, |t x| < δ ∧ B (p x, t x) = x)

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S] [CompactSpace S]
  [TopologicalSpace M] [T2Space M] in
include hinv in
/-- Beyond one width from the seam it is the identity. -/
theorem seamSquash_of_le_abs (hε : 0 < ε) {x : M} (hx : ε ≤ |t x|) :
    seamSquash V B p t ε x = x := by
  unfold seamSquash
  split_ifs with h
  · rw [signedSquash_of_le_abs hε hx, (hinv x h).2]
  · rfl

include hinv in
/-- **The maps are one smooth family.** -/
theorem contMDiffOn_seamSquash (hVo : IsOpen V)
    (hB : ContMDiffOn ((𝓡 k).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ B (univ ×ˢ Ioo (-δ) δ))
    (hBV : ∀ q ∈ (univ : Set S) ×ˢ Ioo (-δ) δ, B q ∈ V ∧ p (B q) = q.1 ∧ t (B q) = q.2)
    (hp : ContMDiffOn (𝓡∂ (k + 1)) (𝓡 k) ∞ p V) (ht : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ) ∞ t) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡∂ (k + 1))) (𝓡∂ (k + 1)) ∞
      (fun q : ℝ × M => seamSquash V B p t q.1 q.2) (Ioo 0 (δ / 8) ×ˢ univ) := by
  intro q hq
  have hε : 0 < q.1 := hq.1.1
  have hεδ : 8 * q.1 < δ := by linarith [hq.1.2]
  set K := B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2))
  have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (hB.continuousOn.mono (prod_mono subset_rfl fun a ha => ⟨by linarith [ha.1],
      by linarith [ha.2]⟩))).isClosed
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hq1 : ∀ᶠ q' : ℝ × M in 𝓝 q, q'.1 ∈ Ioo 0 (δ / 8) :=
    continuousAt_fst.eventually (Ioo_mem_nhds hq.1.1 hq.1.2)
  by_cases hV : q.2 ∈ V
  · have hT : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ (k + 1))) 𝓘(ℝ) ∞
        (fun q' : ℝ × M => signedSquash q'.1 (t q'.2)) q :=
      ((contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (q.1, t q.2) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hε, trivial⟩))).contMDiffAt).comp q
        (contMDiffAt_fst.prodMk_space ((ht _).comp q contMDiffAt_snd))
    have hBat : ContMDiffAt ((𝓡 k).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ B
        (p q.2, signedSquash q.1 (t q.2)) :=
      hB.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, abs_lt.1 (abs_signedSquash_lt hε hεδ (hinv _ hV).1)⟩)
    refine (hBat.comp q (((hp.contMDiffAt (hVo.mem_nhds hV)).comp q contMDiffAt_snd).prodMk
      hT)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (hVo.mem_nhds hV)] with q' hq'
    exact if_pos hq'
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have hKV : q.2 ∉ K := by
      rintro ⟨a, ha, hax⟩
      exact hV (hax ▸ (hBV a ⟨trivial, by linarith [ha.2.1], by linarith [ha.2.2]⟩).1)
    filter_upwards [hq1, continuousAt_snd.eventually (hK.isOpen_compl.mem_nhds hKV)] with q' h1 h2
    by_cases hq' : q'.2 ∈ V
    · refine seamSquash_of_le_abs hinv h1.1 (not_lt.1 fun hlt => h2 ?_)
      exact ⟨_, ⟨trivial, abs_le.1 (by linarith [h1.2])⟩, (hinv _ hq').2⟩
    · exact if_neg hq'

end QuantisationTheory.BVBFV.SeamRegularisation
