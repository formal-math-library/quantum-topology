/-
Two half planes with a common edge in space, from the lifts to the angular cover.
-/
import Canon.Lemmas.SkeinStructure.Sector.Compress
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Joining two half planes along their edge

When a map `G` fixing the axis has the lifts of a `SheetLift`, the two sectors between the sheet
`θ = 0` and the sheet that goes to `φ = 0` fill a neighbourhood of the axis. So the union of the
half plane and its preimage under `G` is a plane in one chart.

## Main results

* `SkeinStructure.SheetLift.exists_join`: the chart, the identity on the half plane and the
  inverse of `G` on the opposite ray.
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace SkeinStructure

variable (V : ℝ ≃ₜ ℝ)

/-- A turn does not change the point below. -/
theorem sheetProj_sub_turn (x : ℝ × ℝ × ℝ) :
    sheetProj V (x - (0, 2 * π, 0)) = sheetProj V x := by
  simp only [sheetProj, Prod.fst_sub, Prod.snd_sub, sub_zero]
  refine Prod.ext (Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩) rfl
  push_cast
  ring

/-- The sheet `θ = 0` lies over the positive ray. -/
theorem sheetProj_zero_angle {w : ℂ} (hw : w ≠ 0) (y : ℝ) :
    sheetProj V (V (Real.log ‖w‖), 0, y) = ((‖w‖ : ℂ), y) := by
  simp [sheetProj, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw)]

/-- The covering is continuous. -/
theorem continuous_sheetProj : Continuous (sheetProj V) :=
  (Complex.continuous_exp.comp (by fun_prop)).prodMk (by fun_prop)

/-- No point with a nonzero angle strictly between `-2π` and `2π` lies over the nonnegative
ray. -/
theorem sheetProj_notMem_halfPlane {x : ℝ × ℝ × ℝ} (h : x.2.1 ∈ Ioo (-(2 * π)) (2 * π))
    (h0 : x.2.1 ≠ 0) :
    ¬ ((sheetProj V x).1.im = 0 ∧ 0 ≤ (sheetProj V x).1.re) := by
  rintro ⟨hi, hr⟩
  simp only [sheetProj, Complex.exp_im, Complex.exp_re, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hi hr
  have hs : Real.sin x.2.1 = 0 := (mul_eq_zero.1 hi).resolve_left (Real.exp_pos _).ne'
  have hc : 0 ≤ Real.cos x.2.1 := by
    by_contra hn
    exact not_lt.2 hr (mul_neg_of_pos_of_neg (Real.exp_pos _) (not_le.1 hn))
  have hc1 : Real.cos x.2.1 = 1 := by nlinarith [Real.sin_sq_add_cos_sq x.2.1]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hc1
  have hπ := Real.two_pi_pos
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by lia)
    nlinarith [h.1]
  · subst hk0
    exact h0 (by simpa using hk.symm)
  · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by lia)
    nlinarith [h.2]

/-- Two points with angles in `(0, 2π)` over the same point are equal. -/
theorem sheetProj_injOn : InjOn (sheetProj V) {x | x.2.1 ∈ Ioo 0 (2 * π)} := by
  intro x hx y hy h
  simp only [sheetProj, Prod.mk.injEq] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.1
  have hre : V.symm x.1 = V.symm y.1 := by simpa using congrArg Complex.re hk
  have him : x.2.1 = y.2.1 + k * (2 * π) := by simpa using congrArg Complex.im hk
  have hk0 : k = 0 := by
    have hπ := Real.two_pi_pos
    by_contra hne
    rcases lt_or_gt_of_ne hne with hk0 | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by lia)
      nlinarith [hx.1, hy.2]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by lia)
      nlinarith [hx.2, hy.1]
  exact Prod.ext (V.symm.injective hre) (Prod.ext (by simpa [hk0] using him) h.2)

/-- The angle from the positive ray, in half turns, of a nonzero complex number. -/
private def turnOf (w : ℂ) : ℝ := Real.arccos (w.re / ‖w‖) / π

/-- The angle in half turns lies in `[0, 1]`. -/
private theorem turnOf_mem (w : ℂ) : turnOf w ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩

/-- The angle is continuous off the origin. -/
private theorem continuousOn_turnOf : ContinuousOn turnOf {0}ᶜ :=
  (Real.continuous_arccos.comp_continuousOn
    (Complex.continuous_re.continuousOn.div continuous_norm.continuousOn
      fun _ hw => norm_ne_zero_iff.2 hw)).div_const _

/-- The cosine of the angle times the norm is the real part. -/
private theorem cos_turnOf {w : ℂ} (hw : w ≠ 0) : Real.cos (π * turnOf w) * ‖w‖ = w.re := by
  have hb := abs_le.1 (Complex.abs_re_div_norm_le_one w)
  rw [turnOf, mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hb.1 hb.2,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

/-- The positive ray has angle `0`, the negative one angle `1`. -/
private theorem turnOf_ofReal {r : ℝ} (hr : 0 < r) :
    turnOf (r : ℂ) = 0 ∧ turnOf (-(r : ℂ)) = 1 := by
  constructor <;> simp [turnOf, abs_of_pos hr, hr.ne', Real.pi_ne_zero]

/-- Off the real axis the angle lies in `(0, 1)`. -/
private theorem turnOf_mem_Ioo {w : ℂ} (hi : w.im ≠ 0) : turnOf w ∈ Ioo (0 : ℝ) 1 := by
  have hw : w ≠ 0 := fun h => hi (by simp [h])
  have hn := norm_pos_iff.2 hw
  have hlt : |w.re| < ‖w‖ := Complex.abs_re_lt_norm.2 hi
  rw [abs_lt] at hlt
  refine ⟨div_pos (Real.arccos_pos.2 ?_) Real.pi_pos, (div_lt_one Real.pi_pos).2
    (Real.arccos_lt_pi.2 ?_)⟩
  · rw [div_lt_one hn]; exact hlt.2
  · rw [lt_div_iff₀ hn]; linarith

/-- Norm, angle and side of the real axis determine a point. -/
private theorem ext_of_turnOf {w w' : ℂ} (hw : w ≠ 0) (hw' : w' ≠ 0) (hn : ‖w‖ = ‖w'‖)
    (ht : turnOf w = turnOf w') (hs : 0 ≤ w.im * w'.im) : w = w' := by
  have hre : w.re = w'.re := by rw [← cos_turnOf hw, ← cos_turnOf hw', ht, hn]
  refine Complex.ext hre ?_
  have hsq : w.im ^ 2 = w'.im ^ 2 := by
    have h1 := Complex.sq_norm w
    have h2 := Complex.sq_norm w'
    rw [Complex.normSq_apply] at h1 h2
    rw [hn] at h1
    rw [hre] at h1
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact h
  · nlinarith [sq_nonneg w'.im, sq_nonneg w.im]

namespace SheetLift

/-- The chart that joins the half plane to its preimage under a map that has these lifts. -/
theorem exists_join (G : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)) (V : ℝ ≃ₜ ℝ) (hV : StrictMono V)
    (L : SheetLift) (h0 : ((0 : ℂ), (0 : ℝ)) ∈ G.source)
    (hG : ∀ y : ℝ, ((0 : ℂ), y) ∈ G.source → G (0, y) = (0, y))
    (hmap : ∀ x ∈ sheetStrip L.level L.width,
      sheetProj V x ∈ G.source ∧ G (sheetProj V x) = sheetProj V (L.map x))
    (hinv : ∀ x ∈ sheetStrip L.level L.width,
      sheetProj V x ∈ G.target ∧ G.symm (sheetProj V x) = sheetProj V (L.inv x)) :
    ∃ d > 0, ∃ Om : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ),
      Om.source = {p | ‖p.1‖ < d ∧ |p.2| < d} ∧ Om.target ⊆ G.source ∧
      (∀ r y : ℝ, 0 ≤ r → r < d → |y| < d →
        Om ((r : ℂ), y) = ((r : ℂ), y) ∧ G (Om (-(r : ℂ), y)) = ((r : ℂ), y)) ∧
      ∀ p : ℂ × ℝ, ‖p.1‖ < d → |p.2| < d → p.1.im ≠ 0 →
        ¬ ((Om p).1.im = 0 ∧ 0 ≤ (Om p).1.re) ∧
          ¬ ((G (Om p)).1.im = 0 ∧ 0 ≤ (G (Om p)).1.re) := by
  classical
  obtain ⟨b₁, w₁, F, hw₁, hbL₁, hwL₁, hFc, hFi, hFs, hF0, hF1, hFb, hFn⟩ := L.exists_sector
  obtain ⟨b₂, w₂, F', hw₂, hbL₂, hwL₂, hFc', hFi', hFs', hF0', hF1', hFb', hFn'⟩ :=
    L.symm.exists_sector
  -- the size of the cylinder
  obtain ⟨r₀, hr₀, hax⟩ : ∃ r > 0, ∀ y : ℝ, |y| < r → ((0 : ℂ), y) ∈ G.source := by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 G.open_source _ h0
    exact ⟨r, hr, fun y hy => hb (by simp [Prod.dist_eq, hy])⟩
  set b := min b₁ b₂
  set d := min (min r₀ (min w₁ w₂)) (Real.exp (V.symm b)) with hd
  have hd0 : 0 < d := by positivity
  let D : Set (ℂ × ℝ) := {p | ‖p.1‖ < d ∧ |p.2| < d}
  let D' : Set (ℂ × ℝ) := D ∩ {p | p.1 ≠ 0}
  let vv : ℂ × ℝ → ℝ := fun p => V (Real.log ‖p.1‖)
  have hlev : ∀ p ∈ D', vv p < b ∧ |p.2| < w₁ ∧ |p.2| < w₂ := by
    rintro p ⟨⟨hn, hy⟩, hw⟩
    simp only [hd, lt_min_iff] at hn hy
    refine ⟨?_, hy.1.2.1, hy.1.2.2⟩
    have : Real.log ‖p.1‖ < V.symm b :=
      (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw)).2 hn.2
    simpa [vv] using hV this
  have hs₁ : ∀ p ∈ D', ∀ t, (vv p, t, p.2) ∈ sheetStrip b₁ w₁ := fun p hp t =>
    ⟨(hlev p hp).1.trans_le (min_le_left _ _), (hlev p hp).2.1⟩
  have hs₂ : ∀ p ∈ D', ∀ t, (vv p, t, p.2) ∈ sheetStrip b₂ w₂ := fun p hp t =>
    ⟨(hlev p hp).1.trans_le (min_le_right _ _), (hlev p hp).2.2⟩
  have hT : ∀ p : ℂ × ℝ, turnOf p.1 ∈ Icc (0 : ℝ) 1 := fun p => turnOf_mem _
  have hT' : ∀ p : ℂ × ℝ, 1 - turnOf p.1 ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨by linarith [(hT p).2], by linarith [(hT p).1]⟩
  let zu : ℂ × ℝ → ℝ × ℝ × ℝ := fun p => F (vv p, turnOf p.1, p.2)
  let zl : ℂ × ℝ → ℝ × ℝ × ℝ := fun p => F' (vv p, 1 - turnOf p.1, p.2)
  let up : ℂ × ℝ → ℂ × ℝ := fun p => sheetProj V (L.inv (zu p))
  let low : ℂ × ℝ → ℂ × ℝ := fun p => sheetProj V (zl p)
  have hzu : ∀ p ∈ D', zu p ∈ sheetStrip L.level L.width ∧
      L.inv (zu p) ∈ sheetStrip L.level L.width := fun p hp => hFs _ (hs₁ p hp _) (hT p)
  have hzl : ∀ p ∈ D', zl p ∈ sheetStrip L.level L.width ∧
      L.map (zl p + (0, 2 * π, 0)) ∈ sheetStrip L.level L.width :=
    fun p hp => hFs' _ (hs₂ p hp _) (hT' p)
  have hupG : ∀ p ∈ D', up p ∈ G.source ∧ G (up p) = sheetProj V (zu p) := fun p hp => by
    obtain ⟨h1, h2⟩ := hinv _ (hzu p hp).1
    show sheetProj V (L.inv (zu p)) ∈ G.source ∧ _
    simp only [up]
    rw [← h2]
    exact ⟨G.map_target h1, G.right_inv h1⟩
  have hlowG : ∀ p ∈ D', low p ∈ G.source ∧ G (low p) = sheetProj V (L.map (zl p)) :=
    fun p hp => hmap _ (hzl p hp).1
  -- the faces
  have hface₀ : ∀ p ∈ D', turnOf p.1 = 0 →
      up p = ((‖p.1‖ : ℂ), p.2) ∧ low p = ((‖p.1‖ : ℂ), p.2) := by
    intro p hp ht
    have hs : (vv p, (0 : ℝ), p.2) ∈ sheetStrip L.level L.width :=
      ⟨(hs₁ p hp 0).1.trans_le hbL₁, (hs₁ p hp 0).2.trans_le hwL₁⟩
    constructor
    · have hz : zu p = L.map (vv p, 0, p.2) := by
        simp only [zu, ht]
        exact hF0 _ (hs₁ p hp 0) rfl
      show sheetProj V (L.inv (zu p)) = _
      rw [hz, L.inv_map _ hs (hz ▸ (hzu p hp).1)]
      exact sheetProj_zero_angle V hp.2 _
    · have hz : zl p = (vv p, 0, p.2) := by
        simp only [zl, ht, sub_zero]
        exact hF1' _ (hs₂ p hp 1) rfl
      show sheetProj V (zl p) = _
      rw [hz]
      exact sheetProj_zero_angle V hp.2 _
  have hface₁ : ∀ p ∈ D', turnOf p.1 = 1 → up p = low p ∧ G (up p) = ((‖p.1‖ : ℂ), p.2) := by
    intro p hp ht
    have hzu' : zu p = (vv p, 0, p.2) := by
      simp only [zu, ht]
      exact hF1 _ (hs₁ p hp 1) rfl
    constructor
    · have hz : zl p = L.inv (vv p, 0, p.2) - (0, 2 * π, 0) := by
        simp only [zl, ht, sub_self]
        exact hF0' _ (hs₂ p hp 0) rfl
      show sheetProj V (L.inv (zu p)) = sheetProj V (zl p)
      rw [hzu', hz, sheetProj_sub_turn]
    · rw [(hupG p hp).2, hzu']
      exact sheetProj_zero_angle V hp.2 _
  have hagree : ∀ p ∈ D', p.1.im = 0 → up p = low p := by
    intro p hp hi
    have hre : p.1 = (p.1.re : ℂ) := Complex.ext (by simp) (by simp [hi])
    rcases lt_trichotomy p.1.re 0 with h | h | h
    · refine (hface₁ p hp ?_).1
      rw [hre]
      simpa using (turnOf_ofReal (neg_pos.2 h)).2
    · exact absurd (Complex.ext (by simp [h]) (by simp [hi])) hp.2
    · obtain ⟨h1, h2⟩ := hface₀ p hp (by rw [hre]; exact (turnOf_ofReal h).1)
      rw [h1, h2]
  let Om : ℂ × ℝ → ℂ × ℝ := fun p =>
    if p.1 = 0 then ((0 : ℂ), p.2) else if 0 ≤ p.1.im then up p else low p
  have hOm : ∀ p ∈ D', Om p = if 0 ≤ p.1.im then up p else low p := fun p hp => if_neg hp.2
  have hOmG : ∀ p ∈ D, Om p ∈ G.source := by
    intro p hp
    by_cases hw : p.1 = 0
    · simp only [Om, hw, if_true]
      exact hax _ (hp.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    · rw [hOm p ⟨hp, hw⟩]
      split_ifs
      · exact (hupG p ⟨hp, hw⟩).1
      · exact (hlowG p ⟨hp, hw⟩).1
  have hne : ∀ x, (sheetProj V x).1 ≠ 0 := fun x => Complex.exp_ne_zero _
  have hne0 : ∀ p ∈ D', (Om p).1 ≠ 0 := fun p hp => by
    rw [hOm p hp]
    split_ifs <;> exact hne _
  have hDo : IsOpen D :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  -- continuity
  have hcont : ContinuousOn Om D := by
    intro p hp
    by_cases hw : p.1 = 0
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := hFn (ε / 2) (by positivity)
      obtain ⟨M', hM'⟩ := hFn' (ε / 2) (by positivity)
      set c := min (min M M') (V (Real.log ε) - 8) with hc
      refine ⟨min (ε / 2) (Real.exp (V.symm c)), by positivity, fun q hq hdq => ?_⟩
      rw [lt_min_iff, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_eq_norm, Real.dist_eq, hw,
        sub_zero] at hdq
      obtain ⟨⟨d1, d2⟩, d3, -⟩ := hdq
      rw [show Om p = ((0 : ℂ), p.2) from if_pos hw, Prod.dist_eq, max_lt_iff]
      simp only [dist_eq_norm, sub_zero, Real.norm_eq_abs]
      by_cases hqw : q.1 = 0
      · simp only [Om, hqw, if_true, norm_zero]
        exact ⟨hε, by linarith⟩
      have hq' : q ∈ D' := ⟨hq, hqw⟩
      have hv : vv q < c := by
        have : Real.log ‖q.1‖ < V.symm c := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hqw)).2 d3
        simpa [vv] using hV this
      simp only [hc, lt_min_iff] at hv
      obtain ⟨⟨hv1, hv2⟩, hv3⟩ := hv
      have hsmall : ∀ x : ℝ × ℝ × ℝ, x.1 < vv q + 8 → ‖(sheetProj V x).1‖ < ε := fun x hx => by
        simp only [sheetProj, Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul,
          sub_zero, add_zero]
        rw [← Real.lt_log_iff_exp_lt hε, ← hV.lt_iff_lt, V.apply_symm_apply]
        linarith
      rw [hOm q hq']
      split_ifs with hi
      · obtain ⟨-, k1, k2⟩ := hM (vv q, turnOf q.1, q.2) (hs₁ q hq' _) (hT q) hv1
        refine ⟨hsmall _ k1, ?_⟩
        rw [abs_lt] at k2 d2 ⊢
        simp only [up, zu, sheetProj]
        constructor <;> linarith [k2.1, k2.2]
      · obtain ⟨⟨k1, k2⟩, -⟩ := hM' (vv q, 1 - turnOf q.1, q.2) (hs₂ q hq' _) (hT' q) hv2
        refine ⟨hsmall _ k1, ?_⟩
        rw [abs_lt] at k2 d2 ⊢
        simp only [low, zl, sheetProj]
        constructor <;> linarith [k2.1, k2.2]
    · have hvc : ContinuousOn vv D' := V.continuous.comp_continuousOn
        ((continuous_fst.norm.continuousOn).log fun q hq => norm_ne_zero_iff.2 hq.2)
      have htc : ContinuousOn (fun q : ℂ × ℝ => turnOf q.1) D' :=
        continuousOn_turnOf.comp continuous_fst.continuousOn fun q hq => hq.2
      have huc : ContinuousOn up D' := (continuous_sheetProj V).comp_continuousOn
        ((L.continuousOn_inv).comp
          (hFc.comp (hvc.prodMk (htc.prodMk continuous_snd.continuousOn))
            fun q hq => ⟨hs₁ q hq _, hT q⟩) fun q hq => (hzu q hq).1)
      have hlc : ContinuousOn low D' := (continuous_sheetProj V).comp_continuousOn
        (hFc'.comp (hvc.prodMk ((continuousOn_const.sub htc).prodMk continuous_snd.continuousOn))
          fun q hq => ⟨hs₂ q hq _, hT' q⟩)
      have hpc : ContinuousOn (fun q : ℂ × ℝ => if 0 ≤ q.1.im then up q else low q) D' := by
        refine ContinuousOn.if ?_ (huc.mono inter_subset_left) (hlc.mono inter_subset_left)
        rintro q ⟨hq, hf⟩
        exact hagree q hq (Eq.symm
          (frontier_le_subset_eq (f := fun _ : ℂ × ℝ => (0 : ℝ)) (g := fun a => a.1.im)
            continuous_const (by fun_prop) hf))
      have hmem : D' ∈ 𝓝 p := (hDo.inter
        (isOpen_compl_singleton.preimage continuous_fst)).mem_nhds ⟨hp, hw⟩
      exact ((hpc.congr hOm).continuousAt hmem).continuousWithinAt
  -- where the open halves go
  have hupper : ∀ p ∈ D', 0 < p.1.im → Om p = up p ∧
      (L.inv (zu p)).2.1 ∈ Ioo 0 (2 * π) ∧ (zu p).2.1 ∈ Ioo (-(2 * π)) 0 := fun p hp hi => by
    have := hFb _ (hs₁ p hp _) (turnOf_mem_Ioo hi.ne')
    exact ⟨(hOm p hp).trans (if_pos hi.le), this.2, this.1⟩
  have hlower : ∀ p ∈ D', p.1.im < 0 → Om p = low p ∧
      (zl p).2.1 ∈ Ioo (-(2 * π)) 0 ∧ (L.map (zl p + (0, 2 * π, 0))).2.1 ∈ Ioo 0 (2 * π) :=
    fun p hp hi => by
    have h01 := turnOf_mem_Ioo hi.ne
    exact ⟨(hOm p hp).trans (if_neg (not_le.2 hi)),
      hFb' _ (hs₂ p hp _) ⟨by linarith [h01.2], by linarith [h01.1]⟩⟩
  have hlow' : ∀ p ∈ D', p.1.im < 0 → sheetProj V (zl p + (0, 2 * π, 0)) = low p := by
    intro p _ _
    rw [← sheetProj_sub_turn V (zl p + (0, 2 * π, 0)), add_sub_cancel_right]
  have havoid : ∀ p ∈ D', p.1.im ≠ 0 → ¬ ((Om p).1.im = 0 ∧ 0 ≤ (Om p).1.re) ∧
      ¬ ((G (Om p)).1.im = 0 ∧ 0 ≤ (G (Om p)).1.re) := by
    intro p hp hi
    have hπ := Real.two_pi_pos
    rcases lt_or_gt_of_ne hi with hi | hi
    · obtain ⟨he, h1, h2⟩ := hlower p hp hi
      rw [he]
      refine ⟨sheetProj_notMem_halfPlane V ⟨h1.1, by linarith [h1.2]⟩ h1.2.ne, ?_⟩
      rw [← hlow' p hp hi, (hmap _ (turn_mem_sheetStrip.2 (hzl p hp).1)).2]
      exact sheetProj_notMem_halfPlane V ⟨by linarith [h2.1], h2.2⟩ h2.1.ne'
    · obtain ⟨he, h1, h2⟩ := hupper p hp hi
      rw [he, (hupG p hp).2]
      exact ⟨sheetProj_notMem_halfPlane V ⟨by linarith [h1.1], h1.2⟩ h1.1.ne',
        sheetProj_notMem_halfPlane V ⟨h2.1, by linarith [h2.2]⟩ h2.2.ne⟩
  have hreal : ∀ r y : ℝ, 0 ≤ r → r < d → |y| < d →
      Om ((r : ℂ), y) = ((r : ℂ), y) ∧ G (Om (-(r : ℂ), y)) = ((r : ℂ), y) := by
    intro r y hr hrd hy
    rcases hr.eq_or_lt with rfl | hr
    · simp [Om, hG y (hax y (hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))))]
    have hp : ((r : ℂ), y) ∈ D' := ⟨⟨by simp [abs_of_pos hr, hrd], hy⟩, by simp [hr.ne']⟩
    have hp' : (-(r : ℂ), y) ∈ D' := ⟨⟨by simp [abs_of_pos hr, hrd], hy⟩, by simp [hr.ne']⟩
    rw [hOm _ hp, hOm _ hp', if_pos (by simp), if_pos (by simp),
      (hface₀ _ hp (turnOf_ofReal hr).1).1, (hface₁ _ hp' (turnOf_ofReal hr).2).2]
    simp [abs_of_pos hr]
  -- a point of the half plane is not carried to it
  have hrays : ∀ p ∈ D', p.1.im = 0 →
      (0 < p.1.re → Om p = p) ∧ (p.1.re < 0 → G (Om p) = (-p.1, p.2) ∧
        ¬ ((Om p).1.im = 0 ∧ 0 ≤ (Om p).1.re)) := by
    rintro ⟨w, y⟩ hp hi
    have hw : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [show w.im = 0 from hi])
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · have := (hreal w.re y hr.le (by
        have := hp.1.1; rw [hw] at this; simpa [abs_of_pos hr] using this) hp.1.2).1
      rwa [← hw] at this
    · have hr' : 0 < -w.re := neg_pos.2 hr
      have ht : turnOf w = 1 := by rw [hw]; simpa using (turnOf_ofReal hr').2
      obtain ⟨-, hG'⟩ := hface₁ (w, y) hp ht
      have hOw : Om (w, y) = up (w, y) := by
        rw [hOm _ hp, if_pos (le_of_eq (Eq.symm hi))]
      refine ⟨?_, ?_⟩
      · rw [hOw, hG']
        refine Prod.ext ?_ rfl
        rw [hw]
        simp [abs_of_neg hr]
      · have hz : zu (w, y) = (vv (w, y), 0, y) := by
          simp only [zu, ht]
          exact hF1 _ (hs₁ (w, y) hp 1) rfl
        rw [hOw, show up (w, y) = sheetProj V (L.inv (zu (w, y))) from rfl, hz]
        have h01 := L.inv_zero (vv (w, y), 0, y)
          ⟨(hs₁ _ hp 0).1.trans_le hbL₁, (hs₁ _ hp 0).2.trans_le hwL₁⟩ rfl
        exact sheetProj_notMem_halfPlane V
          ⟨by linarith [h01.1, Real.two_pi_pos], h01.2⟩ h01.1.ne'
  -- injectivity
  have hinj : InjOn Om D := by
    intro p hp q hq he
    by_cases hpw : p.1 = 0 <;> by_cases hqw : q.1 = 0
    · simp only [Om, hpw, hqw, if_true, Prod.mk.injEq, true_and] at he
      exact Prod.ext (hpw.trans hqw.symm) he
    · refine absurd ?_ (hne0 q ⟨hq, hqw⟩)
      rw [← he]; simp [Om, hpw]
    · refine absurd ?_ (hne0 p ⟨hp, hpw⟩)
      rw [he]; simp [Om, hqw]
    have hp' : p ∈ D' := ⟨hp, hpw⟩
    have hq' : q ∈ D' := ⟨hq, hqw⟩
    have same : ∀ p ∈ D', ∀ q ∈ D', ∀ t t' : ℝ, (vv p, t, p.2) = (vv q, t', q.2) →
        ‖p.1‖ = ‖q.1‖ ∧ p.2 = q.2 := by
      intro p hp q hq t t' h
      simp only [Prod.mk.injEq] at h
      exact ⟨Real.log_injOn_pos (norm_pos_iff.2 hp.2) (norm_pos_iff.2 hq.2) (V.injective h.1),
        h.2.2⟩
    by_cases hpi : p.1.im = 0 <;> by_cases hqi : q.1.im = 0
    · -- both on the real rays
      have hp0 : p.1.re ≠ 0 := fun h => hpw (Complex.ext (by simp [h]) (by simp [hpi]))
      have hq0 : q.1.re ≠ 0 := fun h => hqw (Complex.ext (by simp [h]) (by simp [hqi]))
      rcases lt_or_gt_of_ne hp0 with hpr | hpr <;> rcases lt_or_gt_of_ne hq0 with hqr | hqr
      · have := ((hrays p hp' hpi).2 hpr).1
        rw [he, ((hrays q hq' hqi).2 hqr).1, Prod.mk.injEq, neg_inj] at this
        exact Prod.ext this.1.symm this.2.symm
      · refine absurd ?_ ((hrays p hp' hpi).2 hpr).2
        rw [he, (hrays q hq' hqi).1 hqr]
        exact ⟨hqi, hqr.le⟩
      · refine absurd ?_ ((hrays q hq' hqi).2 hqr).2
        rw [← he, (hrays p hp' hpi).1 hpr]
        exact ⟨hpi, hpr.le⟩
      · rwa [(hrays p hp' hpi).1 hpr, (hrays q hq' hqi).1 hqr] at he
    · obtain ⟨h1, h2⟩ := havoid q hq' hqi
      rw [← he] at h1 h2
      rcases lt_trichotomy p.1.re 0 with h | h | h
      · rw [((hrays p hp' hpi).2 h).1] at h2
        exact absurd ⟨by simp [hpi], by simp [h.le]⟩ h2
      · exact absurd (Complex.ext (by simp [h]) (by simp [hpi])) hpw
      · rw [(hrays p hp' hpi).1 h] at h1
        exact absurd ⟨hpi, h.le⟩ h1
    · obtain ⟨h1, h2⟩ := havoid p hp' hpi
      rw [he] at h1 h2
      rcases lt_trichotomy q.1.re 0 with h | h | h
      · rw [((hrays q hq' hqi).2 h).1] at h2
        exact absurd ⟨by simp [hqi], by simp [h.le]⟩ h2
      · exact absurd (Complex.ext (by simp [h]) (by simp [hqi])) hqw
      · rw [(hrays q hq' hqi).1 h] at h1
        exact absurd ⟨hqi, h.le⟩ h1
    · rcases lt_or_gt_of_ne hpi with hpi | hpi <;> rcases lt_or_gt_of_ne hqi with hqi | hqi
      · obtain ⟨ep, a1, -⟩ := hlower p hp' hpi
        obtain ⟨eq, c1, -⟩ := hlower q hq' hqi
        rw [ep, eq, ← hlow' p hp' hpi, ← hlow' q hq' hqi] at he
        have := sheetProj_injOn V
          (show zl p + (0, 2 * π, 0) ∈ {x : ℝ × ℝ × ℝ | x.2.1 ∈ Ioo 0 (2 * π)} from
            ⟨by simp; linarith [a1.1], by simp; linarith [a1.2]⟩)
          (show zl q + (0, 2 * π, 0) ∈ {x : ℝ × ℝ × ℝ | x.2.1 ∈ Ioo 0 (2 * π)} from
            ⟨by simp; linarith [c1.1], by simp; linarith [c1.2]⟩) he
        have hF := hFi' (show _ ∈ {x | x ∈ sheetStrip b₂ w₂ ∧ x.2.1 ∈ Icc (0 : ℝ) 1} from
          ⟨hs₂ p hp' _, hT' p⟩) ⟨hs₂ q hq' _, hT' q⟩ (add_right_cancel this)
        obtain ⟨hn, hy⟩ := same p hp' q hq' _ _ hF
        simp only [Prod.mk.injEq, sub_right_inj] at hF
        exact Prod.ext (ext_of_turnOf hpw hqw hn hF.2.1 (by nlinarith)) hy
      · exfalso
        obtain ⟨ep, a1, a2⟩ := hlower p hp' hpi
        obtain ⟨eq, c1, c2⟩ := hupper q hq' hqi
        rw [ep, eq, ← hlow' p hp' hpi] at he
        have := sheetProj_injOn V
          (show zl p + (0, 2 * π, 0) ∈ {x : ℝ × ℝ × ℝ | x.2.1 ∈ Ioo 0 (2 * π)} from
            ⟨by simp; linarith [a1.1], by simp; linarith [a1.2]⟩) c1 he
        rw [this, L.map_inv _ (hzu q hq').1 (hzu q hq').2] at a2
        linarith [a2.1, c2.2]
      · exfalso
        obtain ⟨ep, a1, a2⟩ := hlower q hq' hqi
        obtain ⟨eq, c1, c2⟩ := hupper p hp' hpi
        rw [ep, eq, ← hlow' q hq' hqi] at he
        have := sheetProj_injOn V
          (show zl q + (0, 2 * π, 0) ∈ {x : ℝ × ℝ × ℝ | x.2.1 ∈ Ioo 0 (2 * π)} from
            ⟨by simp; linarith [a1.1], by simp; linarith [a1.2]⟩) c1 he.symm
        rw [this, L.map_inv _ (hzu p hp').1 (hzu p hp').2] at a2
        linarith [a2.1, c2.2]
      · obtain ⟨ep, a1, -⟩ := hupper p hp' hpi
        obtain ⟨eq, c1, -⟩ := hupper q hq' hqi
        rw [ep, eq] at he
        have hzz := congrArg L.map (sheetProj_injOn V a1 c1 he)
        rw [L.map_inv _ (hzu p hp').1 (hzu p hp').2,
          L.map_inv _ (hzu q hq').1 (hzu q hq').2] at hzz
        have hF := hFi (show _ ∈ {x | x ∈ sheetStrip b₁ w₁ ∧ x.2.1 ∈ Icc (0 : ℝ) 1} from
          ⟨hs₁ p hp' _, hT p⟩) ⟨hs₁ q hq' _, hT q⟩ hzz
        obtain ⟨hn, hy⟩ := same p hp' q hq' _ _ hF
        simp only [Prod.mk.injEq] at hF
        exact Prod.ext (ext_of_turnOf hpw hqw hn hF.2.1 (by positivity)) hy
  -- the chart
  have hopen : IsOpenMap (D.domRestrict Om) := fun U hU => by
    have himg : D.domRestrict Om '' U = Om '' (Subtype.val '' U) := by
      rw [image_image]; rfl
    rw [himg]
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hDo.isOpenMap_subtype_val U hU)
      (hcont.mono ?_) (hinj.mono ?_) <;> exact Subtype.coe_image_subset D U
  let Ω := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv Om D)
    hcont hopen hDo
  refine ⟨d, hd0, Ω, rfl, ?_, hreal, fun p h1 h2 hi => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hOmG p hp
  · exact havoid p ⟨⟨h1, h2⟩, fun h => hi (by simp [h])⟩ hi

end SheetLift

end SkeinStructure
