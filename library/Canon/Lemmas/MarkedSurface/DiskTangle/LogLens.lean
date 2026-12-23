/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.LogShear
import Canon.Lemmas.MarkedSurface.DiskTangle.LoopCrossed

/-!
# The lens of a loop around the centre of a parametrised disc

In the setting of a logarithmic chart `e` at the end of the radius in the direction `u₁` of a
parametrised disc (`MarkedSurface.IsLogChart`), this file describes in the chart the images of
radial segments of the disc, and constructs the lens across which the loop around the centre is
swept: its first side `α` runs from the centre along the radius in the direction `u₁`, leaves it
along a side of the unit square of the chart, and follows the boundary circle once around the
disc to the point with the coordinate `i`; its second side is the radius that ends there.

## Main results

* `MarkedSurface.IsLogChart.mem_image_radialSegment_iff`: the image of a radial segment, in the
  logarithmic chart.
* `MarkedSurface.IsLogChart.exists_lens`: the lens.
-/

open Set Metric Topology Complex

namespace Complex

/-- The radial segment from the origin to the point `r * v`. -/
def radialSegment (v : ℂ) (r : ℝ) : Set ℂ := (fun t : ℝ => (t : ℂ) * v) '' Icc 0 r

theorem isArc_radialSegment {v : ℂ} {r : ℝ} (hr : 0 < r) (hv : v ≠ 0) :
    Jordan.IsArc (radialSegment v r) 0 (r * v) := by
  have h := Jordan.isArc_radial hr hv
  rwa [ofReal_zero, zero_mul] at h

theorem radialSegment_subset_closedBall {v : ℂ} {r : ℝ} (hv : ‖v‖ = 1) (hr : r ≤ 1) :
    radialSegment v r ⊆ closedBall 0 1 := by
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_closedBall_zero_iff, norm_mul, hv, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact ht.2.trans hr

theorem radialSegment_subset_ball {v : ℂ} {r : ℝ} (hv : ‖v‖ = 1) (hr : r < 1) :
    radialSegment v r ⊆ ball 0 1 := by
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_ball_zero_iff, norm_mul, hv, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact ht.2.trans_lt hr

/-- Two rays from the origin in different directions meet only in the origin. -/
theorem eq_zero_of_ofReal_mul_eq {s t : ℝ} {u v : ℂ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hne : u ≠ v) (h : (s : ℂ) * u = t * v) : s = 0 ∧ t = 0 := by
  have hst : s = t := by
    have h1 := congrArg norm h
    rwa [norm_mul, norm_mul, hu, hv, mul_one, mul_one, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht] at h1
  have hs0 : s = 0 := by
    by_contra hn
    rw [← hst] at h
    exact hne (mul_left_cancel₀ (ofReal_ne_zero.2 hn) h)
  exact ⟨hs0, hst ▸ hs0⟩

private theorem re_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by simp

private theorem im_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).im = b := by simp

end Complex

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

namespace IsLogChart

variable {F : ℂ → S} {K₀ : Set S} {dirs : Finset ℂ} {u₁ : ℂ} {e : OpenPartialHomeomorph S ℂ}
  {c : ℝ}

/-- A point of the source of the chart lies in the image of a subset `A` of the closed unit disc
exactly when its coordinate lies in the closed left half-plane and has its logarithmic polar
image in `A`. -/
theorem mem_image_iff (h : IsLogChart F K₀ dirs u₁ e c) {x : S} (hx : x ∈ e.source)
    {A : Set ℂ} (hA : A ⊆ closedBall 0 1) :
    x ∈ F '' A ↔ (e x).re ≤ 0 ∧ logPolar c u₁ (e x) ∈ A := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 := h.eq_logPolar z (hA hz) hx
    refine ⟨(h.re_nonpos _ hx).1 ⟨z, hA hz, rfl⟩, ?_⟩
    rw [← h1]
    exact hz
  · rintro ⟨hre, hmem⟩
    have h1 := (h.symm_eq (e.map_source hx) hre).2
    rw [e.left_inv hx] at h1
    exact ⟨_, hmem, h1.symm⟩

/-- **Radial segments in the chart.**  The image of the radial segment of length `r ≤ 1` in the
direction with the coordinate `i y` is, in the chart, the part `re w ≤ c * log r` of the
horizontal line at height `y`. -/
theorem mem_image_radialSegment_iff (h : IsLogChart F K₀ dirs u₁ e c) {x : S}
    (hx : x ∈ e.source) {y r : ℝ} (hy : |y| ≤ 8) (hr : 0 < r) (hr1 : r ≤ 1) {v : ℂ}
    (hv : v = logPolar c u₁ (y * I)) :
    x ∈ F '' radialSegment v r ↔ (e x).im = y ∧ (e x).re ≤ c * Real.log r := by
  have hc0 := h.pos
  have hvn : ‖v‖ = 1 := by
    rw [hv, norm_logPolar h.norm_eq_one]
    simp
  have hkey : ∀ t : ℝ, 0 < t →
      (t : ℂ) * v = logPolar c u₁ (((c * Real.log t : ℝ) : ℂ) + (y : ℂ) * I) := fun t ht => by
    rw [logPolar_add, logPolar_log hc0.ne' ht, hv, logPolar]
    ring
  rw [h.mem_image_iff hx (radialSegment_subset_closedBall hvn hr1)]
  constructor
  · rintro ⟨-, t, ht, heq⟩
    have heq' : (t : ℂ) * v = logPolar c u₁ (e x) := heq
    have ht0 : 0 < t := by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exfalso
        rw [← h0, ofReal_zero, zero_mul] at heq'
        exact logPolar_ne_zero h.ne_zero heq'.symm
      · exact h0
    rw [hkey t ht0] at heq'
    have h3 := logPolar_inj h.four_le h.ne_zero (by rw [im_add_mul_I]; exact hy)
      (h.abs_im_le (e.map_source hx)) heq'
    rw [← h3, im_add_mul_I, re_add_mul_I]
    exact ⟨rfl, mul_le_mul_of_nonneg_left (Real.log_le_log ht0 ht.2) hc0.le⟩
  · rintro ⟨him, hre⟩
    have hlog : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
    have hre0 : (e x).re ≤ 0 := hre.trans (mul_nonpos_of_nonneg_of_nonpos hc0.le hlog)
    refine ⟨hre0, Real.exp ((e x).re / c), ⟨(Real.exp_pos _).le, ?_⟩, ?_⟩
    · rw [← Real.exp_log hr]
      refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ hc0]
      linarith
    · change ((Real.exp ((e x).re / c) : ℝ) : ℂ) * v = logPolar c u₁ (e x)
      rw [hkey _ (Real.exp_pos _), Real.log_exp, mul_div_cancel₀ _ hc0.ne']
      congr 1
      exact Complex.ext (re_add_mul_I _ _) (by rw [im_add_mul_I, him])

variable [T2Space S]

/-- **The lens.**  There are an arc `α` from the centre `F 0` of the disc to the point with the
coordinate `i` and a closed disc `L` in the parametrised disc, with open interior, bounded by
`α` and the radius `β` that ends at this point.  In the chart, `α` consists of the part
`re w ≤ -1` of the real axis, the side of the unit square from `-1` to `-i`, and the part
`|im w| ≥ 1` of the imaginary axis; off the chart it consists of the rest of the radius in the
direction `u₁` and of the boundary circle. -/
theorem exists_lens (h : IsLogChart F K₀ dirs u₁ e c) :
    ∃ α L : Set S,
      Jordan.IsArc α (F 0) (e.symm I) ∧
      Jordan.IsArc (F '' radialSegment (logPolar c u₁ I) 1) (F 0) (e.symm I) ∧
      α ∩ F '' radialSegment (logPolar c u₁ I) 1 = {F 0, e.symm I} ∧
      IsDisk L (α ∪ F '' radialSegment (logPolar c u₁ I) 1) ∧
      IsOpen (L \ (α ∪ F '' radialSegment (logPolar c u₁ I) 1)) ∧
      L ⊆ F '' closedBall 0 1 ∧
      (∀ x ∈ e.source, (x ∈ α ↔ ((e x).im = 0 ∧ (e x).re ≤ -1) ∨
        ((e x).re + (e x).im = -1 ∧ (e x).re ≤ 0 ∧ (e x).im ≤ 0) ∨
        ((e x).re = 0 ∧ 1 ≤ |(e x).im|))) ∧
      ∀ x, x ∉ e.source →
        (x ∈ α ↔ x ∈ F '' radialSegment u₁ (Real.exp (-1 / c)) ∨ x ∈ F '' sphere 0 1) := by
  have hu := h.norm_eq_one
  have hu0 := h.ne_zero
  have hc0 := h.pos
  set w₀ := logPolar c u₁ I with hw₀
  set r₀ := Real.exp (-1 / c) with hr₀
  have hw₀n : ‖w₀‖ = 1 := by rw [hw₀, norm_logPolar hu, I_re, zero_div, Real.exp_zero]
  have hr₀pos : 0 < r₀ := Real.exp_pos _
  have hr₀lt : r₀ < 1 := by
    rw [hr₀, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hc0
  have hlogr₀ : c * Real.log r₀ = -1 := by
    rw [hr₀, Real.log_exp]
    field_simp
  -- points of the target of the chart
  have hT : ∀ w : ℂ, |w.re| + |w.im| ≤ 1 → w ∈ e.target := fun w hw => by
    rw [h.target]
    exact lt_of_le_of_lt hw (by norm_num)
  have hI : I ∈ e.target := hT I (by simp)
  have hnI : -I ∈ e.target := hT (-I) (by simp)
  have hn1 : (-1 : ℂ) ∈ e.target := hT (-1) (by simp)
  -- the pieces
  set β : Set S := F '' radialSegment w₀ 1 with hβ
  set ρ : Set S := F '' radialSegment u₁ r₀ with hρ
  set Ts : Set ℂ := {w | w.re + w.im = -1 ∧ w.re ≤ 0 ∧ w.im ≤ 0} with hTs
  set Tsh : Set ℂ := {w | w.re = 0 ∧ |w.im| ≤ 1} with hTsh
  have hTsT : Ts ⊆ e.target := fun w hw => hT w (by
    obtain ⟨h1, h2, h3⟩ := hw
    rw [abs_of_nonpos h2, abs_of_nonpos h3]
    linarith)
  have hTshT : Tsh ⊆ e.target := fun w hw => hT w (by
    obtain ⟨h1, h2⟩ := hw
    rw [h1, abs_zero, zero_add]
    exact h2)
  set s : Set S := e.symm '' Ts with hs
  set sh : Set S := e.symm '' Tsh with hsh
  have hss : s ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (hTsT hw)
  have hshs : sh ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (hTshT hw)
  -- the end points
  have hb : F w₀ = e.symm I := ((h.symm_eq hI (by simp)).2).symm
  have hq : F ((r₀ : ℂ) * u₁) = e.symm (-1) := by
    rw [(h.symm_eq hn1 (by simp)).2]
    congr 1
    rw [logPolar, hr₀, ofReal_exp, mul_comm]
    push_cast
    rfl
  -- the arcs
  have hβarc : Jordan.IsArc β (F 0) (e.symm I) := by
    have h1 := (isArc_radialSegment one_pos
      (norm_ne_zero_iff.1 (by rw [hw₀n]; exact one_ne_zero))).image
      (h.continuousOn.mono (radialSegment_subset_closedBall hw₀n le_rfl))
      (h.injOn.mono (radialSegment_subset_closedBall hw₀n le_rfl))
    rwa [ofReal_one, one_mul, hb] at h1
  have hρarc : Jordan.IsArc ρ (F 0) (e.symm (-1)) := by
    have h1 := (isArc_radialSegment hr₀pos hu0).image
      (h.continuousOn.mono (radialSegment_subset_closedBall hu hr₀lt.le))
      (h.injOn.mono (radialSegment_subset_closedBall hu hr₀lt.le))
    rwa [hq] at h1
  have hsarc : Jordan.IsArc s (e.symm (-1)) (e.symm (-I)) := by
    have h2 : Jordan.IsArc (segment ℝ (-1 : ℂ) (-I)) (-1) (-I) :=
      Jordan.isArc_segment fun h3 => by
        have := congrArg Complex.re h3
        simp at this
    have h3 : segment ℝ (-1 : ℂ) (-I) = Ts := by
      ext w
      constructor
      · rintro ⟨a, b, ha, hb', hab, rfl⟩
        refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
      · rintro ⟨h4, h5, h6⟩
        refine ⟨-w.re, -w.im, by linarith, by linarith, by linarith, ?_⟩
        apply Complex.ext <;> simp
    rw [h3] at h2
    exact h2.image (e.continuousOn_symm.mono hTsT) (e.symm.injOn.mono hTsT)
  have hsharc : Jordan.IsArc sh (e.symm I) (e.symm (-I)) := by
    have h2 : Jordan.IsArc (segment ℝ I (-I)) I (-I) :=
      Jordan.isArc_segment fun h3 => by
        have := congrArg Complex.im h3
        simp at this
        norm_num at this
    have h3 : segment ℝ I (-I) = Tsh := by
      ext w
      constructor
      · rintro ⟨a, b, ha, hb', hab, rfl⟩
        refine ⟨by simp, ?_⟩
        have h4 : (a • I + b • -I).im = a - b := by simp; ring
        rw [h4, abs_le]
        constructor <;> linarith
      · rintro ⟨h4, h5⟩
        rw [abs_le] at h5
        refine ⟨(1 + w.im) / 2, (1 - w.im) / 2, by linarith, by linarith, by ring, ?_⟩
        apply Complex.ext
        · simp [h4]
        · simp
          ring
    rw [h3] at h2
    exact h2.image (e.continuousOn_symm.mono hTshT) (e.symm.injOn.mono hTshT)
  -- the pieces in the chart
  have hβe : ∀ x ∈ e.source, (x ∈ β ↔ (e x).im = 1 ∧ (e x).re ≤ 0) := fun x hx => by
    have h1 := h.mem_image_radialSegment_iff hx (y := 1) (r := 1) (by norm_num) one_pos le_rfl
      (v := w₀) (by rw [hw₀, ofReal_one, one_mul])
    rwa [Real.log_one, mul_zero] at h1
  have hρe : ∀ x ∈ e.source, (x ∈ ρ ↔ (e x).im = 0 ∧ (e x).re ≤ -1) := fun x hx => by
    have h1 := h.mem_image_radialSegment_iff hx (y := 0) (r := r₀) (by norm_num) hr₀pos
      hr₀lt.le (v := u₁) (by simp [logPolar])
    rwa [hlogr₀] at h1
  have hse : ∀ x ∈ e.source, (x ∈ s ↔ e x ∈ Ts) := fun x hx => by
    rw [hs, e.symm_image_eq_source_inter_preimage hTsT]
    exact ⟨fun h1 => h1.2, fun h1 => ⟨hx, h1⟩⟩
  have hshe : ∀ x ∈ e.source, (x ∈ sh ↔ e x ∈ Tsh) := fun x hx => by
    rw [hsh, e.symm_image_eq_source_inter_preimage hTshT]
    exact ⟨fun h1 => h1.2, fun h1 => ⟨hx, h1⟩⟩
  -- the disc and its boundary circle
  have hdiff : F '' closedBall 0 1 \ F '' sphere 0 1 = F '' ball 0 1 := by
    rw [← h.injOn.image_sdiff_subset sphere_subset_closedBall, closedBall_sdiff_sphere]
  have hB : IsDisk (F '' closedBall 0 1) (F '' sphere 0 1) :=
    isDisk_closedBall.image_of_injOn h.continuousOn h.injOn
  have hBo : IsOpen (F '' closedBall 0 1 \ F '' sphere 0 1) := hdiff ▸ h.isOpen
  have hβB : β ⊆ F '' closedBall 0 1 :=
    image_mono (radialSegment_subset_closedBall hw₀n le_rfl)
  have hρB : ρ ⊆ F '' ball 0 1 := image_mono (radialSegment_subset_ball hu hr₀lt)
  have hsB : s ⊆ F '' closedBall 0 1 := fun x hx =>
    (h.re_nonpos x (hss hx)).2 ((hse x (hss hx)).1 hx).2.1
  have hshC : sh ⊆ F '' sphere 0 1 := fun x hx =>
    (h.mem_sphere_iff (hshs hx)).2 ((hshe x (hshs hx)).1 hx).1
  have hIC : e.symm I ∈ F '' sphere 0 1 :=
    (h.mem_sphere_iff (e.map_target hI)).2 (by rw [e.right_inv hI, I_re])
  have hnIC : e.symm (-I) ∈ F '' sphere 0 1 :=
    (h.mem_sphere_iff (e.map_target hnI)).2 (by rw [e.right_inv hnI, neg_re, I_re, neg_zero])
  -- the intersections
  have hρs : ρ ∩ s = {e.symm (-1)} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hρarc.right_mem, hsarc.left_mem⟩)
    rintro x ⟨hxρ, hxs⟩
    have hx := hss hxs
    obtain ⟨h1, h2⟩ := (hρe x hx).1 hxρ
    obtain ⟨h3, h4, h5⟩ := (hse x hx).1 hxs
    have h6 : e x = -1 := Complex.ext (by simp; linarith) (by simp; exact h1)
    rw [mem_singleton_iff, ← h6, e.left_inv hx]
  have hw₀ne : w₀ ≠ u₁ := fun h1 => by
    have h2 : logPolar c u₁ I = logPolar c u₁ 0 := by
      rw [← hw₀, h1]
      simp [logPolar]
    have h3 := logPolar_inj h.four_le hu0 (by simp) (by simp) h2
    exact I_ne_zero h3
  have hβρ : β ∩ ρ = {F 0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hβarc.left_mem, hρarc.left_mem⟩)
    rintro x ⟨⟨_, ⟨t, ht, rfl⟩, rfl⟩, ⟨_, ⟨t', ht', rfl⟩, hzz⟩⟩
    have h1 : (t' : ℂ) * u₁ = t * w₀ :=
      h.injOn (radialSegment_subset_closedBall hu hr₀lt.le ⟨t', ht', rfl⟩)
        (radialSegment_subset_closedBall hw₀n le_rfl ⟨t, ht, rfl⟩) hzz
    have h2 := (eq_zero_of_ofReal_mul_eq ht.1 ht'.1 hw₀n hu hw₀ne h1.symm).1
    rw [mem_singleton_iff]
    change F ((t : ℂ) * w₀) = F 0
    rw [h2, ofReal_zero, zero_mul]
  have hβs : β ∩ s = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxβ, hxs⟩
    have hx := hss hxs
    have h1 := ((hβe x hx).1 hxβ).1
    have h2 := ((hse x hx).1 hxs).2.2
    linarith
  have hβρs : β ∩ (ρ ∪ s) = {F 0} := by
    rw [inter_union_distrib_left, hβρ, hβs, union_empty]
  have hβC : β ∩ F '' sphere 0 1 = {e.symm I} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hβarc.right_mem, hIC⟩)
    rintro x ⟨⟨_, ⟨t, ht, rfl⟩, rfl⟩, ⟨z', hz', hzz⟩⟩
    have h1 : z' = (t : ℂ) * w₀ :=
      h.injOn (sphere_subset_closedBall hz')
        (radialSegment_subset_closedBall hw₀n le_rfl ⟨t, ht, rfl⟩) hzz
    have h2 : t = 1 := by
      have h3 := mem_sphere_zero_iff_norm.1 hz'
      rwa [h1, norm_mul, hw₀n, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at h3
    rw [mem_singleton_iff]
    change F ((t : ℂ) * w₀) = e.symm I
    rw [h2, ofReal_one, one_mul, hb]
  have hρC : ρ ∩ F '' sphere 0 1 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxρ, hxC⟩
    have h1 := hρB hxρ
    rw [← hdiff] at h1
    exact h1.2 hxC
  have hsC : s ∩ F '' sphere 0 1 = {e.symm (-I)} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hsarc.right_mem, hnIC⟩)
    rintro x ⟨hxs, hxC⟩
    have hx := hss hxs
    obtain ⟨h3, h4, h5⟩ := (hse x hx).1 hxs
    have h1 := (h.mem_sphere_iff hx).1 hxC
    have h6 : e x = -I := Complex.ext (by simp; exact h1) (by simp; linarith)
    rw [mem_singleton_iff, ← h6, e.left_inv hx]
  -- the crosscut
  have hρsarc : Jordan.IsArc (ρ ∪ s) (F 0) (e.symm (-I)) := hρarc.union hsarc hρs
  have hσ : Jordan.IsArc (β ∪ (ρ ∪ s)) (e.symm I) (e.symm (-I)) :=
    hβarc.symm.union hρsarc hβρs
  have hσB : β ∪ (ρ ∪ s) ⊆ F '' closedBall 0 1 :=
    union_subset hβB (union_subset (hρB.trans (image_mono ball_subset_closedBall)) hsB)
  have hρsC : (ρ ∪ s) ∩ F '' sphere 0 1 = {e.symm (-I)} := by
    rw [union_inter_distrib_right, hρC, hsC, empty_union]
  have hσC : (β ∪ (ρ ∪ s)) ∩ F '' sphere 0 1 = {e.symm I, e.symm (-I)} := by
    rw [union_inter_distrib_right, hβC, hρsC]
    rfl
  obtain ⟨Γ₁, Γ₂, E₁, E₂, hΓ₁, hΓ₂, hΓ, hΓ', hE₁, hE₂, hEE, -, hE₁o, hE₂o⟩ :=
    hB.exists_isDisk_of_crosscut hBo hσ hσB hσC
  -- the lens is the side of the crosscut with the long arc of the boundary circle
  have main : ∀ Γ L : Set S, Jordan.IsArc Γ (e.symm I) (e.symm (-I)) →
      sh ∪ Γ = F '' sphere 0 1 → sh ∩ Γ = {e.symm I, e.symm (-I)} →
      IsDisk L (β ∪ (ρ ∪ s) ∪ Γ) → IsOpen (L \ (β ∪ (ρ ∪ s) ∪ Γ)) →
      L ⊆ F '' closedBall 0 1 →
      ∃ α L : Set S, Jordan.IsArc α (F 0) (e.symm I) ∧ Jordan.IsArc β (F 0) (e.symm I) ∧
        α ∩ β = {F 0, e.symm I} ∧ IsDisk L (α ∪ β) ∧ IsOpen (L \ (α ∪ β)) ∧
        L ⊆ F '' closedBall 0 1 ∧
        (∀ x ∈ e.source, (x ∈ α ↔ ((e x).im = 0 ∧ (e x).re ≤ -1) ∨
          ((e x).re + (e x).im = -1 ∧ (e x).re ≤ 0 ∧ (e x).im ≤ 0) ∨
          ((e x).re = 0 ∧ 1 ≤ |(e x).im|))) ∧
        ∀ x, x ∉ e.source → (x ∈ α ↔ x ∈ ρ ∨ x ∈ F '' sphere 0 1) := by
    intro Γ L hΓarc hun hint hL hLo hLB
    have hΓC : Γ ⊆ F '' sphere 0 1 := hun ▸ subset_union_right
    have hΓmem : ∀ x, x ∈ Γ ↔
        x ∈ F '' sphere 0 1 ∧ (x ∉ sh ∨ x = e.symm I ∨ x = e.symm (-I)) := by
      intro x
      constructor
      · intro hx
        refine ⟨hΓC hx, ?_⟩
        by_cases hxsh : x ∈ sh
        · have h1 : x ∈ sh ∩ Γ := ⟨hxsh, hx⟩
          rw [hint] at h1
          exact Or.inr h1
        · exact Or.inl hxsh
      · rintro ⟨hxC, h1 | rfl | rfl⟩
        · rw [← hun] at hxC
          exact hxC.resolve_left h1
        · exact hΓarc.left_mem
        · exact hΓarc.right_mem
    have hαβ : ρ ∪ s ∪ Γ ∪ β = β ∪ (ρ ∪ s) ∪ Γ := by
      rw [union_comm (ρ ∪ s ∪ Γ) β, ← union_assoc]
    refine ⟨ρ ∪ s ∪ Γ, L, hρsarc.union hΓarc.symm ?_, hβarc, ?_, hαβ ▸ hL, hαβ ▸ hLo, hLB,
      fun x hx => ?_, fun x hx => ?_⟩
    · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hρsarc.right_mem, hΓarc.right_mem⟩)
      rintro x ⟨hx1, hx2⟩
      have h1 : x ∈ (ρ ∪ s) ∩ F '' sphere 0 1 := ⟨hx1, hΓC hx2⟩
      rwa [hρsC] at h1
    · refine Subset.antisymm ?_ ?_
      · rintro x ⟨hx1 | hx1, hx2⟩
        · have h1 : x ∈ β ∩ (ρ ∪ s) := ⟨hx2, hx1⟩
          rw [hβρs] at h1
          exact Or.inl h1
        · have h1 : x ∈ β ∩ F '' sphere 0 1 := ⟨hx2, hΓC hx1⟩
          rw [hβC] at h1
          exact Or.inr h1
      · rintro x (rfl | rfl)
        · exact ⟨Or.inl (Or.inl hρarc.left_mem), hβarc.left_mem⟩
        · exact ⟨Or.inr hΓarc.left_mem, hβarc.right_mem⟩
    · have hΓe : x ∈ Γ ↔ (e x).re = 0 ∧ 1 ≤ |(e x).im| := by
        rw [hΓmem, h.mem_sphere_iff hx, hshe x hx]
        constructor
        · rintro ⟨h1, h2 | rfl | rfl⟩
          · refine ⟨h1, ?_⟩
            by_contra h3
            exact h2 ⟨h1, (not_le.1 h3).le⟩
          · rw [e.right_inv hI]
            simp
          · rw [e.right_inv hnI]
            simp
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          by_cases h3 : |(e x).im| ≤ 1
          · right
            have h4 : |(e x).im| = 1 := le_antisymm h3 h2
            rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h4 with h5 | h5
            · left
              have h6 : e x = I := Complex.ext (by simp; exact h1) (by simp; exact h5)
              rw [← h6, e.left_inv hx]
            · right
              have h6 : e x = -I := Complex.ext (by simp; exact h1) (by simp; exact h5)
              rw [← h6, e.left_inv hx]
          · exact Or.inl fun h4 => h3 h4.2
      rw [mem_union, mem_union, hρe x hx, hse x hx, hΓe, or_assoc]
      rfl
    · rw [mem_union, mem_union]
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1
        · exact absurd (hss h1) hx
        · exact Or.inr (hΓC h1)
      · rintro (h1 | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr ((hΓmem x).2 ⟨h1, Or.inl fun h2 => hx (hshs h2)⟩)
  rcases hΓ₁.eq_or_eq_of_subset_union hΓ₂ hΓ' hsharc (hΓ ▸ hshC) with rfl | rfl
  · exact main Γ₂ E₂ hΓ₂ hΓ hΓ' hE₂ hE₂o (hEE ▸ subset_union_right)
  · exact main Γ₁ E₁ hΓ₁ (union_comm Γ₁ _ ▸ hΓ) (inter_comm Γ₁ _ ▸ hΓ') hE₁ hE₁o
      (hEE ▸ subset_union_left)

end IsLogChart

end MarkedSurface
