/-
Curves that keep their level across a strip.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandLine

/-!
# Curves level in a strip

On the two sides of a strip `k/2 ≤ re ≤ (k+1)/2` the level of a point relative to a winding `d`
is the lattice height below it, less `d` on the right side. A curve is level in the strip if the
two ends on the sides of each of its segments in the closed strip have one level. It suffices
that this is so for the segments through the open strip.

## Main definitions

* `Manifold3.SeifertIsotopy.sideLevel`, `Manifold3.SeifertIsotopy.IsLevelIn`

## Main results

* `Manifold3.SeifertIsotopy.isLevelIn_of_passages`: the segments through the open strip suffice.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Filter Complex

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The two sides of the strip with index `k`. -/
def stripSides (k : ℤ) : Set ℂ :=
  {z | z.re = k / 2 ∨ z.re = (k + 1) / 2}

/-- The level relative to the winding `d` of a point on a side of the strip with index `k`. -/
def sideLevel (d k : ℤ) (z : ℂ) : ℝ :=
  ⌊z.im⌋ - d * (2 * z.re - k)

/-- The segments of `g` in the closed strip keep the level. -/
def IsLevelIn (d k : ℤ) (g : ℝ → ℂ) : Prop :=
  ∀ s t, s ≤ t → MapsTo g (Icc s t) (spotStrip k) → g s ∈ stripSides k → g t ∈ stripSides k →
    sideLevel d k (g s) = sideLevel d k (g t)

theorem stripSides_subset_spotStrip (k : ℤ) : stripSides k ⊆ spotStrip k := by
  rintro z (h | h) <;> simp only [spotStrip, mem_setOf_eq, mem_Icc, h] <;> constructor <;> linarith

theorem isClosed_stripSides (k : ℤ) : IsClosed (stripSides k) :=
  (isClosed_eq continuous_re continuous_const).union (isClosed_eq continuous_re continuous_const)

theorem isClosed_spotStrip (k : ℤ) : IsClosed (spotStrip k) :=
  isClosed_Icc.preimage continuous_re

/-- A point of the closed strip off its sides is in the open one. -/
theorem re_mem_Ioo_of_notMem_sides {k : ℤ} {z : ℂ} (h : z ∈ spotStrip k) (h' : z ∉ stripSides k) :
    z.re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) :=
  ⟨lt_of_le_of_ne h.1 fun e => h' (Or.inl e.symm), lt_of_le_of_ne h.2 fun e => h' (Or.inr e)⟩

/-- Translation by the lattice carries sides to sides and shifts the level by its height. -/
theorem sideLevel_add (d k m n : ℤ) (z : ℂ) :
    sideLevel d (k + 2 * m) (z + (m + n * I)) = sideLevel d k z + n := by
  simp only [sideLevel, add_im, add_re, mul_im, mul_re, intCast_re, intCast_im, I_re, I_im,
    mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero, Int.floor_add_intCast]
  push_cast
  ring

theorem add_mem_stripSides_iff (k m n : ℤ) (z : ℂ) :
    z + (m + n * I) ∈ stripSides (k + 2 * m) ↔ z ∈ stripSides k := by
  simp only [stripSides, mem_setOf_eq, add_re, mul_re, intCast_re, intCast_im, I_re, I_im,
    mul_zero, zero_mul, sub_zero, add_zero, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  constructor <;> rintro (h | h)
  exacts [Or.inl (by linarith), Or.inr (by linarith), Or.inl (by linarith), Or.inr (by linarith)]

theorem add_mem_spotStrip_iff (k m n : ℤ) (z : ℂ) :
    z + (m + n * I) ∈ spotStrip (k + 2 * m) ↔ z ∈ spotStrip k := by
  simp only [spotStrip, mem_setOf_eq, mem_Icc, add_re, mul_re, intCast_re, intCast_im, I_re, I_im,
    mul_zero, zero_mul, sub_zero, add_zero, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by linarith, by linarith⟩

/-- On a side a point off the spots has no integral height. -/
theorem im_ne_intCast_of_side {k : ℤ} {z : ℂ} (h : z ∈ stripSides k) (hz : z ∉ spots) (n : ℤ) :
    z.im ≠ n := by
  intro e
  rcases h with h | h
  · exact hz ⟨k, n, h, e⟩
  · exact hz ⟨k + 1, n, by push_cast; exact h, e⟩

/-- Off the spots the level is locally constant along the sides. -/
theorem eventually_sideLevel_eq (d : ℤ) {k : ℤ} {z : ℂ} (h : z ∈ stripSides k) (hz : z ∉ spots) :
    ∀ᶠ w in 𝓝 z, w ∈ stripSides k → sideLevel d k w = sideLevel d k z := by
  have hne := im_ne_intCast_of_side h hz
  have hfl : ∀ᶠ w : ℂ in 𝓝 z, w.im ∈ Ioo (⌊z.im⌋ : ℝ) (⌊z.im⌋ + 1) :=
    continuous_im.continuousAt.eventually (Ioo_mem_nhds
      (lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hne _))) (Int.lt_floor_add_one _))
  have hre : ∀ᶠ w : ℂ in 𝓝 z, |w.re - z.re| < 1 / 2 :=
    ((continuous_re.sub continuous_const).abs.tendsto' z 0 (by simp)).eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [hfl, hre] with w hw hw' hws
  rw [abs_lt] at hw'
  have he : w.re = z.re := by
    rcases h with h | h <;> rcases hws with h' | h' <;> linarith
  simp only [sideLevel, he, Int.floor_eq_iff.2 ⟨hw.1.le, hw.2⟩]

/-- **The passages suffice.** A curve off the spots is level in a strip if so are its segments
through the open strip. -/
theorem isLevelIn_of_passages {d k : ℤ} {g : ℝ → ℂ} (hg : Continuous g) (hoff : ∀ t, g t ∉ spots)
    (h : ∀ s t, s < t → g s ∈ stripSides k → g t ∈ stripSides k →
      (∀ u ∈ Ioo s t, (g u).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) →
        sideLevel d k (g s) = sideLevel d k (g t)) :
    IsLevelIn d k g := by
  intro s t hst hmaps hs ht
  set S : Set ℝ := {u ∈ Icc s t | g u ∈ stripSides k}
  set T : Set ℝ := {u ∈ S | sideLevel d k (g u) = sideLevel d k (g s)}
  have hloc : ∀ u, g u ∈ stripSides k → ∀ᶠ w in 𝓝 u, g w ∈ stripSides k →
      sideLevel d k (g w) = sideLevel d k (g u) := fun u hu =>
    hg.continuousAt.eventually (eventually_sideLevel_eq d hu (hoff u))
  have hS : IsClosed S := isClosed_Icc.inter ((isClosed_stripSides k).preimage hg)
  -- the last side time with the first level is the end
  have hT : IsClosed T := isClosed_of_closure_subset fun u hu => by
    have huS : u ∈ S := hS.closure_subset (closure_mono (fun w hw => hw.1) hu)
    obtain ⟨w, hw, hwT⟩ := mem_closure_iff_nhds.1 hu _ (hloc u huS.2)
    exact ⟨huS, (hw hwT.1.2).symm.trans hwT.2⟩
  have hsT : s ∈ T := ⟨⟨left_mem_Icc.2 hst, hs⟩, rfl⟩
  have hTb : BddAbove T := ⟨t, fun u hu => hu.1.1.2⟩
  obtain ⟨⟨⟨hu1, hu2⟩, huS⟩, hul⟩ := hT.csSup_mem ⟨s, hsT⟩ hTb
  set u := sSup T
  rcases hu2.eq_or_lt with he | hut
  · rw [← he]
    exact hul.symm
  exfalso
  set Q : Set ℝ := {w ∈ Icc u t | g w ∈ stripSides k ∧ u < w}
  have hQt : t ∈ Q := ⟨right_mem_Icc.2 hu2, ht, hut⟩
  have hQne : Q.Nonempty := ⟨t, hQt⟩
  have hQb : BddBelow Q := ⟨u, fun w hw => hw.1.1⟩
  set q := sInf Q
  have huq : u ≤ q := le_csInf hQne fun w hw => hw.1.1
  have hqS : g q ∈ stripSides k :=
    ((isClosed_stripSides k).preimage hg).closure_subset_iff.2 (fun w (hw : w ∈ Q) => hw.2.1)
      (csInf_mem_closure hQne hQb)
  rcases huq.eq_or_lt with he | huq
  · -- side times accumulate at `u` from above
    obtain ⟨w, hw, hwQ⟩ := mem_closure_iff_nhds.1 (csInf_mem_closure hQne hQb) _
      (show {w | g w ∈ stripSides k → sideLevel d k (g w) = sideLevel d k (g u)} ∈ 𝓝 (sInf Q) by
        show _ ∈ 𝓝 q
        rw [← he]; exact hloc u huS)
    have hwT : w ∈ T := ⟨⟨⟨hu1.trans hwQ.1.1, hwQ.1.2⟩, hwQ.2.1⟩, (hw hwQ.2.1).trans hul⟩
    exact (le_csSup hTb hwT).not_gt hwQ.2.2
  · have hqt : q ≤ t := csInf_le hQb hQt
    have hlev := h u q huq huS hqS fun w hw => re_mem_Ioo_of_notMem_sides
      (hmaps ⟨hu1.trans hw.1.le, hw.2.le.trans hqt⟩) fun hws =>
        (csInf_le hQb ⟨⟨hw.1.le, hw.2.le.trans hqt⟩, hws, hw.1⟩).not_gt hw.2
    exact (le_csSup hTb ⟨⟨⟨hu1.trans huq.le, hqt⟩, hqS⟩, hlev.symm.trans hul⟩).not_gt huq

/-- Between a time in the strip and one outside there is a side time. -/
theorem exists_side_between {k : ℤ} {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (h : g a ∈ spotStrip k ↔ g b ∉ spotStrip k) : ∃ w ∈ Icc a b, g w ∈ stripSides k := by
  obtain ⟨c, e, hce, hc', he⟩ : ∃ c e, uIcc c e = Icc a b ∧ g c ∈ spotStrip k ∧
      g e ∉ spotStrip k := by
    by_cases ha : g a ∈ spotStrip k
    · exact ⟨a, b, uIcc_of_le hab, ha, h.1 ha⟩
    · exact ⟨b, a, uIcc_of_ge hab, by_contra fun hb => ha (h.2 hb), ha⟩
  rw [← hce]
  have hiv := intermediate_value_uIcc (f := fun t => (g t).re) (a := c) (b := e)
    ((continuous_re.comp hg).continuousOn)
  rcases (not_and_or.1 he : ¬_ ∨ ¬_) with h' | h'
  · obtain ⟨w, hw, hwe⟩ := hiv (Icc_subset_uIcc' ⟨(not_le.1 h').le, hc'.1⟩)
    exact ⟨w, hw, Or.inl hwe⟩
  · obtain ⟨w, hw, hwe⟩ := hiv (Icc_subset_uIcc ⟨hc'.2, (not_le.1 h').le⟩)
    exact ⟨w, hw, Or.inr hwe⟩

namespace IsLevelIn

variable {d k : ℤ} {g : ℝ → ℂ}

/-- The last side time up to a time of the strip, for a curve that was once outside. -/
def lastSide (k : ℤ) (g : ℝ → ℂ) (t : ℝ) : ℝ :=
  sSup {u | u ≤ t ∧ g u ∈ stripSides k}

/-- Once outside, a curve has a last side time, and stays in the strip from there. -/
theorem lastSide_spec (hg : Continuous g) {t : ℝ} (ht : g t ∈ spotStrip k)
    (hout : ∃ u ≤ t, g u ∉ spotStrip k) :
    lastSide k g t ≤ t ∧ g (lastSide k g t) ∈ stripSides k ∧
      MapsTo g (Icc (lastSide k g t) t) (spotStrip k) := by
  obtain ⟨u₀, hu₀t, hu₀⟩ := hout
  set Q := {u | u ≤ t ∧ g u ∈ stripSides k}
  obtain ⟨w₀, hw₀, hw₀s⟩ := exists_side_between hg hu₀t (iff_of_false hu₀ (not_not_intro ht))
  have hne : Q.Nonempty := ⟨w₀, hw₀.2, hw₀s⟩
  have hb : BddAbove Q := ⟨t, fun u hu => hu.1⟩
  have hcl : IsClosed Q := (isClosed_Iic.inter ((isClosed_stripSides k).preimage hg) :)
  obtain ⟨h1, h2⟩ := hcl.csSup_mem hne hb
  refine ⟨h1, h2, fun u hu => by_contra fun hu' => ?_⟩
  obtain ⟨w, hw, hws⟩ := exists_side_between hg hu.2 (iff_of_false hu' (not_not_intro ht))
  rcases (hu.1 : lastSide k g t ≤ u).eq_or_lt with he | hlt
  · exact hu' (stripSides_subset_spotStrip k (he ▸ h2))
  · exact ((le_csSup hb ⟨hw.2, hws⟩).trans_lt (hlt.trans_le hw.1)).false

/-- **The level of a point of a curve in the strip**, that of its last side time, is locally
constant on the times in the strip. -/
theorem eventually_lastSide_eq (hl : IsLevelIn d k g) (hg : Continuous g)
    (hoff : ∀ t, g t ∉ spots) {t : ℝ} (ht : g t ∈ spotStrip k)
    (hout : ∀ s, ∃ u ≤ s, g u ∉ spotStrip k) :
    ∀ᶠ w in 𝓝 t, g w ∈ spotStrip k →
      sideLevel d k (g (lastSide k g w)) = sideLevel d k (g (lastSide k g t)) := by
  obtain ⟨hu, hus, hum⟩ := lastSide_spec hg ht (hout t)
  by_cases hts : g t ∈ stripSides k
  · have hlt : lastSide k g t = t :=
      le_antisymm hu (le_csSup ⟨t, fun u hu => hu.1⟩ ⟨le_rfl, hts⟩)
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.1 (hg.continuousAt.eventually (eventually_sideLevel_eq d hts (hoff t)))
    filter_upwards [Metric.ball_mem_nhds t hδ] with w hw hws
    obtain ⟨hv, hvs, hvm⟩ := lastSide_spec hg hws (hout w)
    have hclose : ∀ u ∈ uIcc t w, dist u t < δ := fun u hu => by
      rw [Real.dist_eq]
      rw [Metric.mem_ball, Real.dist_eq] at hw
      exact (abs_sub_left_of_mem_uIcc hu).trans_lt hw
    rw [hlt]
    rcases le_total t w with htw | hwt
    · exact hball (hclose _ (Icc_subset_uIcc ⟨le_csSup ⟨w, fun u hu => hu.1⟩ ⟨htw, hts⟩, hv⟩)) hvs
    -- either the segment up to `t` is in the strip, or a side time lies between
    by_cases hin : MapsTo g (Icc w t) (spotStrip k)
    · exact hl _ t (hv.trans hwt) (fun u hu => (le_total u w).elim (fun h => hvm ⟨hu.1, h⟩)
        fun h => hin ⟨h, hu.2⟩) hvs hts
    · obtain ⟨u, hu', hus'⟩ : ∃ u ∈ Icc w t, g u ∉ spotStrip k := by
        simpa [MapsTo, not_forall, and_assoc] using hin
      -- the exit from the strip after `w`
      set Q := {x ∈ Icc w u | g x ∈ stripSides k}
      have hQne : Q.Nonempty := exists_side_between hg hu'.1 (iff_of_true hws hus')
      have hQb : BddBelow Q := ⟨w, fun x hx => hx.1.1⟩
      have hQc : IsClosed Q := (isClosed_Icc.inter ((isClosed_stripSides k).preimage hg) :)
      obtain ⟨⟨hq1, hq2⟩, hqs⟩ := hQc.csInf_mem hQne hQb
      refine (hl _ (sInf Q) (hv.trans hq1) (fun x hx => ?_) hvs hqs).trans
        (hball (hclose _ (Icc_subset_uIcc' ⟨hq1, hq2.trans hu'.2⟩)) hqs)
      rcases le_total x w with h | h
      · exact hvm ⟨hx.1, h⟩
      rcases hx.2.eq_or_lt with rfl | hxq
      · exact stripSides_subset_spotStrip k hqs
      by_contra hx'
      obtain ⟨y, hy, hye⟩ := exists_side_between hg h (iff_of_true hws hx')
      exact ((csInf_le hQb ⟨⟨hy.1, hy.2.trans (hx.2.trans hq2)⟩, hye⟩).trans hy.2).not_gt hxq
  · -- inside the open strip nothing changes
    have hre := re_mem_Ioo_of_notMem_sides ht hts
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (((continuous_re.comp hg).continuousAt (x := t)).eventually (isOpen_Ioo.mem_nhds hre))
    filter_upwards [Metric.ball_mem_nhds t hδ] with w hw hws
    have hno : ∀ u ∈ uIcc t w, g u ∉ stripSides k := fun u hu hus' => by
      have := hball (show dist u t < δ by
        rw [Real.dist_eq]
        rw [Metric.mem_ball, Real.dist_eq] at hw
        exact (abs_sub_left_of_mem_uIcc hu).trans_lt hw)
      rcases hus' with h | h <;> simp only [comp_apply, h, mem_Ioo, lt_self_iff_false, false_and,
        and_false] at this
    have hset : {u | u ≤ w ∧ g u ∈ stripSides k} = {u | u ≤ t ∧ g u ∈ stripSides k} := by
      ext u
      refine ⟨fun ⟨h, hs⟩ => ⟨?_, hs⟩, fun ⟨h, hs⟩ => ⟨?_, hs⟩⟩ <;> by_contra hc
      · exact hno u (Icc_subset_uIcc ⟨(not_le.1 hc).le, h⟩) hs
      · exact hno u (Icc_subset_uIcc' ⟨(not_le.1 hc).le, h⟩) hs
    simp only [lastSide, hset]

end IsLevelIn

end Manifold3.SeifertIsotopy

end
