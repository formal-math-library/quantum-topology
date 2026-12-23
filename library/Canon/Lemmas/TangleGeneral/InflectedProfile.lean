import Canon.Lemmas.TangleGeneral.PairProfile
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Heights with inflections of one sense

Let a smooth height on an open interval have a positive third derivative wherever the second
vanishes, and let this happen at time `0`, in the gap.  When the height is proper onto the levels
between bottom and top, its critical values lie in the gap and it rises somewhere below and
somewhere above the gap, it is a pair profile on a bounded interval.

## Main results

* `TangleGeneral.IsPairProfile.of_inflected`: the profile.
* `TangleGeneral.deriv_pos_of_inflection`: a degenerate least slope.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral

variable {D : Set ℝ} {bot lo hi top : ℝ} {h : ℝ → ℝ}

/-- Where every zero of a derivative is crossed upwards, the function has one zero at most: after
a zero it is positive. -/
theorem pos_of_upward_zeros (hc : D.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f D) (hup : ∀ v ∈ D, f v = 0 → 0 < deriv f v) {u v : ℝ} (hu : u ∈ D)
    (hv : v ∈ D) (huv : u < v) (hu0 : f u = 0) : 0 < f v := by
  have hsub : Icc u v ⊆ D := hc.out hu hv
  -- a point just after `u` at which the function is positive
  have hd : HasDerivAt f (deriv f u) u :=
    (differentiableAt_of_deriv_ne_zero (hup u hu hu0).ne').hasDerivAt
  obtain ⟨w, hw, hwf⟩ : ∃ w ∈ Ioo u v, 0 < f w := by
    have h₁ : ∀ᶠ w in 𝓝[>] u, 0 < slope f u w :=
      ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun w hw ↦ ne_of_gt hw)
        ).eventually_const_lt (hup u hu hu0)
    obtain ⟨w, hw, hwI⟩ := (h₁.and (Ioo_mem_nhdsGT huv)).exists
    refine ⟨w, hwI, ?_⟩
    rw [slope_def_field, hu0, sub_zero] at hw
    exact (div_pos_iff_of_pos_right (sub_pos.2 hwI.1)).1 hw
  by_contra hle
  -- the first zero after it
  set Z := Icc w v ∩ f ⁻¹' Iic 0
  have hZc : IsClosed Z :=
    (hf.mono fun x hx ↦ hsub ⟨hw.1.le.trans hx.1, hx.2⟩).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  obtain ⟨z, hz, hzmin⟩ : ∃ z, IsLeast Z z :=
    (isCompact_Icc.of_isClosed_subset hZc inter_subset_left).exists_isLeast
      ⟨v, ⟨hw.2.le, le_rfl⟩, not_lt.1 hle⟩
  have hzD : z ∈ D := hsub ⟨hw.1.le.trans hz.1.1, hz.1.2⟩
  have hwz : w < z := hz.1.1.lt_of_ne fun e ↦ (hwf.not_ge (e ▸ hz.2))
  have hz0 : f z = 0 := by
    refine le_antisymm hz.2 (not_lt.1 fun hneg ↦ ?_)
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo' hwz.le
      (hf.mono fun x hx ↦ hsub ⟨hw.1.le.trans hx.1, hx.2.trans hz.1.2⟩) ⟨hneg, hwf⟩
    exact hy.2.not_ge (hzmin ⟨⟨hy.1.le, hy.2.le.trans hz.1.2⟩, hy0.le⟩)
  have hdz : HasDerivAt f (deriv f z) z :=
    (differentiableAt_of_deriv_ne_zero (hup z hzD hz0).ne').hasDerivAt
  have h₁ : ∀ᶠ y in 𝓝[<] z, 0 < slope f z y :=
    ((hasDerivAt_iff_tendsto_slope.1 hdz).mono_left (nhdsWithin_mono _ fun y hy ↦ ne_of_lt hy)
      ).eventually_const_lt (hup z hzD hz0)
  obtain ⟨y, hy, hyI⟩ := (h₁.and (Ioo_mem_nhdsLT hwz)).exists
  rw [slope_def_field, hz0, sub_zero] at hy
  exact hyI.2.not_ge (hzmin ⟨⟨hyI.1.le, hyI.2.le.trans hz.1.2⟩,
    ((div_pos_iff.1 hy).resolve_left fun h ↦ (sub_neg.2 hyI.2).not_gt h.2).1.le⟩)

/-- Times read backwards, values too. -/
private theorem deriv_backwards (f : ℝ → ℝ) :
    (deriv fun v ↦ -f (-v)) = fun v ↦ deriv f (-v) := by
  funext v
  rw [deriv.fun_neg, deriv_comp_neg, neg_neg]

/-- Where every zero of a derivative is crossed upwards, before a zero the function is
negative. -/
theorem neg_of_upward_zeros (hc : D.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f D) (hup : ∀ v ∈ D, f v = 0 → 0 < deriv f v) {u v : ℝ} (hu : u ∈ D)
    (hv : v ∈ D) (hvu : v < u) (hu0 : f u = 0) : f v < 0 := by
  have := pos_of_upward_zeros (hc.preimage_anti fun a b h ↦ neg_le_neg h)
    (f := fun x ↦ -f (-x)) (hf.comp continuous_neg.continuousOn fun x hx ↦ hx).neg
    (fun x hx e ↦ by
      rw [deriv_backwards]
      exact hup _ hx (neg_eq_zero.1 e))
    (u := -u) (v := -v) (by simpa using hu) (by simpa using hv) (neg_lt_neg hvu) (by simp [hu0])
  simpa using this

/-- A height whose inflections are of one sense rises at all times but that of a degenerate
one. -/
theorem deriv_pos_of_inflection (hD : IsOpen D) (hc : D.OrdConnected) (h0 : (0 : ℝ) ∈ D)
    (hs : ContDiffOn ℝ ∞ h D)
    (hup : ∀ v ∈ D, deriv (deriv h) v = 0 → 0 < deriv (deriv (deriv h)) v)
    (h1 : deriv h 0 = 0) (h2 : deriv (deriv h) 0 = 0) {v : ℝ} (hv : v ∈ D) (hv0 : v ≠ 0) :
    0 < deriv h v := by
  have hd := hs.deriv_of_isOpen hD (m := ∞) le_rfl
  have h₂ := (hd.deriv_of_isOpen hD (m := ∞) le_rfl).continuousOn
  rw [← h1]
  rcases hv0.lt_or_gt with hlt | hgt
  · refine strictAntiOn_of_deriv_neg (hc.inter ordConnected_Iic).convex
      (hd.continuousOn.mono inter_subset_left) (fun u hu ↦ ?_) ⟨hv, hlt.le⟩
      ⟨h0, mem_Iic.2 le_rfl⟩ hlt
    rw [interior_inter, hD.interior_eq, interior_Iic] at hu
    exact neg_of_upward_zeros hc h₂ hup h0 hu.1 hu.2 h2
  · refine strictMonoOn_of_deriv_pos (hc.inter ordConnected_Ici).convex
      (hd.continuousOn.mono inter_subset_left) (fun u hu ↦ ?_) ⟨h0, mem_Ici.2 le_rfl⟩
      ⟨hv, hgt.le⟩ hgt
    rw [interior_inter, hD.interior_eq, interior_Ici] at hu
    exact pos_of_upward_zeros hc h₂ hup h0 hu.1 hu.2 h2

/-- A difference of heights is a slope between times the difference of times. -/
private theorem exists_deriv_mul_eq_sub (hD : IsOpen D) (hc : D.OrdConnected)
    (hs : ContDiffOn ℝ ∞ h D) {u w : ℝ} (hu : u ∈ D) (hw : w ∈ D) (huw : u < w) :
    ∃ x ∈ Ioo u w, x ∈ D ∧ h w - h u = deriv h x * (w - u) := by
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope h (deriv h) huw
    (hs.continuousOn.mono (hc.out hu hw)) fun x hx ↦
      hasDerivAt_deriv_of_mem hD hs (hc.out hu hw (Ioo_subset_Icc_self hx))
  exact ⟨x, hx, hc.out hu hw (Ioo_subset_Icc_self hx),
    by rw [e, div_mul_cancel₀ _ (sub_pos.2 huw).ne']⟩

/-- When the slope increases after time `0` and its zeros are above `lo`, a point below `lo` at
which the height rises comes before time `0`. -/
private theorem neg_of_rise_le (hD : IsOpen D) (hc : D.OrdConnected) (h0 : (0 : ℝ) ∈ D)
    (hs : ContDiffOn ℝ ∞ h D) (hmono : StrictMonoOn (deriv h) (D ∩ Ici 0))
    (hcrit : ∀ v ∈ D, deriv h v = 0 → lo < h v) (hgap : lo < h 0) {a : ℝ} (haD : a ∈ D)
    (halo : h a ≤ lo) (hapos : 0 < deriv h a) : a < 0 := not_le.1 fun ha ↦ by
  rcases ha.eq_or_lt with rfl | ha
  · exact halo.not_gt hgap
  obtain ⟨x, hx, hxD, e⟩ := exists_deriv_mul_eq_sub hD hc hs h0 haD ha
  have hx' : deriv h x < 0 :=
    neg_of_mul_neg_left (e ▸ sub_neg.2 (halo.trans_lt hgap)) (sub_pos.2 ha).le
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hx.2.le
    ((hs.deriv_of_isOpen hD (m := ∞) le_rfl).continuousOn.mono (hc.out hxD haD)) ⟨hx', hapos⟩
  have hzD := hc.out hxD haD (Ioo_subset_Icc_self hz)
  obtain ⟨y, hy, hyD, e'⟩ := exists_deriv_mul_eq_sub hD hc hs hzD haD hz.2
  have hypos : 0 < deriv h y := hz0 ▸ hmono ⟨hzD, (hx.1.trans hz.1).le⟩
    ⟨hyD, ((hx.1.trans hz.1).trans hy.1).le⟩ hy.1
  have := mul_pos hypos (sub_pos.2 hz.2)
  linarith [hcrit z hzD hz0]

/-- When the slope decreases up to time `0` and is positive somewhere, and its zeros and the
height at `0` are below `hi`, the height stays below `hi` up to time `0`. -/
private theorem lt_of_nonpos (hD : IsOpen D) (hc : D.OrdConnected) (h0 : (0 : ℝ) ∈ D)
    (hs : ContDiffOn ℝ ∞ h D) (hanti : StrictAntiOn (deriv h) (D ∩ Iic 0))
    (hcrit : ∀ v ∈ D, deriv h v = 0 → h v < hi) (hgap : h 0 < hi) {a : ℝ} (haD : a ∈ D)
    (ha0 : a < 0) (hapos : 0 < deriv h a) {v : ℝ} (hv : v ∈ D) (hv0 : v ≤ 0) : h v < hi :=
  not_le.1 fun hhi ↦ by
    rcases hv0.eq_or_lt with rfl | hv0
    · exact hhi.not_gt hgap
    obtain ⟨x, hx, hxD, e⟩ := exists_deriv_mul_eq_sub hD hc hs hv h0 hv0
    have hx' : deriv h x < 0 :=
      neg_of_mul_neg_left (e ▸ sub_neg.2 (hgap.trans_le hhi)) (sub_pos.2 hv0).le
    have hax : a < x := not_le.1 fun h' ↦ (hapos.trans_le
      (hanti.antitoneOn ⟨hxD, h'.trans ha0.le⟩ ⟨haD, ha0.le⟩ h')).not_gt hx'
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hax.le
      ((hs.deriv_of_isOpen hD (m := ∞) le_rfl).continuousOn.mono (hc.out haD hxD)) ⟨hx', hapos⟩
    have hzD := hc.out haD hxD (Ioo_subset_Icc_self hz)
    have hzneg : z < 0 := hz.2.trans hx.2
    rcases lt_trichotomy v z with hvz | rfl | hzv
    · obtain ⟨y, hy, hyD, e'⟩ := exists_deriv_mul_eq_sub hD hc hs hv hzD hvz
      have hypos : 0 < deriv h y :=
        hz0 ▸ hanti ⟨hyD, (hy.2.trans hzneg).le⟩ ⟨hzD, hzneg.le⟩ hy.2
      have := mul_pos hypos (sub_pos.2 hvz)
      linarith [hcrit z hzD hz0]
    · exact (hcrit v hzD hz0).not_ge hhi
    · obtain ⟨y, hy, hyD, e'⟩ := exists_deriv_mul_eq_sub hD hc hs hzD hv hzv
      have hyneg : deriv h y < 0 :=
        hz0 ▸ hanti ⟨hzD, hzneg.le⟩ ⟨hyD, (hy.2.trans hv0).le⟩ hy.1
      have := mul_neg_of_neg_of_pos hyneg (sub_pos.2 hzv)
      linarith [hcrit z hzD hz0]

/-- A height proper onto the levels above `bot` which stays below a value of itself far back
falls below every such level far back. -/
private theorem exists_forall_lt (hD : IsOpen D) (hin : ∀ v ∈ D, h v ∈ Ioo bot top)
    (hproper : ∀ p q, bot < p → q < top → IsCompact (D ∩ h ⁻¹' Icc p q)) {a : ℝ} (haD : a ∈ D)
    (hle : ∀ v ∈ D, v ≤ a → h v ≤ h a) {y : ℝ} (hy : bot < y) :
    ∃ c ∈ D, ∀ v ∈ D, v ≤ c → h v < y := by
  obtain ⟨p, hp, hp'⟩ := exists_between (lt_min hy (hin a haD).1)
  obtain ⟨b, hb, hbmin⟩ := (hproper p (h a) hp (hin a haD).2).exists_isLeast
    ⟨a, haD, (hp'.trans_le (min_le_right _ _)).le, le_rfl⟩
  have hba : b ≤ a := hbmin ⟨haD, (hp'.trans_le (min_le_right _ _)).le, le_rfl⟩
  obtain ⟨c, hcb, hcD⟩ : ∃ c, c < b ∧ c ∈ D := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hD b hb.1
    exact ⟨b - δ / 2, by linarith, hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith)⟩
  refine ⟨c, hcD, fun v hv hvc ↦ ?_⟩
  have hvb : v < b := hvc.trans_lt hcb
  exact (not_le.1 fun h' ↦ hvb.not_ge (hbmin ⟨hv, h', hle v hv (hvb.le.trans hba)⟩)).trans
    (hp'.trans_le (min_le_left _ _))

/-- The facts before time `0`. -/
private theorem inflected_left (hD : IsOpen D) (hc : D.OrdConnected) (h0 : (0 : ℝ) ∈ D)
    (hs : ContDiffOn ℝ ∞ h D)
    (hup : ∀ v ∈ D, deriv (deriv h) v = 0 → 0 < deriv (deriv (deriv h)) v)
    (h2 : deriv (deriv h) 0 = 0) (hin : ∀ v ∈ D, h v ∈ Ioo bot top)
    (hproper : ∀ p q, bot < p → q < top → IsCompact (D ∩ h ⁻¹' Icc p q))
    (hcrit : ∀ v ∈ D, deriv h v = 0 → h v ∈ Ioo lo hi) (hgap : h 0 ∈ Ioo lo hi)
    (hrise : ∃ v ∈ D, h v ≤ lo ∧ 0 < deriv h v) :
    (∀ v ∈ D, v < 0 → deriv (deriv h) v < 0) ∧ (∃ a ∈ D, a < 0 ∧ 0 < deriv h a) ∧
      (∀ v ∈ D, v ≤ 0 → h v < hi) ∧ (∀ y, bot < y → ∃ a ∈ D, ∀ v ∈ D, v ≤ a → h v < y) ∧
      ∃ R, ∀ v ∈ D, -R ≤ v := by
  have h₁ := hs.deriv_of_isOpen hD (m := ∞) le_rfl
  have h₂ := (h₁.deriv_of_isOpen hD (m := ∞) le_rfl).continuousOn
  have hneg : ∀ v ∈ D, v < 0 → deriv (deriv h) v < 0 := fun v hv hv0 ↦
    neg_of_upward_zeros hc h₂ hup h0 hv hv0 h2
  have hanti : StrictAntiOn (deriv h) (D ∩ Iic 0) :=
    strictAntiOn_of_deriv_neg (hc.inter ordConnected_Iic).convex
      (h₁.continuousOn.mono inter_subset_left) fun v hv ↦ by
        rw [interior_inter, hD.interior_eq, interior_Iic] at hv
        exact hneg v hv.1 hv.2
  have hmono : StrictMonoOn (deriv h) (D ∩ Ici 0) :=
    strictMonoOn_of_deriv_pos (hc.inter ordConnected_Ici).convex
      (h₁.continuousOn.mono inter_subset_left) fun v hv ↦ by
        rw [interior_inter, hD.interior_eq, interior_Ici] at hv
        exact pos_of_upward_zeros hc h₂ hup h0 hv.1 hv.2 h2
  obtain ⟨a, haD, halo, hapos⟩ := hrise
  have ha0 : a < 0 :=
    neg_of_rise_le hD hc h0 hs hmono (fun v hv e ↦ (hcrit v hv e).1) hgap.1 haD halo hapos
  have hfar : ∀ v ∈ D, v ≤ a → deriv h a * (a - v) ≤ h a - h v := fun v hv hva ↦ by
    rcases hva.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨x, hx, hxD, e⟩ := exists_deriv_mul_eq_sub hD hc hs hv haD hlt
    rw [e]
    exact mul_le_mul_of_nonneg_right (hanti.antitoneOn ⟨hxD, hx.2.le.trans ha0.le⟩
      ⟨haD, ha0.le⟩ hx.2.le) (sub_nonneg.2 hva)
  refine ⟨hneg, ⟨a, haD, ha0, hapos⟩, fun v hv hv0 ↦
    lt_of_nonpos hD hc h0 hs hanti (fun v hv e ↦ (hcrit v hv e).2) hgap.2 haD ha0 hapos hv hv0,
    fun y hy ↦ exists_forall_lt hD hin hproper haD
      (fun v hv hva ↦ by nlinarith [hfar v hv hva]) hy,
    ⟨|a| + (h a - bot) / deriv h a, fun v hv ↦ ?_⟩⟩
  have hnn : 0 ≤ (h a - bot) / deriv h a := div_nonneg (sub_nonneg.2 (hin a haD).1.le) hapos.le
  rcases le_total v a with hva | hva
  · have hle : deriv h a * (a - v) ≤ h a - bot :=
      (hfar v hv hva).trans (by linarith [(hin v hv).1])
    have : a - v ≤ (h a - bot) / deriv h a := (le_div_iff₀ hapos).2 (by linarith)
    linarith [neg_abs_le a]
  · linarith [neg_abs_le a]

/-- **Inflections of one sense make a pair profile.** -/
theorem IsPairProfile.of_inflected (hD : IsOpen D) (hc : D.OrdConnected) (h0 : (0 : ℝ) ∈ D)
    (hs : ContDiffOn ℝ ∞ h D)
    (hup : ∀ v ∈ D, deriv (deriv h) v = 0 → 0 < deriv (deriv (deriv h)) v)
    (h2 : deriv (deriv h) 0 = 0) (hin : ∀ v ∈ D, h v ∈ Ioo bot top)
    (hproper : ∀ p q, bot < p → q < top → IsCompact (D ∩ h ⁻¹' Icc p q))
    (hcrit : ∀ v ∈ D, deriv h v = 0 → h v ∈ Ioo lo hi) (hgap : h 0 ∈ Ioo lo hi)
    (hlow : ∃ v ∈ D, h v ≤ lo ∧ 0 < deriv h v) (hhigh : ∃ v ∈ D, hi ≤ h v ∧ 0 < deriv h v) :
    IsPairProfile D bot lo hi top h ∧ ∃ R, ∀ v ∈ D, |v| ≤ R := by
  obtain ⟨hneg, hrl, hbelow, hbot, R, hR⟩ :=
    inflected_left hD hc h0 hs hup h2 hin hproper hcrit hgap hlow
  have e₁ : (deriv fun v ↦ -h (-v)) = fun v ↦ deriv h (-v) := deriv_backwards h
  have e₂ : deriv (deriv fun v ↦ -h (-v)) = fun v ↦ -deriv (deriv h) (-v) := by
    rw [e₁]
    funext v
    exact deriv_comp_neg (f := deriv h) (x := v)
  have e₃ : deriv (deriv (deriv fun v ↦ -h (-v))) = fun v ↦ deriv (deriv (deriv h)) (-v) := by
    rw [e₂]
    exact deriv_backwards _
  obtain ⟨hneg', ⟨b, hb, hb0, hbd⟩, habove, htop, R', hR'⟩ := inflected_left (D := -D)
    (h := fun v ↦ -h (-v)) (bot := -top) (lo := -hi) (hi := -lo) (top := -bot) hD.neg
    (hc.preimage_anti fun a b h ↦ neg_le_neg h) (by simpa using h0)
    ((hs.comp contDiff_neg.contDiffOn fun x hx ↦ hx).neg)
    (fun v hv e ↦ by
      rw [e₃]
      rw [e₂] at e
      exact hup _ hv (neg_eq_zero.1 e))
    (by rw [e₂]; simp [h2])
    (fun v hv ↦ ⟨neg_lt_neg (hin _ hv).2, neg_lt_neg (hin _ hv).1⟩)
    (fun p q hp hq ↦ by
      have := (hproper (-q) (-p) (by linarith) (by linarith)).image continuous_neg
      rw [image_neg_eq_neg] at this
      convert this using 1
      ext v
      simp [le_neg, neg_le, and_comm])
    (fun v hv e ↦ by
      rw [e₁] at e
      exact ⟨neg_lt_neg (hcrit _ hv e).2, neg_lt_neg (hcrit _ hv e).1⟩)
    (by simpa using ⟨hgap.2, hgap.1⟩)
    (by
      obtain ⟨v, hv, hv', hd⟩ := hhigh
      exact ⟨-v, by simpa using hv, by simpa using hv', by rw [e₁]; simpa using hd⟩)
  refine ⟨
    { smooth := hs
      second_neg := hneg
      second_pos := fun v hv hv0 ↦ ?_
      third_pos := hup 0 h0 h2
      rise_left := hrl
      rise_right := ⟨-b, hb, neg_pos.2 hb0, by rw [e₁] at hbd; exact hbd⟩
      below := hbelow
      above := fun v hv hv0 ↦ ?_
      exit_bot := hbot
      exit_top := fun y hy ↦ ?_ }, max R R', fun v hv ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · have := hneg' (-v) (by simpa using hv) (neg_neg_of_pos hv0)
    rw [e₂] at this
    simpa using this
  · simpa using habove (-v) (by simpa using hv) (neg_nonpos.2 hv0)
  · obtain ⟨a, ha, hay⟩ := htop (-y) (neg_lt_neg hy)
    exact ⟨-a, ha, fun v hv hva ↦ by
      simpa using hay (-v) (by simpa using hv) (by linarith)⟩
  · linarith [hR v hv, le_max_left R R']
  · linarith [hR' (-v) (by simpa using hv), le_max_right R R']

end TangleGeneral
