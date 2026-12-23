/-
Collars whose upper part is near a given high core.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Displace
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Retime
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Transport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Collars

/-!
# Collars near a high core

A cut of the field of an ordered function that touches its level in one point from above holds a
high core. The level has a collar such that what is above the collar, and the orbit of the point in
it, are in a given neighbourhood of the core: a collar is made thin, and its upper part is pushed
up along the orbits.

## Main results

* `RefinedNotions.SignedNaturality.exists_isCollared_of_isSplitting`
-/

open Set Filter Function Canon HandleCalculus
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {f b : M → ℝ} {Z : M → E3} {Φ : ℝ → M → M} {w : M}

/-- **A collar is made thin.** -/
theorem isCollared_scale (h : IsCollared f Z Φ) {l : ℝ} (hl : 1 ≤ l) :
    IsCollared (fun x => l * f x) (fun x => l⁻¹ • Z x) fun t => Φ (t * l⁻¹) := by
  have hl0 : 0 < l := one_pos.trans_le hl
  have hli : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have hle : ∀ t ∈ Icc (-16 : ℝ) 16, t * l⁻¹ ∈ Icc (-16 : ℝ) 16 := fun t ht => by
    have h1 := mul_le_mul_of_nonneg_left hli (abs_nonneg t)
    rw [mul_one] at h1
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_pos (inv_pos.2 hl0)]
    exact h1.trans (abs_le.2 ht)
  refine ⟨isOrdered_mul_smul h.isOrdered hl0 contMDiff_const fun _ => inv_pos.2 hl0,
    ⟨h.isFlowOf.contMDiff.comp ((contDiff_id.mul contDiff_const).contMDiff.comp
      contMDiff_fst |>.prodMk contMDiff_snd), fun x => by simp [h.isFlowOf.map_zero],
      fun s t x => by rw [add_mul, h.isFlowOf.map_add],
      fun x => (h.isFlowOf.isIntegralCurve x).comp_mul l⁻¹⟩, fun x hx t ht => ?_, fun x hx => ?_⟩
  · rw [h.apply_flow x ((mul_eq_zero.1 hx).resolve_left hl0.ne') _ (hle t ht)]
    field_simp
  · have e : l * f x * l⁻¹ = f x := by field_simp
    rw [neg_mul, e, h.apply_foot x (e ▸ hle _ hx), mul_zero]

/-- **A collar is carried along.** -/
theorem isCollared_comp_symm (h : IsCollared f Z Φ) (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    IsCollared (f ∘ e.symm) (pushField e Z) fun t x => e (Φ t (e.symm x)) where
  isOrdered := h.isOrdered.pushField e
  isFlowOf := isFlowOf_pushField e h.isFlowOf
  apply_flow x hx t ht := by simpa using h.apply_flow _ hx t ht
  apply_foot x hx := by simpa using h.apply_foot _ hx

variable [T2Space M] [CompactSpace M]

/-- **Collars near a high core.** What is above the collar, and the orbit of the point in which the
core touches the level, are in a given neighbourhood of the core. -/
theorem exists_isCollared_of_isSplitting (hf : IsOrdered f Z) (hb : IsSplitting f Z b)
    (hbw : b w = 0) (hfw : f w = 0) (h : ∀ x, x ≠ w → f x ≤ 0 → b x < 0) {O : Set M}
    (hO : IsOpen O) (hbO : ∀ x, 0 ≤ b x → x ∈ O) :
    ∃ (F : M → ℝ) (Y : M → E3) (Ψ : ℝ → M → M), IsCollared F Y Ψ ∧ (∀ x, F x < 0 ↔ f x < 0) ∧
      (∀ x, 1 / 4 ≤ F x → x ∈ O) ∧ ∀ t ∈ Icc (-16 : ℝ) 16, Ψ t w ∈ O := by
  obtain ⟨c, ρ, Φ, hc, hρ, hρ0, hΦ⟩ := exists_isCollared_of_isOrdered hf
  have hΦw : Continuous fun t => Φ t w :=
    hΦ.isFlowOf.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hδO⟩ := Metric.eventually_nhds_iff.1 (hΦw.continuousAt.eventually
    (hO.mem_nhds (x := Φ 0 w) (by rw [hΦ.isFlowOf.map_zero]; exact hbO w hbw.ge)))
  obtain ⟨l, hl, hlδ⟩ : ∃ l : ℝ, 1 ≤ l ∧ 16 * l⁻¹ < δ := by
    refine ⟨max 1 (17 / δ), le_max_left _ _, ?_⟩
    have h1 : 0 < max 1 (17 / δ) := one_pos.trans_le (le_max_left _ _)
    rw [← div_eq_mul_inv, div_lt_iff₀ h1]
    have h2 := mul_le_mul_of_nonneg_left (le_max_right 1 (17 / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h2
    linarith
  have hl0 : 0 < l := one_pos.trans_le hl
  have hF := isCollared_scale hΦ hl
  set F : M → ℝ := fun x => l * (c * f x)
  set Y : M → E3 := fun x => l⁻¹ • ρ x • Z x
  set Ψ : ℝ → M → M := fun t => Φ (t * l⁻¹)
  have hFs : ∀ x, F x < 0 ↔ f x < 0 := fun x =>
    (smul_neg_iff_of_pos_left hl0).trans (smul_neg_iff_of_pos_left hc)
  have hFw : F w = 0 := by simp [F, hfw]
  have hFc := hF.isOrdered.morse.1.continuous
  have hY := hF.isOrdered.splitting.pseudoGradient
  have hmono := monotone_height hY hF.isFlowOf hF.isOrdered.morse.1
  have hlow : ∀ x, F x ≤ 0 → x ≠ w → b x < 0 := fun x hx hxw =>
    h x hxw (not_lt.1 fun h' => hx.not_gt (mul_pos hl0 (mul_pos hc h')))
  have hcol : ∀ t ∈ Icc (-16 : ℝ) 16, F (Ψ t w) = t := hF.apply_flow w hFw
  have hbY : IsFlowCut Y b := ⟨hb.cut.contMDiff, fun x hx => by
    show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) b x (l⁻¹ • ρ x • Z x)
    rw [map_smul, map_smul]
    exact mul_pos (inv_pos.2 hl0) (mul_pos (hρ0 x) (hb.cut.pos x hx))⟩
  have hzero : ∀ p, Y p = 0 → (F p < 0 ↔ b p < 0) := fun p hp => by
    have h1 : Z p = 0 := ((smul_eq_zero.1 hp).resolve_left (inv_pos.2 hl0).ne' |> smul_eq_zero.1)
      |>.resolve_left (hρ0 p).ne'
    have h2 := hb.pseudoGradient.eq_zero_iff.1 h1
    rw [hFs, hb.neg_iff p h2, hf.splitting.neg_iff p h2]
  have hL := hY.isLyapunovFlow hF.isOrdered.morse hF.isFlowOf
  have hbot : ∀ x, ∃ a, Y a = 0 ∧ Tendsto (fun t => Ψ t x) atBot (𝓝 a) := fun x => by
    obtain ⟨a, ha, hal⟩ := hL.reverse.exists_tendsto x
    exact ⟨a, ha, by simpa [comp_def] using hal.comp tendsto_neg_atBot_atTop⟩
  -- a cut above the lower side and below the upper part of the collar
  set B : Set M := {x | 1 / 4 ≤ F x} ∪ (fun t => Ψ t w) '' Icc 0 (1 / 4)
  have hI : Icc (0 : ℝ) (1 / 4) ⊆ Icc (-16) 16 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hzw : Ψ 0 w = w := hF.isFlowOf.map_zero w
  have hBpos : ∀ x ∈ B, x ≠ w → 0 < F x := fun x hx hxw => by
    rcases hx with hx | ⟨t, ht, rfl⟩
    · exact lt_of_lt_of_le (by norm_num) hx
    · rw [hcol t (hI ht)]
      exact ht.1.lt_of_ne fun h0 => hxw (by rw [← h0]; exact hzw)
  have hwB : w ∈ B := .inr ⟨0, by norm_num, hzw⟩
  have hwY : Y w ≠ 0 := fun h0 => hF.isOrdered.splitting.cut.ne_zero_of_field_eq_zero h0 hFw
  have hBinv : ∀ x ∈ B, ∀ t, 0 ≤ t → Ψ t x ∈ B := fun x hx t ht => by
    rcases hx with hx | ⟨s, hs, rfl⟩
    · exact .inl (le_trans hx (by simpa [hF.isFlowOf.map_zero] using hmono x ht))
    · show Ψ t (Ψ s w) ∈ B
      rw [← hF.isFlowOf.map_add]
      rcases le_total (t + s) (1 / 4) with h1 | h1
      · exact .inr ⟨_, ⟨add_nonneg ht hs.1, h1⟩, rfl⟩
      · exact .inl ((hcol _ (hI ⟨by norm_num, le_rfl⟩)).symm.trans_le (hmono w h1))
  obtain ⟨b₀, hb₀, hz₀, hA, hB, hb₀w⟩ := exists_cut_between hF.isOrdered.splitting.cut hbY
    hF.isFlowOf hY.contMDiff_field hbot (fun x => hL.exists_tendsto x) (A := {x | F x ≤ 0})
    (B := B) (w := w) (isClosed_le hFc continuous_const) ((isClosed_le continuous_const hFc).union
      (isCompact_Icc.image (hF.isFlowOf.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed)
    (fun x hx t ht => le_trans (by simpa [hF.isFlowOf.map_zero] using hmono x ht) hx) hBinv
    (fun p hp hp0 => lt_of_le_of_ne hp
      (hF.isOrdered.splitting.cut.ne_zero_of_field_eq_zero hp0))
    (fun p hp hp0 => hBpos p hp fun h0 => hwY (h0 ▸ hp0))
    (Subset.antisymm (fun x hx => by_contra fun hxw => hx.1.not_gt (hBpos x hx.2 hxw))
      (singleton_subset_iff.2 ⟨hFw.le, hwB⟩)) hbw (by
      filter_upwards [(isOpen_lt hFc continuous_const).mem_nhds
        (show F w < 1 / 4 by rw [hFw]; norm_num)] with x hx hxAB hbx
      by_contra hxw
      rcases hxAB with h1 | h1 | ⟨t, ht, rfl⟩
      · exact (hlow x h1 hxw).ne hbx
      · exact hx.not_ge h1
      · refine (hbY.pos_of_lt hF.isFlowOf (s := 0) (t := t) (by rw [hzw, hbw])
          (ht.1.lt_of_ne fun h0 => hxw ?_)).ne' hbx
        rw [← h0]
        exact hzw)
  -- the upper part is pushed up
  obtain ⟨e, he, heC⟩ := (isFlowMovableOff_of_forall hY.contMDiff_field hF.isFlowOf hbot
    (fun x => hL.exists_tendsto x) hb₀ hbY (fun p hp => (hz₀ p hp).trans (hzero p hp))
    (C := {x | F x ≤ 0}) (isClosed_le hFc continuous_const) fun x hx => by
      by_cases hxw : x = w
      · exact .inr (.inr (hxw ▸ ⟨hb₀w.eq_of_nhds.trans hbw, hb₀w.symm⟩))
      · exact .inl ⟨hA x hx hxw, hlow x hx hxw⟩).exists_diffeomorph
  have hsC : ∀ x, F x ≤ 0 → e.symm x = x := fun x hx => e.symm_apply_eq.2 (heC x hx).symm
  have hpush : ∀ x ∈ B, x ≠ w → e x ∈ O := fun x hx hxw => hbO _ (not_lt.1 fun h1 => by
    obtain ⟨y, hy, hyx⟩ := he.ge h1
    exact (hB x hx hxw).not_gt (e.injective hyx ▸ hy))
  refine ⟨F ∘ e.symm, pushField e Y, _, isCollared_comp_symm hF e, fun x => ?_, fun x hx => ?_,
    fun t ht => ?_⟩
  · rw [← hFs]
    constructor <;> intro h1
    · have h2 := heC _ h1.le
      rw [e.apply_symm_apply] at h2
      rwa [comp_apply, ← h2] at h1
    · rwa [comp_apply, hsC x h1.le]
  · have h1 := hpush (e.symm x) (.inl hx) fun h0 => by
      rw [comp_apply, h0, hFw] at hx
      norm_num at hx
    rwa [e.apply_symm_apply] at h1
  · show e (Ψ t (e.symm w)) ∈ O
    rw [hsC w hFw.le]
    rcases le_or_gt t 0 with h0 | h0
    · rw [heC _ ((hcol t ht).trans_le h0)]
      refine hδO ?_
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hl0)]
      exact (mul_le_mul_of_nonneg_right (abs_le.2 ht) (inv_pos.2 hl0).le).trans_lt hlδ
    · exact hpush _ (hBinv w hwB t h0.le) fun h1 => h0.ne (by rw [← hcol t ht, h1, hFw])

end RefinedNotions.SignedNaturality

end
