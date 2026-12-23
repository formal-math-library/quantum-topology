/-
Levelled heights for two choices of heights that exchange two consecutive ends at a puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.Join.Band
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Height

/-!
# Levelled models of an exchange

Two choices of heights over two arcs leaving a puncture in opposite directions differ by the
exchange of these two consecutive ends.  Each has the order of a model which is levelled near the
puncture and agrees with the first choice away from it, and the two models are levelled by one
change of heights, with the two levels exchanged.

## Main definitions and statements

* `Skein.RogerYang.Poisson.IsExchange`, `levelBlend`, `IsExchangeModel`.
* `Skein.RogerYang.Poisson.exists_isExchangeModel`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein.RogerYang.Merge Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Poisson

variable {Sbar : Type*} [TopologicalSpace Sbar] {V : Set Sbar} {v : Sbar}
  {χ : OpenPartialHomeomorph Sbar ℂ} {ζ : ℂ} {k : Fin 2 → ℝ → Sbar} {δ : ℝ}
  {G G' : Fin 2 → ℝ × ℝ → ℝ}

/-- The heights `G'` differ from `G` in the exchange of the two starts of the curves at the
puncture `v`, which are consecutive there: all other double points keep their order. -/
structure IsExchange (v : Sbar) (k : Fin 2 → ℝ → Sbar) (G G' : Fin 2 → ℝ × ℝ → ℝ) : Prop where
  high : G 1 (0, 1) < G 0 (0, -1)
  high' : G' 0 (0, 1) < G' 1 (0, -1)
  order : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, k j t = k j' t' →
    (j, t) ≠ (j', t') → ¬(t = 0 ∧ t' = 0) → G j (t, 1) < G j' (t', -1) →
      G' j (t, 1) < G' j' (t', -1)
  between : ∀ j, k j 1 = v → G j (1, 1) < G 1 (0, -1) ∨ G 0 (0, 1) < G j (1, -1)

/-- The height of centre `m` and half-width `w` up to `b / 2`, turned into `g` at `b`. -/
def levelBlend (b m w : ℝ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - Real.smoothTransition ((2 * q.1 - b) / b)) * (m + w * q.2) +
    Real.smoothTransition ((2 * q.1 - b) / b) * g q

/-- Up to `b / 2` the blend is level. -/
theorem levelBlend_of_le {b : ℝ} (hb : 0 < b) (m w : ℝ) (g : ℝ × ℝ → ℝ) {t : ℝ}
    (ht : t ≤ b / 2) (s : ℝ) : levelBlend b m w g (t, s) = m + w * s := by
  rw [levelBlend, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)]
  simp

/-- From `b` on the blend is `g`. -/
theorem levelBlend_of_ge {b : ℝ} (hb : 0 < b) (m w : ℝ) (g : ℝ × ℝ → ℝ) {t : ℝ} (ht : b ≤ t)
    (s : ℝ) : levelBlend b m w g (t, s) = g (t, s) := by
  rw [levelBlend, Real.smoothTransition.one_of_one_le ((one_le_div hb).2 (by linarith))]
  simp

/-- A value of the blend is between the level and the value of `g`. -/
theorem levelBlend_mem_Ioo {b m w : ℝ} {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {lo hi : ℝ}
    (h1 : m + w * q.2 ∈ Ioo lo hi) (h2 : g q ∈ Ioo lo hi) :
    levelBlend b m w g q ∈ Ioo lo hi :=
  convex_Ioo lo hi h1 h2 (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (Real.smoothTransition.nonneg _) (sub_add_cancel _ _)

/-- The blend is smooth. -/
theorem contDiffOn_levelBlend (b m w : ℝ) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g bandRect) :
    ContDiffOn ℝ ∞ (levelBlend b m w g) bandRect := by
  have hlam : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition ((2 * q.1 - b) / b) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact ((contDiff_const.sub hlam).mul
    (contDiff_const.add (contDiff_const.mul contDiff_snd))).contDiffOn.add (hlam.contDiffOn.mul hg)

/-- Across a band the blend increases. -/
theorem levelBlend_deriv_pos (b m : ℝ) {w : ℝ} (hw : 0 < w) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g bandRect) {q : ℝ × ℝ} (hq : q ∈ bandRect)
    (hg' : 0 < fderivWithin ℝ g bandRect q (0, 1)) :
    0 < fderivWithin ℝ (levelBlend b m w g) bandRect q (0, 1) := by
  obtain ⟨t, s⟩ := q
  set a := Real.smoothTransition ((2 * t - b) / b)
  have hd := (((hasDerivWithinAt_id s (Icc (-1 : ℝ) 1)).const_mul w).const_add m).const_mul
    (1 - a) |>.add ((hasDerivWithinAt_slice hg hq.1 hq.2).const_mul a)
  rw [(uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) s hq.2).eq_deriv _
    (hasDerivWithinAt_slice (contDiffOn_levelBlend b m w hg) hq.1 hq.2) hd]
  rcases (Real.smoothTransition.nonneg ((2 * t - b) / b)).eq_or_lt with h | h
  · simp [a, ← h, hw]
  · have := mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one ((2 * t - b) / b))) hw.le
    nlinarith [mul_pos h hg']

omit [TopologicalSpace Sbar] in
/-- The two starts have a margin that the other ends at the puncture avoid. -/
theorem IsExchange.exists_margin (hex : IsExchange v k G G') :
    ∃ lo hi, lo < G 1 (0, -1) ∧ G 0 (0, 1) < hi ∧
      ∀ j, k j 1 = v → G j (1, 1) < lo ∨ hi < G j (1, -1) := by
  have hj₂ : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j => by omega
  set d : Fin 2 → ℝ := fun j => if G j (1, 1) < G 1 (0, -1) then G 1 (0, -1) - G j (1, 1)
    else if G 0 (0, 1) < G j (1, -1) then G j (1, -1) - G 0 (0, 1) else 1
  have hd : ∀ j, 0 < d j := fun j => by simp only [d]; split_ifs <;> linarith
  refine ⟨G 1 (0, -1) - min (d 0) (d 1) / 2, G 0 (0, 1) + min (d 0) (d 1) / 2,
    by linarith [lt_min (hd 0) (hd 1)], by linarith [lt_min (hd 0) (hd 1)], fun j hj => ?_⟩
  have hle : min (d 0) (d 1) ≤ d j := by rcases hj₂ j with rfl | rfl <;> simp
  by_cases h1 : G j (1, 1) < G 1 (0, -1)
  · refine Or.inl ?_
    simp only [d, if_pos h1] at hle hd ⊢
    linarith [hd j]
  · have h2 := (hex.between j hj).resolve_left h1
    refine Or.inr ?_
    simp only [d, if_neg h1, if_pos h2] at hle hd ⊢
    linarith [hd j]

omit [TopologicalSpace Sbar] in
/-- Near their starts bands stay inside an interval that holds their starts. -/
theorem IsHeights.exists_near (hG : IsHeights k G) {lo hi : ℝ}
    (h : ∀ j, lo < G j (0, -1) ∧ G j (0, 1) < hi) :
    ∃ b₁ > 0, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ b₁ → ∀ s ∈ Icc (-1 : ℝ) 1,
      G j (t, s) ∈ Ioo lo hi := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hone : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hneg : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), ∀ j, lo < G j (t, -1) ∧ G j (t, 1) < hi := by
    refine eventually_all.2 fun j => ?_
    have hc : ∀ s ∈ Icc (-1 : ℝ) 1,
        ContinuousWithinAt (fun t => G j (t, s)) (Icc 0 1) 0 := fun s hs =>
      ((hG.contDiffOn j).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun t ht => ⟨ht, hs⟩) 0 hz
    exact ((hc (-1) hneg).eventually (lt_mem_nhds (h j).1)).and ((hc 1 hone).eventually
      (gt_mem_nhds (h j).2))
  obtain ⟨b₁, hb₁, hb⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨b₁ / 2, half_pos hb₁, fun j t ht htb s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hb (a := t) ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith, ht⟩ j
  have := hG.le_of_mem j ht hs
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The models `M`, `M'` are levelled near the puncture by one change of heights, the higher end
of `M` being the first and that of `M'` the second, have the orders of `G`, `G'`, and agree
outside the disc in which they are levelled. -/
structure IsExchangeModel (χ : OpenPartialHomeomorph Sbar ℂ) (ζ : ℂ) (k : Fin 2 → ℝ → Sbar)
    (G G' : Fin 2 → ℝ × ℝ → ℝ) (δ η : ℝ) (h : ℝ → ℝ) (lo hi : ℝ) (M M' : Fin 2 → ℝ × ℝ → ℝ) :
    Prop where
  germs : IsGermPair χ ζ k δ
  levelled : IsLevelled M δ h lo hi
  levelled' : IsLevelled ![M' 1, M' 0] δ h lo hi
  far : IsFar χ ζ k δ η M lo hi
  far' : IsFar χ ζ k δ η M' lo hi
  heights : IsHeights k M
  heights' : IsHeights k M'
  order : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, k j t = k j' t' →
    (j, t) ≠ (j', t') → G j (t, 1) < G j' (t', -1) → M j (t, 1) < M j' (t', -1)
  order' : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, k j t = k j' t' →
    (j, t) ≠ (j', t') → G' j (t, 1) < G' j' (t', -1) → M' j (t, 1) < M' j' (t', -1)
  same : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, k j t = k j' t' →
    (j, t) ≠ (j', t') → ¬(t = 0 ∧ t' = 0) → M j (t, 1) < M j' (t', -1) →
      M' j (t, 1) < M' j' (t', -1)
  agree : ∀ j, ∀ t ∈ Icc δ 1, ∀ z : ℂ, ‖z‖ ≤ 4 * η * ‖ζ‖ → k j t = χ.symm z →
    ∀ s, M' j (t, s) = M j (t, s)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [T2Space Sbar]

/-- A disc is avoided by the parameters that are not outside the levels. -/
theorem exists_isFar (hχ : IsEndChart V χ v) (hk : IsArcSystem V k) (hG : IsHeights k G)
    (hg : IsGermPair χ ζ k δ) {lo hi : ℝ}
    (hout : ∀ j, k j 1 = v → G j (1, 1) < lo ∨ hi < G j (1, -1)) (hv : v ∈ V) :
    ∃ η, IsFar χ ζ k δ η G lo hi := by
  set Bad : Fin 2 → Set ℝ := fun j => {t ∈ Icc δ 1 | lo ≤ G j (t, 1) ∧ G j (t, -1) ≤ hi}
  have hsub : ∀ j, Bad j ⊆ Icc (0 : ℝ) 1 := fun j t ht =>
    ⟨hg.pos.le.trans ht.1.1, ht.1.2⟩
  have hGc : ∀ j s, s ∈ Icc (-1 : ℝ) 1 → ContinuousOn (fun t => G j (t, s)) (Icc δ 1) :=
    fun j s hs => (hG.contDiffOn j).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun t ht => ⟨⟨hg.pos.le.trans ht.1, ht.2⟩, hs⟩
  have hBad : ∀ j, IsCompact (Bad j) := fun j => by
    refine isCompact_Icc.of_isClosed_subset ?_ fun t ht => ht.1
    rw [show Bad j = {t ∈ Icc δ 1 | lo ≤ G j (t, 1)} ∩ {t ∈ Icc δ 1 | G j (t, -1) ≤ hi} by
      ext t; simp [Bad]; tauto]
    exact (isClosed_Icc.isClosed_le continuousOn_const (hGc j 1 (by norm_num))).inter
      (isClosed_Icc.isClosed_le (hGc j (-1) (by norm_num)) continuousOn_const)
  set K := ⋃ j, k j '' Bad j
  have hKc : IsCompact K := isCompact_iUnion fun j =>
    (hBad j).image_of_continuousOn ((hk.contMDiffOn j).continuousOn.mono (hsub j))
  have hvK : v ∉ K := fun hmem => by
    obtain ⟨j, t, ht, htv⟩ := mem_iUnion.1 hmem
    rcases (hk.mem_iff j t (hsub j ht)).1 (htv ▸ hv) with rfl | rfl
    · linarith [ht.1.1, hg.pos]
    · rcases hout j htv with h | h <;> linarith [ht.2.1, ht.2.2]
  have h0 : (0 : ℂ) ∈ χ.target := hχ.map_self ▸ χ.map_source hχ.mem_source
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((χ.isOpen_inter_preimage_symm hKc.isClosed.isOpen_compl).mem_nhds
      (show (0 : ℂ) ∈ χ.target ∩ χ.symm ⁻¹' Kᶜ from
        ⟨h0, by rwa [mem_preimage, ← hχ.map_self, χ.left_inv hχ.mem_source]⟩))
  have hζ : 0 < ‖ζ‖ := norm_pos_iff.2 hg.ne_zero
  refine ⟨min δ (r / (5 * ‖ζ‖)), lt_min hg.pos (by positivity), min_le_left _ _,
    fun j t ht z hz e => ?_⟩
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  refine (hball (Metric.mem_ball.2 ?_)).2 (mem_iUnion.2 ⟨j, t, ⟨ht, hcon⟩, e⟩)
  rw [dist_zero_right]
  have h5 := mul_le_mul_of_nonneg_right (min_le_right δ (r / (5 * ‖ζ‖))) hζ.le
  rw [show r / (5 * ‖ζ‖) * ‖ζ‖ = r / 5 by field_simp] at h5
  linarith

/-- **Levelled models of an exchange.**  Their discs may be as small as wished. -/
theorem exists_isExchangeModel (hχ : IsEndChart V χ v) (hv : v ∈ V) (hk : IsArcSystem V k)
    (hg : IsGermPair χ ζ k δ) (hG : IsHeights k G) (hG' : IsHeights k G')
    (hex : IsExchange v k G G') {rad : ℝ} (hrad : 0 < rad) :
    ∃ (δ' η : ℝ) (h : ℝ → ℝ) (lo hi : ℝ) (M M' : Fin 2 → ℝ × ℝ → ℝ),
      δ' ≤ δ ∧ 4 * δ' * ‖ζ‖ < rad ∧ IsExchangeModel χ ζ k G G' δ' η h lo hi M M' := by
  have hζ : 0 < ‖ζ‖ := norm_pos_iff.2 hg.ne_zero
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hone : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hneg : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hj₂ : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j => by omega
  have h00 := hG.le_of_mem 0 hz hone
  have h10 := hG.le_of_mem 1 hz hone
  -- a margin around the two starts
  obtain ⟨lo, hi, hlo, hhi, hout⟩ := hex.exists_margin
  obtain ⟨η₀, hfar⟩ := exists_isFar hχ hk hG hg hout hv
  have hhilo : lo < hi := by linarith [h00.1, h10.1, hex.high]
  -- near the starts the bands are inside the margin
  obtain ⟨b₁, hb₁, hin⟩ := hG.exists_near (lo := lo) (hi := hi) fun j => by
    rcases hj₂ j with rfl | rfl <;> constructor <;> linarith [h00.1, h10.1, hex.high]
  set b := min (min b₁ δ) (min (4 * η₀) (rad / (4 * ‖ζ‖))) with hb
  have hbpos : 0 < b := lt_min (lt_min hb₁ hg.pos)
    (lt_min (by linarith [hfar.pos]) (by positivity))
  have hbδ : b ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hb1 : b ≤ b₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hbη : b ≤ 4 * η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hbr : b ≤ rad / (4 * ‖ζ‖) := (min_le_right _ _).trans (min_le_right _ _)
  -- the levels
  set m₁ := (G 0 (0, -1) + G 0 (0, 1)) / 2 with hm₁
  set m₂ := (G 1 (0, -1) + G 1 (0, 1)) / 2 with hm₂
  set w := min (G 0 (0, 1) - G 0 (0, -1)) (G 1 (0, 1) - G 1 (0, -1)) / 4 with hw
  have hwd : ∀ j, G j (0, -1) < G j (0, 1) := fun j =>
    hG.strictMonoOn j hz hneg hone (by norm_num)
  have hw0 : 0 < w := div_pos (lt_min (sub_pos.2 (hwd 0)) (sub_pos.2 (hwd 1))) (by norm_num)
  have hw1 : 4 * w ≤ G 0 (0, 1) - G 0 (0, -1) := by
    rw [hw]
    linarith [min_le_left (G 0 (0, 1) - G 0 (0, -1)) (G 1 (0, 1) - G 1 (0, -1))]
  have hw2 : 4 * w ≤ G 1 (0, 1) - G 1 (0, -1) := by
    rw [hw]
    linarith [min_le_right (G 0 (0, 1) - G 0 (0, -1)) (G 1 (0, 1) - G 1 (0, -1))]
  have hord12 : m₂ + w < m₁ - w := by linarith [hex.high]
  obtain ⟨h, hh, hup, hdown, hrange⟩ := exists_heightScale hw0 hw0
    (show lo < m₂ - w by linarith) hord12 (show m₁ + w < hi by linarith)
  set N : (Fin 2 → ℝ) → Fin 2 → ℝ × ℝ → ℝ := fun m j => levelBlend b (m j) w (G j) with hN
  have hle : ∀ (m : Fin 2 → ℝ) (j : Fin 2) (t : ℝ), t ≤ b / 2 → ∀ s, N m j (t, s) = m j + w * s :=
    fun m j t ht s => levelBlend_of_le hbpos _ _ _ ht s
  have hge : ∀ (m : Fin 2 → ℝ) (j : Fin 2) (t : ℝ), b ≤ t → ∀ s, N m j (t, s) = G j (t, s) :=
    fun m j t ht s => levelBlend_of_ge hbpos _ _ _ ht s
  have hgerm : ∀ j, ∀ t ∈ Icc (0 : ℝ) δ,
      ‖(t : ℂ) * germDir ζ j‖ = t * ‖ζ‖ ∧ (t : ℂ) * germDir ζ j ∈ χ.target := fun j t ht => by
    have hn : ‖(t : ℂ) * germDir ζ j‖ = t * ‖ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1,
        show ‖germDir ζ j‖ = ‖ζ‖ by unfold germDir; split_ifs <;> simp]
    exact ⟨hn, hg.ball _ (hn ▸ mul_le_mul_of_nonneg_right (by linarith [ht.1, ht.2]) hζ.le)⟩
  -- the partner of a point of a germ is outside the margin
  have hpartner : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, k j t = k j' t' →
      (j, t) ≠ (j', t') → t ≤ b → ¬(t = 0 ∧ t' = 0) →
      b ≤ t' ∧ (G j' (t', 1) < lo ∨ hi < G j' (t', -1)) := by
    intro j j' t ht t' ht' e hne htb h00
    rcases le_or_gt t' δ with h1 | h1
    · exfalso
      obtain ⟨-, h2⟩ := hgerm j t ⟨ht.1, htb.trans hbδ⟩
      obtain ⟨-, h3⟩ := hgerm j' t' ⟨ht'.1, h1⟩
      rw [hg.apply_eq j t ⟨ht.1, htb.trans hbδ⟩, hg.apply_eq j' t' ⟨ht'.1, h1⟩] at e
      have := χ.symm.injOn h2 h3 e
      rcases hj₂ j with rfl | rfl <;> rcases hj₂ j' with rfl | rfl <;>
        simp [germDir, hg.ne_zero] at this
      · exact hne (by simp [this])
      · rw [← neg_mul, mul_eq_mul_right_iff, or_iff_left hg.ne_zero] at this
        have h4 : -t = t' := by exact_mod_cast this
        exact h00 ⟨by linarith [ht.1, ht'.1], by linarith [ht.1, ht'.1]⟩
      · rw [← neg_mul, mul_eq_mul_right_iff, or_iff_left hg.ne_zero] at this
        have h4 : t = -t' := by exact_mod_cast this
        exact h00 ⟨by linarith [ht.1, ht'.1], by linarith [ht.1, ht'.1]⟩
      · exact hne (by simp [this])
    · refine ⟨by linarith, hfar.avoid j' t' ⟨h1.le, ht'.2⟩ _ ?_
        (e.symm.trans (hg.apply_eq j t ⟨ht.1, htb.trans hbδ⟩))⟩
      rw [(hgerm j t ⟨ht.1, htb.trans hbδ⟩).1]
      exact mul_le_mul_of_nonneg_right (htb.trans hbη) hζ.le
  -- the properties of both models
  have hmem : ∀ (m : Fin 2 → ℝ), (∀ j, lo < m j - w ∧ m j + w < hi) → ∀ j,
      ∀ t ∈ Icc (0 : ℝ) 1, t ≤ b → ∀ s ∈ Icc (-1 : ℝ) 1, N m j (t, s) ∈ Ioo lo hi :=
    fun m hm j t ht htb s hs => by
      refine levelBlend_mem_Ioo ⟨?_, ?_⟩ (hin j t ht (htb.trans hb1) s hs)
      · nlinarith [(hm j).1, hs.1]
      · nlinarith [(hm j).2, hs.2]
  have hP : ∀ (m : Fin 2 → ℝ), (∀ j, lo < m j - w ∧ m j + w < hi) → ∀ j j',
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, k j t = k j' t' → (j, t) ≠ (j', t') →
      ¬(t = 0 ∧ t' = 0) → G j (t, 1) < G j' (t', -1) → N m j (t, 1) < N m j' (t', -1) := by
    intro m hm j j' t ht t' ht' e hne h00 hlt
    have hl1 := hG.le_of_mem j ht hneg
    have hl2 := hG.le_of_mem j' ht' hone
    by_cases h1 : t ≤ b
    · obtain ⟨h2, h3⟩ := hpartner j j' t ht t' ht' e hne h1 h00
      have h4 := hin j t ht (h1.trans hb1) (-1) hneg
      have h5 := hmem m hm j t ht h1 1 hone
      rw [hge m j' t' h2]
      rcases h3 with h3 | h3
      · linarith [h4.1, hl1.2, hl2.1]
      · linarith [h5.2]
    by_cases h2 : t' ≤ b
    · obtain ⟨h3, h4⟩ := hpartner j' j t' ht' t ht e.symm hne.symm h2 fun h => h00 h.symm
      have h5 := hin j' t' ht' (h2.trans hb1) 1 hone
      have h6 := hmem m hm j' t' ht' h2 (-1) hneg
      rw [hge m j t h3]
      rcases h4 with h4 | h4
      · linarith [h6.1]
      · linarith [h5.2, hl1.2, hl2.1]
    rw [hge m j t (not_le.1 h1).le, hge m j' t' (not_le.1 h2).le]
    exact hlt
  have hH : ∀ (m : Fin 2 → ℝ), (∀ j, lo < m j - w ∧ m j + w < hi) →
      (m 1 + w < m 0 - w ∨ m 0 + w < m 1 - w) → IsHeights k (N m) := by
    intro m hm hs
    refine ⟨fun j => contDiffOn_levelBlend _ _ _ (hG.contDiffOn j),
      fun j q hq => levelBlend_deriv_pos _ _ hw0 (hG.contDiffOn j) hq (hG.deriv_pos j q hq),
      fun j j' t ht t' ht' e hne => ?_⟩
    by_cases h00 : t = 0 ∧ t' = 0
    · obtain ⟨rfl, rfl⟩ := h00
      simp only [hle m _ 0 (by linarith)]
      rcases hj₂ j with rfl | rfl <;> rcases hj₂ j' with rfl | rfl
      · exact absurd rfl hne
      · rcases hs with hs | hs
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rcases hs with hs | hs
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · exact absurd rfl hne
    · exact (hG.separated j j' t ht t' ht' e hne).imp (hP m hm j j' t ht t' ht' e hne h00)
        (hP m hm j' j t' ht' t ht e.symm hne.symm fun h => h00 h.symm)
  have hm : ∀ j, lo < ![m₁, m₂] j - w ∧ ![m₁, m₂] j + w < hi := fun j => by
    rcases hj₂ j with rfl | rfl <;> simp <;> constructor <;> linarith
  have hm' : ∀ j, lo < ![m₂, m₁] j - w ∧ ![m₂, m₁] j + w < hi := fun j => by
    rcases hj₂ j with rfl | rfl <;> simp <;> constructor <;> linarith
  set η := min η₀ (b / 64) with hη
  have hη0 : 0 < η := lt_min hfar.pos (by linarith)
  have hηb : η ≤ b / 64 := min_le_right _ _
  have hoff : ∀ j, ∀ t ∈ Icc (b / 2) 1, ∀ z : ℂ, ‖z‖ ≤ 4 * η * ‖ζ‖ → k j t = χ.symm z →
      b ≤ t ∧ (G j (t, 1) < lo ∨ hi < G j (t, -1)) := by
    intro j t ht z hz e
    rcases le_or_gt t δ with h1 | h1
    · exfalso
      have ht0 : t ∈ Icc (0 : ℝ) δ := ⟨by linarith [ht.1], h1⟩
      obtain ⟨hn, h2⟩ := hgerm j t ht0
      have hzt : z ∈ χ.target :=
        hg.ball _ (hz.trans (mul_le_mul_of_nonneg_right (by linarith) hζ.le))
      rw [← χ.symm.injOn h2 hzt ((hg.apply_eq j t ht0).symm.trans e), hn] at hz
      linarith [le_of_mul_le_mul_right hz hζ, ht.1]
    · exact ⟨by linarith, hfar.avoid j t ⟨h1.le, ht.2⟩ z
        (hz.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left η₀ (b / 64)]) hζ.le)) e⟩
  have hlev : ∀ (m : Fin 2 → ℝ) (j : Fin 2) (t : ℝ), t ∈ Icc (0 : ℝ) (b / 2) → ∀ s,
      N m j (t, s) = m j + w * s := fun m j t ht => hle m j t ht.2
  refine ⟨b / 2, η, h, lo, hi, N ![m₁, m₂], N ![m₂, m₁], by linarith, ?_,
    ⟨⟨hg.ne_zero, half_pos hbpos, by linarith [hg.le_half], fun z hz => hg.ball z (hz.trans
      (mul_le_mul_of_nonneg_right (by linarith) hζ.le)),
      fun j t ht => hg.apply_eq j t ⟨ht.1, by linarith [ht.2]⟩⟩,
    ⟨hh.contDiff, hh.deriv_pos, fun t ht s hs => (hlev _ 0 t ht s).trans (by simp [hup s hs]),
      fun t ht s hs => (hlev _ 1 t ht s).trans (by simp [hdown s hs]), hrange⟩,
    ⟨hh.contDiff, hh.deriv_pos, fun t ht s hs => (hlev _ 1 t ht s).trans (by simp [hup s hs]),
      fun t ht s hs => (hlev _ 0 t ht s).trans (by simp [hdown s hs]), hrange⟩,
    ⟨hη0, by linarith, fun j t ht z hz e => ?_⟩, ⟨hη0, by linarith, fun j t ht z hz e => ?_⟩,
    hH _ hm (Or.inl (by simpa using hord12)), hH _ hm' (Or.inr (by simpa using hord12)),
    fun j j' t ht t' ht' e hne hlt => ?_, fun j j' t ht t' ht' e hne hlt => ?_,
    fun j j' t ht t' ht' e hne h00 hlt => ?_, fun j t ht z hz e s => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hbr hζ.le
    rw [show rad / (4 * ‖ζ‖) * ‖ζ‖ = rad / 4 by field_simp] at this
    linarith
  · obtain ⟨h1, h2⟩ := hoff j t ht z hz e
    simpa [hge _ j t h1] using h2
  · obtain ⟨h1, h2⟩ := hoff j t ht z hz e
    simpa [hge _ j t h1] using h2
  · by_cases h00 : t = 0 ∧ t' = 0
    · obtain ⟨rfl, rfl⟩ := h00
      simp only [hle _ _ 0 (by linarith : (0 : ℝ) ≤ b / 2)]
      rcases hj₂ j with rfl | rfl <;> rcases hj₂ j' with rfl | rfl
      · exact absurd rfl hne
      · linarith [hwd 0, hwd 1, hex.high]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith
      · exact absurd rfl hne
    · exact hP _ hm j j' t ht t' ht' e hne h00 hlt
  · have hlt' : ∀ i, G' i (0, -1) < G' i (0, 1) := fun i =>
      hG'.strictMonoOn i hz hneg hone (by norm_num)
    by_cases h00 : t = 0 ∧ t' = 0
    · obtain ⟨rfl, rfl⟩ := h00
      simp only [hle _ _ 0 (by linarith : (0 : ℝ) ≤ b / 2)]
      rcases hj₂ j with rfl | rfl <;> rcases hj₂ j' with rfl | rfl
      · exact absurd rfl hne
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith
      · linarith [hlt' 0, hlt' 1, hex.high']
      · exact absurd rfl hne
    · refine hP _ hm' j j' t ht t' ht' e hne h00
        ((hG.separated j j' t ht t' ht' e hne).resolve_right fun h' => ?_)
      have := hex.order j' j t' ht' t ht e.symm hne.symm (fun hh => h00 hh.symm) h'
      linarith [hG'.le_of_mem j ht hone, (hG'.le_of_mem j' ht' hone).1]
  · refine hP _ hm' j j' t ht t' ht' e hne h00
      ((hG.separated j j' t ht t' ht' e hne).resolve_right fun h' => ?_)
    have := hP _ hm j' j t' ht' t ht e.symm hne.symm (fun hh => h00 hh.symm) h'
    linarith [((hH _ hm (Or.inl (by simpa using hord12))).le_of_mem j ht hone).1,
      ((hH _ hm (Or.inl (by simpa using hord12))).le_of_mem j' ht' hone).1]
  · obtain ⟨h1, -⟩ := hoff j t ht z hz e
    rw [hge _ j t h1, hge _ j t h1]

end Skein.RogerYang.Poisson
