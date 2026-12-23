/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.SectorShear
import Canon.Lemmas.MarkedSurface.PlanarImplant
import Canon.Lemmas.MarkedSurface.SphereCharts

/-!
# Turning a radius of a parametrised disc by an ambient isotopy

Let `F` parametrise a closed disc of a Hausdorff space by the closed unit disc, let `K₀` be,
inside the disc, the union of the radii in finitely many directions, and let `e` be a chart at
the end of the radius in the direction `u₁` which is compatible with the parametrisation: in the
chart `K₀` is the real axis, the disc is the closed left half-plane, and the chart is the
logarithmic polar coordinate of the parametrisation (`MarkedSurface.IsLogChart`).

The chart and the parametrisation of the interior of the disc glue to one chart
(`MarkedSurface.IsLogChart.exists_chart`), in which a polar shear of the plane
(`Complex.exists_sectorShear`) can be implanted.  This gives an ambient isotopy which turns the
radius in the direction `u₁` by a small angle and lets it join the old strand outside the disc
along a side of the unit square of the chart (`MarkedSurface.IsLogChart.exists_ambientIsotopic`).
-/

open Set Metric Topology Complex

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- A *logarithmic chart* at the end of a radius of a parametrised disc.  The map `F` is
continuous and injective on the closed unit disc, and the image of the open unit disc is open;
inside the disc the set `K₀` is the union of the radii in the unit directions `dirs`, of which
`u₁` is one; the chart `e` has the open square `|re w| + |im w| < 8` as its target; on its source
`K₀` is the real axis and the disc is the closed left half-plane; on the disc `e` is the
logarithmic polar coordinate with direction `u₁` and scale `c ≥ 4`; and the other directions are
at distance at least `2 / c` from `u₁`. -/
structure IsLogChart (F : ℂ → S) (K₀ : Set S) (dirs : Finset ℂ) (u₁ : ℂ)
    (e : OpenPartialHomeomorph S ℂ) (c : ℝ) : Prop where
  /-- The parametrisation is continuous on the closed unit disc. -/
  continuousOn : ContinuousOn F (closedBall 0 1)
  /-- The parametrisation is injective on the closed unit disc. -/
  injOn : InjOn F (closedBall 0 1)
  /-- The interior of the disc is open. -/
  isOpen : IsOpen (F '' ball 0 1)
  /-- The directions are unit vectors. -/
  norm_dirs : ∀ u ∈ dirs, ‖u‖ = 1
  /-- The direction of the radius at whose end the chart lies. -/
  mem_dirs : u₁ ∈ dirs
  /-- Inside the disc the set is the union of the radii. -/
  mem_iff : ∀ z ∈ closedBall (0 : ℂ) 1, (F z ∈ K₀ ↔ z ∈ star dirs)
  /-- The target of the chart is an open square. -/
  target : e.target = {w | |w.re| + |w.im| < 8}
  /-- In the chart the set is the real axis. -/
  im_eq_zero : ∀ x ∈ e.source, (x ∈ K₀ ↔ (e x).im = 0)
  /-- In the chart the disc is the closed left half-plane. -/
  re_nonpos : ∀ x ∈ e.source, (x ∈ F '' closedBall 0 1 ↔ (e x).re ≤ 0)
  /-- On the disc the chart is the logarithmic polar coordinate of the parametrisation. -/
  eq_logPolar : ∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ e.source → z = logPolar c u₁ (e (F z))
  /-- The scale is at least `4`. -/
  four_le : 4 ≤ c
  /-- The other directions are far from `u₁`. -/
  far : ∀ u ∈ dirs, u ≠ u₁ → 2 / c ≤ ‖u - u₁‖

namespace IsLogChart

variable {F : ℂ → S} {K₀ : Set S} {dirs : Finset ℂ} {u₁ : ℂ} {e : OpenPartialHomeomorph S ℂ}
  {c : ℝ}

theorem pos (h : IsLogChart F K₀ dirs u₁ e c) : 0 < c :=
  lt_of_lt_of_le (by norm_num) h.four_le

theorem norm_eq_one (h : IsLogChart F K₀ dirs u₁ e c) : ‖u₁‖ = 1 :=
  h.norm_dirs u₁ h.mem_dirs

theorem ne_zero (h : IsLogChart F K₀ dirs u₁ e c) : u₁ ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)

/-- The imaginary parts of the points of the target are bounded by `8`. -/
theorem abs_im_le (h : IsLogChart F K₀ dirs u₁ e c) {w : ℂ} (hw : w ∈ e.target) :
    |w.im| ≤ 8 := by
  rw [h.target] at hw
  have h1 : |w.re| + |w.im| < 8 := hw
  linarith [abs_nonneg w.re]

/-- The inverse of the chart on the closed left half-plane, through the parametrisation. -/
theorem symm_eq (h : IsLogChart F K₀ dirs u₁ e c) {w : ℂ} (hw : w ∈ e.target)
    (hre : w.re ≤ 0) :
    logPolar c u₁ w ∈ closedBall (0 : ℂ) 1 ∧ e.symm w = F (logPolar c u₁ w) := by
  have h1 : e.symm w ∈ F '' closedBall 0 1 :=
    (h.re_nonpos _ (e.map_target hw)).2 (by rwa [e.right_inv hw])
  obtain ⟨z, hz, hzw⟩ := h1
  have h2 := h.eq_logPolar z hz (hzw ▸ e.map_target hw)
  rw [hzw, e.right_inv hw] at h2
  rw [← h2]
  exact ⟨hz, hzw.symm⟩

/-- In the chart the boundary circle of the disc is the imaginary axis. -/
theorem mem_sphere_iff (h : IsLogChart F K₀ dirs u₁ e c) {x : S} (hx : x ∈ e.source) :
    x ∈ F '' sphere 0 1 ↔ (e x).re = 0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 := h.eq_logPolar z (sphere_subset_closedBall hz) hx
    have h2 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    rw [h1, norm_logPolar h.norm_eq_one, Real.exp_eq_one_iff] at h2
    exact (div_eq_zero_iff.1 h2).resolve_right h.pos.ne'
  · intro h0
    have h1 := h.symm_eq (e.map_source hx) h0.le
    rw [e.left_inv hx] at h1
    refine ⟨_, mem_sphere_zero_iff_norm.2 ?_, h1.2.symm⟩
    rw [norm_logPolar h.norm_eq_one, h0, zero_div, Real.exp_zero]

/-- In the chart the interior of the disc is the open left half-plane. -/
theorem mem_ball_iff (h : IsLogChart F K₀ dirs u₁ e c) {x : S} (hx : x ∈ e.source) :
    x ∈ F '' ball 0 1 ↔ (e x).re < 0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 := h.eq_logPolar z (ball_subset_closedBall hz) hx
    have h2 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    rw [h1, norm_logPolar h.norm_eq_one, Real.exp_lt_one_iff] at h2
    by_contra h3
    exact absurd h2 (not_lt.2 (div_nonneg (not_lt.1 h3) h.pos.le))
  · intro h0
    have h1 := h.symm_eq (e.map_source hx) h0.le
    rw [e.left_inv hx] at h1
    refine ⟨_, mem_ball_zero_iff.2 ?_, h1.2.symm⟩
    rw [norm_logPolar h.norm_eq_one, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos h0 h.pos

variable [T2Space S]

/-- **The glued chart.**  The parametrisation of the interior of the disc and the logarithmic
chart at the end of the radius are the two halves of one planar chart: its source is the union
of the interior of the disc and the source of the logarithmic chart, on the interior of the disc
it inverts the parametrisation, and on the source of the logarithmic chart it is the chart
followed by the logarithmic polar coordinate. -/
theorem exists_chart (h : IsLogChart F K₀ dirs u₁ e c) :
    ∃ Φ : OpenPartialHomeomorph S ℂ, Φ.source = F '' ball 0 1 ∪ e.source ∧
      Φ.target = ball 0 1 ∪ logPolar c u₁ '' e.target ∧
      (∀ z ∈ ball (0 : ℂ) 1, Φ (F z) = z) ∧ ∀ x ∈ e.source, Φ x = logPolar c u₁ (e x) := by
  classical
  have hcomp : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hne : Nonempty (closedBall (0 : ℂ) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  have hFr : IsEmbedding ((closedBall (0 : ℂ) 1).domRestrict F) :=
    ((continuousOn_iff_continuous_domRestrict.1 h.continuousOn).isClosedEmbedding
      (injOn_iff_injective.1 h.injOn)).isEmbedding
  -- the inverse of the parametrisation
  set ψ : S → ℂ := fun x =>
    (Function.invFun ((closedBall (0 : ℂ) 1).domRestrict F) x : closedBall (0 : ℂ) 1) with hψ
  have hψF : ∀ z ∈ closedBall (0 : ℂ) 1, ψ (F z) = z := fun z hz =>
    congrArg Subtype.val (Function.leftInverse_invFun hFr.injective ⟨z, hz⟩)
  have hψc : ContinuousOn ψ (F '' closedBall 0 1) := by
    have h1 : ContinuousOn (Function.invFun ((closedBall (0 : ℂ) 1).domRestrict F))
        (F '' closedBall 0 1) := by
      rw [hFr.isInducing.continuousOn_iff]
      refine continuousOn_id.congr fun x hx => ?_
      rw [← range_domRestrict] at hx
      exact Function.invFun_eq hx
    exact continuous_subtype_val.comp_continuousOn h1
  have hu := h.norm_eq_one
  have hu0 := h.ne_zero
  have hc0 := h.pos
  have hlog : ∀ w ∈ e.target, (c : ℂ) * log (logPolar c u₁ w / u₁) = w := fun w hw =>
    (log_logPolar_div h.four_le hu0 (h.abs_im_le hw)).2
  have hnorm : ∀ w : ℂ, ‖logPolar c u₁ w‖ < 1 → w.re < 0 := fun w h1 => by
    rw [norm_logPolar hu, Real.exp_lt_one_iff] at h1
    by_contra h2
    exact absurd h1 (not_lt.2 (div_nonneg (not_lt.1 h2) hc0.le))
  have hopen : IsOpen (logPolar c u₁ '' e.target) := by
    refine isOpen_image_of_continuousOn_of_injOn e.open_target
      continuous_logPolar.continuousOn fun w hw w' hw' heq => ?_
    exact logPolar_inj h.four_le hu0 (h.abs_im_le hw) (h.abs_im_le hw') heq
  -- the two maps
  set φ : S → ℂ := fun x => if x ∈ e.source then logPolar c u₁ (e x) else ψ x with hφ
  set χ : ℂ → S := fun z =>
    if z ∈ ball (0 : ℂ) 1 then F z else e.symm (c * log (z / u₁)) with hχ
  have hφe : ∀ x ∈ e.source, φ x = logPolar c u₁ (e x) := fun x hx => if_pos hx
  have hφF : ∀ z ∈ ball (0 : ℂ) 1, φ (F z) = z := fun z hz => by
    by_cases hs : F z ∈ e.source
    · rw [hφe _ hs]
      exact (h.eq_logPolar z (ball_subset_closedBall hz) hs).symm
    · simp only [hφ, if_neg hs]
      exact hψF z (ball_subset_closedBall hz)
  have hχF : ∀ z ∈ ball (0 : ℂ) 1, χ z = F z := fun z hz => if_pos hz
  have hχe : ∀ w ∈ e.target, χ (logPolar c u₁ w) = e.symm w := fun w hw => by
    by_cases hb : logPolar c u₁ w ∈ ball (0 : ℂ) 1
    · rw [hχF _ hb]
      exact ((h.symm_eq hw (hnorm w (mem_ball_zero_iff.1 hb)).le).2).symm
    · simp only [hχ, if_neg hb]
      rw [hlog w hw]
  refine ⟨
    { toFun := φ
      invFun := χ
      source := F '' ball 0 1 ∪ e.source
      target := ball 0 1 ∪ logPolar c u₁ '' e.target
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := h.isOpen.union e.open_source
      open_target := isOpen_ball.union hopen
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }, rfl, rfl, hφF, hφe⟩
  · rintro x (⟨z, hz, rfl⟩ | hx)
    · exact Or.inl (by rw [hφF z hz]; exact hz)
    · exact Or.inr ⟨e x, e.map_source hx, (hφe x hx).symm⟩
  · rintro z (hz | ⟨w, hw, rfl⟩)
    · exact Or.inl ⟨z, hz, (hχF z hz).symm⟩
    · exact Or.inr (by rw [hχe w hw]; exact e.map_target hw)
  · rintro x (⟨z, hz, rfl⟩ | hx)
    · rw [hφF z hz, hχF z hz]
    · rw [hφe x hx, hχe _ (e.map_source hx), e.left_inv hx]
  · rintro z (hz | ⟨w, hw, rfl⟩)
    · rw [hχF z hz, hφF z hz]
    · rw [hχe w hw, hφe _ (e.map_target hw), e.right_inv hw]
  · refine ContinuousOn.union_of_isOpen ?_ ?_ h.isOpen e.open_source
    · refine (hψc.mono (image_mono ball_subset_closedBall)).congr ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [hφF z hz, hψF z (ball_subset_closedBall hz)]
    · exact (continuous_logPolar.comp_continuousOn e.continuousOn).congr hφe
  · refine ContinuousOn.union_of_isOpen ?_ ?_ isOpen_ball hopen
    · exact (h.continuousOn.mono ball_subset_closedBall).congr hχF
    · have h1 : ContinuousOn (fun z : ℂ => (c : ℂ) * log (z / u₁))
          (logPolar c u₁ '' e.target) := by
        refine continuousOn_const.mul (ContinuousOn.clog (continuousOn_id.div_const _) ?_)
        rintro _ ⟨w, hw, rfl⟩
        exact (log_logPolar_div h.four_le hu0 (h.abs_im_le hw)).1
      have h2 : MapsTo (fun z : ℂ => (c : ℂ) * log (z / u₁)) (logPolar c u₁ '' e.target)
          e.target := by
        rintro _ ⟨w, hw, rfl⟩
        change (c : ℂ) * log (logPolar c u₁ w / u₁) ∈ e.target
        rw [hlog w hw]
        exact hw
      refine (e.continuousOn_symm.comp h1 h2).congr ?_
      rintro _ ⟨w, hw, rfl⟩
      change χ (logPolar c u₁ w) = e.symm ((c : ℂ) * log (logPolar c u₁ w / u₁))
      rw [hχe w hw, hlog w hw]

/-- **Turning the radius.**  If no marked point lies in the source of the logarithmic chart and
the centre is the only point of the interior of the disc that may be marked, `K₀` is ambient
isotopic to a set `K₁` which inside the disc consists of the other radii and of the radius in
the direction `u₁`, turned by the angle `1 / c`; which in the chart is the graph of
`x ↦ max 0 (min 1 (1 - x))`, that is the line at height `1` in the disc, a side of the unit
square, and the real axis from `1` on; and which agrees with `K₀` elsewhere. -/
theorem exists_ambientIsotopic (h : IsLogChart F K₀ dirs u₁ e c) {M : Set S}
    (hMe : ∀ x ∈ M, x ∉ e.source) (hMF : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ M → z = 0) :
    ∃ K₁ : Set S, AmbientIsotopic M K₀ K₁ ∧
      (∀ z ∈ ball (0 : ℂ) 1, (F z ∈ K₁ ↔
        (∃ u ∈ dirs, u ≠ u₁ ∧ ∃ s : ℝ, 0 ≤ s ∧ z = s * u) ∨
          ∃ s : ℝ, 0 ≤ s ∧ z = s * logPolar c u₁ I)) ∧
      (∀ x, x ∉ F '' ball 0 1 → x ∉ e.source → (x ∈ K₁ ↔ x ∈ K₀)) ∧
      ∀ x ∈ e.source, (x ∈ K₁ ↔ (e x).im = max 0 (min 1 (1 - (e x).re))) := by
  obtain ⟨Φ, hΦs, hΦt, hΦF, hΦe⟩ := h.exists_chart
  obtain ⟨G, G', hGc, hG'c, hl, hr, h0, hGn, hsupp, hfar, hray, hax⟩ :=
    exists_sectorShear h.four_le h.norm_eq_one
  have hu := h.norm_eq_one
  have hu0 := h.ne_zero
  have hc0 := h.pos
  -- the support of the shear lies in the target of the glued chart
  have hCc : IsCompact (closedBall (0 : ℂ) (Real.exp (-1 / c)) ∪
      logPolar c u₁ '' (Icc (-1) 1 ×ℂ Icc (-Real.pi) Real.pi)) :=
    (isCompact_closedBall _ _).union
      ((isCompact_Icc.reProdIm isCompact_Icc).image continuous_logPolar)
  have hCt : closedBall (0 : ℂ) (Real.exp (-1 / c)) ∪
      logPolar c u₁ '' (Icc (-1) 1 ×ℂ Icc (-Real.pi) Real.pi) ⊆ Φ.target := by
    rw [hΦt]
    rintro z (hz | ⟨w, hw, rfl⟩)
    · left
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_zero_iff]
      refine hz.trans_lt ?_
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by norm_num) hc0
    · right
      refine ⟨w, ?_, rfl⟩
      rw [h.target]
      rw [mem_reProdIm] at hw
      have h1 : |w.re| ≤ 1 := abs_le.2 hw.1
      have h2 : |w.im| ≤ Real.pi := abs_le.2 hw.2
      change |w.re| + |w.im| < 8
      linarith [Real.pi_le_four]
  obtain ⟨hh, hhc, hh0, hhfix, hhΦ⟩ :=
    exists_isotopy_of_chart Φ hCc hCt G G' hGc hG'c hl hr hsupp h0
  -- the glued chart and the isotopy
  have hG0 : ∀ t, G t 0 = 0 := fun t => norm_eq_zero.1 (by rw [hGn, norm_zero])
  have hFs : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ Φ.source := fun z hz => by
    rw [hΦs]
    exact Or.inl ⟨z, hz, rfl⟩
  have hes : ∀ x ∈ e.source, x ∈ Φ.source := fun x hx => by
    rw [hΦs]
    exact Or.inr hx
  have hΦsymmF : ∀ z ∈ ball (0 : ℂ) 1, Φ.symm z = F z := fun z hz => by
    have h2 := Φ.left_inv (hFs z hz)
    rwa [hΦF z hz] at h2
  have hΦsymme : ∀ w ∈ e.target, Φ.symm (logPolar c u₁ w) = e.symm w := fun w hw => by
    have h2 := hΦe _ (e.map_target hw)
    rw [e.right_inv hw] at h2
    have h3 := Φ.left_inv (hes _ (e.map_target hw))
    rwa [h2] at h3
  have hGt : ∀ t z, z ∈ Φ.target → G t z ∈ Φ.target := fun t z hz => by
    by_contra hn
    have h2 : G t (G t z) = G t z := hsupp t _ fun hC => hn (hCt hC)
    have h3 : G t z = z := by
      have := congrArg (G' t) h2
      rwa [hl, hl] at this
    rw [h3] at hn
    exact hn hz
  have hsrc : ∀ x, x ∉ Φ.source → ∀ t, hh t x = x := fun x hx t =>
    hhfix t x fun ⟨z, hz, hzx⟩ => hx (hzx ▸ Φ.map_target (hCt hz))
  have hmove : ∀ y ∈ Φ.source, hh 1 y ∈ Φ.source ∧ Φ (hh 1 y) = G 1 (Φ y) := fun y hy => by
    rw [hhΦ 1 y hy]
    have h1 := hGt 1 _ (Φ.map_source hy)
    exact ⟨Φ.map_target h1, Φ.right_inv h1⟩
  have hback : ∀ y, hh 1 y ∈ Φ.source → y ∈ Φ.source := fun y hy => by
    by_contra hn
    rw [hsrc y hn 1] at hy
    exact hn hy
  have hnorm : ∀ {s : ℝ} {u : ℂ}, 0 ≤ s → ‖u‖ = 1 → ((s : ℂ) * u ∈ ball (0 : ℂ) 1 ↔ s < 1) :=
    fun {s u} hs hu' => by
      rw [mem_ball_zero_iff, norm_mul, hu', mul_one, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hs]
  have hw0 : ‖logPolar c u₁ I‖ = 1 := by
    rw [norm_logPolar hu, I_re, zero_div, Real.exp_zero]
  have hre : ∀ r φ : ℝ, ((r : ℂ) + (φ : ℂ) * I).re = r := fun r φ => by simp
  have him : ∀ r φ : ℝ, ((r : ℂ) + (φ : ℂ) * I).im = φ := fun r φ => by simp
  have hφle : ∀ r : ℝ, max 0 (min 1 (1 - r)) ≤ 1 := fun r =>
    max_le zero_le_one (min_le_left _ _)
  have hφnn : ∀ r : ℝ, 0 ≤ max 0 (min 1 (1 - r)) := fun r => le_max_left _ _
  refine ⟨hh 1 '' K₀, ⟨hh, hhc, hh0, ?_, rfl⟩, ?_, ?_, ?_⟩
  · -- the marked points are fixed
    intro t x hxM
    by_cases hx : x ∈ Φ.source
    · rw [hΦs] at hx
      rcases hx with ⟨z, hz, rfl⟩ | hx
      · have hz0 := hMF z hz hxM
        subst hz0
        rw [hhΦ t _ (hFs 0 hz), hΦF 0 hz, hG0, hΦsymmF 0 hz]
      · exact absurd hx (hMe x hxM)
    · exact hsrc x hx t
  · -- inside the disc
    intro z hz
    constructor
    · rintro ⟨y, hyK, hyz⟩
      have hys : y ∈ Φ.source := hback y (hyz ▸ hFs z hz)
      have h1 := (hmove y hys).2
      rw [hyz, hΦF z hz] at h1
      have h2 : Φ y ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, ← hGn 1, ← h1]
        exact mem_ball_zero_iff.1 hz
      have h3 : F (Φ y) = y := by
        rw [← hΦsymmF _ h2, Φ.left_inv hys]
      obtain ⟨u, hu', s, hs, hsu⟩ :=
        (h.mem_iff _ (ball_subset_closedBall h2)).1 (h3.symm ▸ hyK)
      by_cases hne : u = u₁
      · right
        rw [hsu, hne] at h2
        refine ⟨s, hs, ?_⟩
        rw [h1, hsu, hne, hray s hs ((hnorm hs hu).1 h2).le]
      · left
        refine ⟨u, hu', hne, s, hs, ?_⟩
        rw [h1, hsu, hfar u (h.norm_dirs u hu') (h.far u hu' hne) s hs]
    · rintro (⟨u, hu', hne, s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · refine ⟨F (s * u),
          (h.mem_iff _ (ball_subset_closedBall hz)).2 ⟨u, hu', s, hs, rfl⟩, ?_⟩
        rw [hhΦ 1 _ (hFs _ hz), hΦF _ hz, hfar u (h.norm_dirs u hu') (h.far u hu' hne) s hs,
          hΦsymmF _ hz]
      · have hs1 : s < 1 := (hnorm hs hw0).1 hz
        have hsu : (s : ℂ) * u₁ ∈ ball (0 : ℂ) 1 := (hnorm hs hu).2 hs1
        refine ⟨F (s * u₁),
          (h.mem_iff _ (ball_subset_closedBall hsu)).2 ⟨u₁, h.mem_dirs, s, hs, rfl⟩, ?_⟩
        rw [hhΦ 1 _ (hFs _ hsu), hΦF _ hsu, hray s hs hs1.le, hΦsymmF _ hz]
  · -- off the glued chart
    intro x hxF hxe
    have hx : x ∉ Φ.source := by
      rw [hΦs]
      exact fun h' => h'.elim hxF hxe
    constructor
    · rintro ⟨y, hyK, hyx⟩
      have hy : y ∉ Φ.source := fun hy => hx (hyx ▸ (hmove y hy).1)
      rw [hsrc y hy 1] at hyx
      exact hyx ▸ hyK
    · exact fun hxK => ⟨x, hxK, hsrc x hx 1⟩
  · -- in the logarithmic chart
    intro x hx
    constructor
    · rintro ⟨y, hyK, hyx⟩
      have hys : y ∈ Φ.source := hback y (hyx ▸ hes x hx)
      have h1 := (hmove y hys).2
      rw [hyx, hΦe x hx] at h1
      by_cases hye : y ∈ e.source
      · have h2 : e y = ((e y).re : ℂ) :=
          Complex.ext rfl (by rw [(h.im_eq_zero y hye).1 hyK, ofReal_im])
        rw [hΦe y hye, h2, hax] at h1
        have h3 := logPolar_inj h.four_le hu0 (h.abs_im_le (e.map_source hx))
          (by rw [him, abs_of_nonneg (hφnn _)]; linarith [hφle (e y).re]) h1
        rw [h3, hre, him]
      · rw [hΦs] at hys
        obtain ⟨z', hz', rfl⟩ := hys.resolve_right hye
        rw [hΦF z' hz'] at h1
        obtain ⟨u, hu', s, hs, hsu⟩ := (h.mem_iff _ (ball_subset_closedBall hz')).1 hyK
        by_cases hne : u = u₁
        · rw [hsu, hne] at hz'
          have hs1 : s < 1 := (hnorm hs hu).1 hz'
          rw [hsu, hne, hray s hs hs1.le] at h1
          have hs0 : 0 < s := by
            rcases eq_or_lt_of_le hs with h0' | h0'
            · exfalso
              rw [← h0', ofReal_zero, zero_mul] at h1
              exact logPolar_ne_zero hu0 h1
            · exact h0'
          have h2 : (s : ℂ) * logPolar c u₁ I =
              logPolar c u₁ (((c * Real.log s : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I) := by
            rw [logPolar_add, logPolar_log hc0.ne' hs0, logPolar, ofReal_one, one_mul]
            ring
          rw [h2] at h1
          have h3 := logPolar_inj h.four_le hu0 (h.abs_im_le (e.map_source hx))
            (by rw [him, abs_one]; norm_num) h1
          have hlog : c * Real.log s < 0 := mul_neg_of_pos_of_neg hc0 (Real.log_neg hs0 hs1)
          rw [h3, hre, him, min_eq_left (by linarith), max_eq_right zero_le_one]
        · exfalso
          rw [hsu, hfar u (h.norm_dirs u hu') (h.far u hu' hne) s hs, ← hsu] at h1
          apply hye
          have h2 : F z' = x := by
            rw [← hΦsymmF _ hz', ← h1, ← hΦe x hx, Φ.left_inv (hes x hx)]
          rw [h2]
          exact hx
    · intro hxim
      have hrt : (((e x).re : ℝ) : ℂ) ∈ e.target := by
        have h1 := e.map_source hx
        rw [h.target] at h1 ⊢
        have h2 : |(e x).re| + |(e x).im| < 8 := h1
        change |(((e x).re : ℝ) : ℂ).re| + |(((e x).re : ℝ) : ℂ).im| < 8
        rw [ofReal_re, ofReal_im, abs_zero, add_zero]
        linarith [abs_nonneg (e x).im]
      have hy : e.symm ((e x).re : ℂ) ∈ e.source := e.map_target hrt
      refine ⟨e.symm ((e x).re : ℂ),
        (h.im_eq_zero _ hy).2 (by rw [e.right_inv hrt, ofReal_im]), ?_⟩
      have h1 : (((e x).re : ℝ) : ℂ) + ((max 0 (min 1 (1 - (e x).re)) : ℝ) : ℂ) * I = e x :=
        Complex.ext (hre _ _) (by rw [him, hxim])
      rw [hhΦ 1 _ (hes _ hy), hΦe _ hy, e.right_inv hrt, hax, h1,
        hΦsymme _ (e.map_source hx), e.left_inv hx]

end IsLogChart

end MarkedSurface
