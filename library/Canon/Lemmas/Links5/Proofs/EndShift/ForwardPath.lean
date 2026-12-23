/-
Paths that leave a marked point forward along the boundary.
-/
import Canon.Export.Skein.ShiftedLift
import Canon.Lemmas.Published5.EndShift.Forward

/-!
# Paths that leave a marked point forward

A path in the boundary of an oriented surface that sets out forward from a marked point is, for
short times, after that point in its end chart.  It stays so when an isotopy that moves the marked
points forward is applied to it.

## Main results

* `Links5.exists_pos_forall_lt`: two oriented half-discs order the boundary near a common point in
  the same way.
* `Links5.eventually_after_of_leavesPositively`: the path is after the marked point.
* `Links5.eventually_after_moved`: so is the moved path, however the time is divided.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.RelFibred Skein.HalfPlaneBoundary MixedLemmas.Skein
open Published5.EndShift

noncomputable section

namespace Links5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S} {r : ℕ}
  {κ : Fin r → OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
  {Ψ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S)}

/-- Near a common boundary point of two oriented half-discs, a point that comes after it in the
first one comes after it in the second one. -/
theorem exists_pos_forall_lt {ψ ψ' : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ)
    (hψ' : IsOrientedHalfDisc o ψ') {a d : ℝ} (h : ψ (bpt a) = ψ' (bpt d)) :
    ∃ δ > 0, ∀ b s, |b - a| < δ → |s - d| < δ → ψ (bpt b) = ψ' (bpt s) → b < a → s < d := by
  obtain ⟨w, w', hw, hw', hpos⟩ := BoundaryDirection.exists_hasDerivAt_chart hψ hψ' h
  have hp : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} {x : ℝ},
      HasDerivAt f v x → HasDerivAt (fun s => f s 1) (v 1) x := fun hf =>
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt _ hf
  obtain ⟨δ, hδ, hs⟩ := BoundaryDirection.exists_forall_slope_mul_pos (hp hw)
    (left_ne_zero_of_mul hpos.ne')
  obtain ⟨δ', hδ', hs'⟩ := BoundaryDirection.exists_forall_slope_mul_pos (hp hw')
    (right_ne_zero_of_mul hpos.ne')
  refine ⟨min δ δ', lt_min hδ hδ', fun b s hb hs0 e hba => ?_⟩
  have h1 := hs b hba.ne (hb.trans_le (min_le_left _ _))
  by_contra! hds
  rcases hds.eq_or_lt with rfl | hds
  · rw [e, ← h, sub_self, zero_div, zero_mul] at h1
    exact lt_irrefl _ h1
  have h2 := hs' s hds.ne' (hs0.trans_le (min_le_right _ _))
  rw [← e, ← h] at h2
  rw [div_mul_eq_mul_div] at h1 h2
  have h3 := ((div_pos_iff.1 h1).resolve_left fun h => absurd h.2 (by linarith)).1
  have h4 := ((div_pos_iff.1 h2).resolve_right fun h => absurd h.2 (by linarith)).1
  nlinarith [mul_neg_of_neg_of_pos h3 h4, mul_self_nonneg
    (extChartAt (𝓡∂ 2) (ψ (bpt a)) (ψ (bpt b)) 1 - extChartAt (𝓡∂ 2) (ψ (bpt a)) (ψ (bpt a)) 1)]

/-- A path that sets out forward from a marked point is after it for short times. -/
theorem eventually_after_of_leavesPositively [T2Space S] (hκ : IsEndCharts o P κ) (i : Fin r)
    {w : ℝ → S} (hw : ContinuousAt w 0) (h0 : w 0 = (κ i).symm (halfPoint 0 0))
    (h : Export.LeavesPositively o w) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ v > 0, w u = (κ i).symm (halfPoint 0 v) := by
  obtain ⟨ψ, hψ, x, hx, hx0, hxw, hev⟩ := h
  set a := x.1 1
  have hxa : x = bpt a := eq_bpt hx0
  have hb : ∀ s, ((κ i).symm ∘ SurfaceDiagram.flipChart) (bpt s) = (κ i).symm (halfPoint 0 (-s)) :=
    fun s => by rw [Function.comp_apply, bpt_eq_halfPoint, flipChart_halfPoint]
  obtain ⟨δ, hδ, hlt⟩ := exists_pos_forall_lt (a := a) (d := 0) hψ (hκ.isOrientedHalfDisc i)
    (by
      have h := hb 0
      rw [neg_zero, ← h0, ← hxw, hxa] at h
      exact h.symm)
  -- the parameters of the path in the half-disc tend to that of the marked point
  set K := {b : ℝ | b ∈ Icc (-3) 3 ∧ δ ≤ |b - a|}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have hKm : w 0 ∉ (fun b => ψ (bpt b)) '' K := by
    rintro ⟨b, hb, e⟩
    have h1 : bpt b = x := hψ.2.2.1 (bpt_mem_standardHalfDisc (abs_le.2 hb.1)) hx (e.trans hxw.symm)
    have h2 : b = a := by rw [← bpt_val_one b, h1]
    have h3 := hb.2
    rw [h2, sub_self, abs_zero] at h3
    exact hδ.not_ge h3
  have e1 : ∀ᶠ u in 𝓝 (0 : ℝ), w u ∉ (fun b => ψ (bpt b)) '' K :=
    hw.eventually ((hK.image (hψ.1.continuous.comp
      BoundaryDirection.continuous_bpt)).isClosed.isOpen_compl.mem_nhds hKm)
  have hs : w 0 ∈ (κ i).source := h0 ▸ hκ.symm_mem i _
  have e2 : ∀ᶠ u in 𝓝 (0 : ℝ), w u ∈ (κ i).source :=
    hw.eventually ((κ i).open_source.mem_nhds hs)
  have e3 : ∀ᶠ u in 𝓝 (0 : ℝ), |(κ i (w u)).1 1| < δ := by
    have hc : ContinuousAt (fun u => |(κ i (w u)).1 1|) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp
        (continuous_subtype_val.continuousAt.comp
          (((κ i).continuousAt hs).comp hw))).abs
    refine hc.eventually (gt_mem_nhds (show |(κ i (w 0)).1 1| < δ from ?_))
    rwa [h0, hκ.apply_symm, halfPoint_val_one, abs_zero]
  filter_upwards [hev, nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds e3]
    with u ⟨y, hy, hy0, hya, hyw⟩ h1 h2 h3
  have hyb : y = bpt (y.1 1) := eq_bpt hy0
  have hwb : w u ∈ (𝓡∂ 2).boundary S := hyw ▸ (hψ.2.2.2 y).2 hy0
  refine ⟨_, ?_, (symm_halfPoint_of_mem_boundary h2 hwb).symm⟩
  refine neg_neg_iff_pos.1 (hlt (y.1 1) _ (lt_of_not_ge fun hn => h1 ⟨y.1 1, ⟨?_, hn⟩, ?_⟩) ?_ ?_
    hya)
  · exact abs_le.1 (hy 1)
  · rw [← hyw]
    exact congrArg ψ hyb.symm
  · rwa [sub_zero, abs_neg]
  · refine (congrArg ψ hyb.symm).trans (hyw.trans ?_)
    refine Eq.trans ?_ (hb _).symm
    rw [neg_neg]
    exact (symm_halfPoint_of_mem_boundary h2 hwb).symm

/-- A path of boundary points that is after a marked point for short times stays so when it is moved
by an isotopy that moves the marked points forward, however the time is divided between the two. -/
theorem eventually_after_moved (hκ : IsEndCharts o P κ) (hΨ : MovesForward o P Ψ) (i : Fin r)
    {w : ℝ → S} (hw : Continuous w) (hwb : ∀ u ∈ Icc (0 : ℝ) 1, w u ∈ (𝓡∂ 2).boundary S)
    (h0 : w 0 = (κ i).symm (halfPoint 0 0))
    (h : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ v > 0, w u = (κ i).symm (halfPoint 0 v)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∃ v > 0,
      (Ψ (s * δ, w ((1 - s) * δ))).2 = (κ i).symm (halfPoint 0 v) := by
  set m := (κ i).symm (halfPoint 0 0) with hm
  set F : ℝ × ℝ → S := fun p => (Ψ (p.1, w p.2)).2 with hF
  have hFc : Continuous F := continuous_snd.comp (Ψ.continuous.comp (continuous_fst.prodMk
    (hw.comp continuous_snd)))
  have hF0 : ∀ t, F (t, 0) = (Ψ (t, m)).2 := fun t => by simp only [hF, h0]
  have hF0' : ∀ t, F (0, t) = w t := fun t => by simp only [hF, hΨ.zero]
  have hFb : ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → F p ∈ (𝓡∂ 2).boundary S := fun p hp =>
    (SurfaceDiagram.isBoundaryPoint_homeomorph_iff
      (SurfaceDiagram.timeDiffeo Ψ hΨ.fst_eq p.1).toHomeomorph _).2 (hwb p.2 hp)
  -- for small times everything happens in the chart
  have hS : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), F p ∈ (κ i).source := by
    refine hFc.continuousAt.eventually ((κ i).open_source.mem_nhds ?_)
    rw [hF0, hΨ.zero]
    exact hκ.symm_mem i _
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hS
  obtain ⟨ε₁, hε₁, h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  obtain ⟨ε₂, hε₂, h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_forward hκ hΨ i)
  filter_upwards [Ioo_mem_nhdsGT hε, Ioo_mem_nhdsGT hε₁, Ioo_mem_nhdsGT hε₂,
    Ioc_mem_nhdsGT one_pos] with δ hδ hδ₁ hδ₂ hδ3
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F (s * δ, t * δ) ∈ (κ i).source := by
    intro s hs t ht
    refine hball ?_
    rw [Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs]
    refine max_lt ?_ ?_ <;> rw [abs_of_nonneg (mul_nonneg (by simp_all) hδ.1.le)]
    · exact (mul_le_of_le_one_left hδ.1.le hs.2).trans_lt hδ.2
    · exact (mul_le_of_le_one_left hδ.1.le ht.2).trans_lt hδ.2
  have hb : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, F (s, t * δ) ∈ (𝓡∂ 2).boundary S := fun s t ht =>
    hFb _ ⟨mul_nonneg ht.1 hδ.1.le, mul_le_one₀ ht.2 hδ.1.le hδ3.2⟩
  have hgc : ContinuousOn (fun x => (κ i x).1 1) (κ i).source :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn (κ i).continuousOn)
  have hg : ∀ v, (κ i ((κ i).symm (halfPoint 0 v))).1 1 = v := fun v => by
    rw [hκ.apply_symm, halfPoint_val_one]
  have hpw : ∀ t ∈ Ioc (0 : ℝ) δ, 0 < (κ i (F (0, t))).1 1 := fun t ht => by
    obtain ⟨v, hv, h⟩ := h₁ ⟨ht.1, ht.2.trans_lt hδ₁.2⟩
    rw [hF0', h, hg]
    exact hv
  have hpΨ : ∀ t ∈ Ioc (0 : ℝ) δ, 0 < (κ i (F (t, 0))).1 1 := fun t ht => by
    obtain ⟨v, hv, h⟩ := h₂ ⟨ht.1, ht.2.trans_lt hδ₂.2⟩
    rw [hF0, h, hg]
    exact hv
  have h00 : (κ i (F (0, 0))).1 1 = 0 := by rw [hF0, hΨ.zero, hg]
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (κ i (F (s * δ, (1 - s) * δ))).1 1 := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hs1
    · rw [sub_self, zero_mul, one_mul]
      exact hpΨ δ ⟨hδ.1, le_rfl⟩
    by_contra! hle
    have hw : 0 ≤ (κ i (F (s * δ, 0))).1 1 := by
      rcases hs.1.eq_or_lt with rfl | hs0
      · rw [zero_mul, h00]
      · exact (hpΨ _ ⟨mul_pos hs0 hδ.1, mul_le_of_le_one_left hδ.1.le hs.2⟩).le
    have hsub : ∀ s' ∈ Icc 0 s, s' ∈ Icc (0 : ℝ) 1 ∧ 1 - s' ∈ Icc (0 : ℝ) 1 := fun s' h =>
      ⟨⟨h.1, h.2.trans hs.2⟩, sub_nonneg.2 (h.2.trans hs.2), sub_le_self _ h.1⟩
    obtain ⟨s', hs', he⟩ := intermediate_value_Icc' hs.1 (f := fun s' =>
        (κ i (F (s' * δ, (1 - s') * δ))).1 1 - (κ i (F (s' * δ, 0))).1 1)
      ((hgc.comp (hFc.comp (by fun_prop)).continuousOn fun s' h =>
        hin s' (hsub s' h).1 _ (hsub s' h).2).sub
        (hgc.comp (hFc.comp (by fun_prop)).continuousOn fun s' h => by
          have := hin s' (hsub s' h).1 0 ⟨le_rfl, zero_le_one⟩
          rwa [zero_mul] at this))
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by beta_reduce; linarith, by
        beta_reduce
        rw [zero_mul, sub_zero, one_mul, h00, sub_zero]
        exact (hpw δ ⟨hδ.1, le_rfl⟩).le⟩)
    have hs1' : 0 < (1 - s') * δ := mul_pos (sub_pos.2 (hs'.2.trans_lt hs1)) hδ.1
    have h1 := hin s' (hsub s' hs').1 _ (hsub s' hs').2
    have h2 := hin s' (hsub s' hs').1 0 ⟨le_rfl, zero_le_one⟩
    have hb2 := hb (s' * δ) 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_mul] at h2 hb2
    have h3 : F (s' * δ, (1 - s') * δ) = F (s' * δ, 0) := by
      rw [← symm_halfPoint_of_mem_boundary h1 (hb _ _ (hsub s' hs').2),
        ← symm_halfPoint_of_mem_boundary h2 hb2, sub_eq_zero.1 he]
    have h4 : w ((1 - s') * δ) = w 0 :=
      (SurfaceDiagram.timeDiffeo Ψ hΨ.fst_eq (s' * δ)).injective h3
    have h5 := hpw _ ⟨hs1', mul_le_of_le_one_left hδ.1.le (hsub s' hs').2.2⟩
    rw [hF0', h4, h0, hg] at h5
    exact lt_irrefl _ h5
  intro s hs
  have h1 : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  exact ⟨_, hu s hs, (symm_halfPoint_of_mem_boundary (hin s hs _ h1) (hb _ _ h1)).symm⟩

end Links5
