/-
The times at which the orbits of a height flow cross a level.
-/
import Canon.Lemmas.Manifold.SmoothRoot
import Canon.Lemmas.Sutured.DiagramOfField.HeightFlow

/-!
# Crossing times

An orbit of a height flow crosses a level at most once, and the time at which it does depends
continuously on the point, smoothly in the interior.  In a slab without zeros every level is
crossed, and an orbit that does not descend through a slab with finitely many zeros comes from
one of them.

## Main definitions

* `Sutured.levelTime g Θ c q`: the time at which the orbit of `q` is at the level `c`.

## Main results

* `Sutured.IsHeightFlow.contMDiffAt_levelTime`.
* `Sutured.IsHeightFlow.exists_time_of_slab`.
* `Sutured.IsHeightFlow.exists_time_or_tendsto_atBot`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The time at which the orbit of `q` is at the level `c`; some number if it never is. -/
def levelTime (g : M → ℝ) (Θ : ℝ → M → M) (c : ℝ) (q : M) : ℝ :=
  Classical.epsilon fun t => g (Θ t q) = c

namespace IsHeightFlow

variable {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  (h : IsHeightFlow v g Θ) {c : ℝ} {q : M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- At the crossing time the orbit is at the level. -/
theorem apply_levelTime (hex : ∃ t, g (Θ t q) = c) : g (Θ (levelTime g Θ c q) q) = c :=
  Classical.epsilon_spec hex

include h

variable [T2Space M]

/-- The crossing time is the only one. -/
theorem levelTime_eq (hq : v q ≠ 0) {t : ℝ} (ht : g (Θ t q) = c) : levelTime g Θ c q = t :=
  (h.strictMono_height hq).injective ((apply_levelTime ⟨t, ht⟩).trans ht.symm)

/-- The crossing time along an orbit. -/
theorem levelTime_flow (hq : v q ≠ 0) (hex : ∃ t, g (Θ t q) = c) (s : ℝ) :
    levelTime g Θ c (Θ s q) = levelTime g Θ c q - s :=
  h.levelTime_eq (h.field_flow_ne_zero hq s)
    (by rw [← h.map_add, sub_add_cancel]; exact apply_levelTime hex)

omit [T2Space M] in
/-- Points that are not zeros form an open set. -/
theorem eventually_field_ne_zero (hq : v q ≠ 0) : ∀ᶠ p in 𝓝 q, v p ≠ 0 := by
  have hd : Continuous fun p => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g p (v p)) :=
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field h.contMDiff_height
      h.contMDiff_field.contMDiffOn)).continuous
  filter_upwards [hd.continuousAt.eventually (eventually_gt_nhds (h.mfderiv_pos q hq))]
    with p hp h0
  have hz : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g p (v p)) = 0 := by
    rw [h0]; exact (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g p).map_zero
  exact absurd hz hp.ne'

/-- Near a point whose orbit crosses the level all orbits do, at a nearby time. -/
theorem eventually_levelTime_mem (hq : v q ≠ 0) (hex : ∃ t, g (Θ t q) = c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 q, (∃ t, g (Θ t p) = c) ∧
      levelTime g Θ c p ∈ Icc (levelTime g Θ c q - ε) (levelTime g Θ c q + ε) := by
  set τ := levelTime g Θ c q
  have hτ : g (Θ τ q) = c := apply_levelTime hex
  have hc : ∀ s, Continuous fun p => g (Θ s p) := fun s =>
    h.contMDiff_height.continuous.comp (h.continuous_time s)
  have h1 : g (Θ (τ - ε) q) < c := hτ ▸ h.strictMono_height hq (by linarith)
  have h2 : c < g (Θ (τ + ε) q) := hτ ▸ h.strictMono_height hq (by linarith)
  filter_upwards [(hc (τ - ε)).continuousAt.eventually (eventually_lt_nhds h1),
    (hc (τ + ε)).continuousAt.eventually (eventually_gt_nhds h2),
    h.eventually_field_ne_zero hq] with p hp1 hp2 hp
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc (by linarith : τ - ε ≤ τ + ε)
    (h.contMDiff_height.continuous.comp (h.continuous_orbit p)).continuousOn
    ⟨hp1.le, hp2.le⟩
  exact ⟨⟨t, htc⟩, (h.levelTime_eq hp htc).symm ▸ ht⟩

/-- The crossing time is continuous. -/
theorem continuousAt_levelTime (hq : v q ≠ 0) (hex : ∃ t, g (Θ t q) = c) :
    ContinuousAt (levelTime g Θ c) q := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h.eventually_levelTime_mem hq hex (half_pos hε)] with p ⟨_, hp1, hp2⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_le.2 ⟨by linarith, by linarith⟩) (half_lt_self hε)

/-- The point of crossing is continuous. -/
theorem continuousAt_flow_levelTime (hq : v q ≠ 0) (hex : ∃ t, g (Θ t q) = c) :
    ContinuousAt (fun p => Θ (levelTime g Θ c p) p) q :=
  h.continuous_flow.continuousAt.comp ((h.continuousAt_levelTime hq hex).prodMk continuousAt_id)

variable [CompactSpace M]

/-- The crossing time is smooth in the interior. -/
theorem contMDiffAt_levelTime (hqi : q ∈ (𝓡∂ 3).interior M) (hq : v q ≠ 0)
    (hex : ∃ t, g (Θ t q) = c) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (levelTime g Θ c) q := by
  set e := extChartAt (𝓡∂ 3) q with he
  have hint : e q ∈ interior e.target := (𝓡∂ 3).isInteriorPoint_iff.1 hqi
  have heq : e.symm (e q) = q := extChartAt_to_inv q
  have hsymm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ e.symm (e q) :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt (mem_interior_iff_mem_nhds.1 hint)
  set T := fun y => levelTime g Θ c (e.symm y)
  have hTc : ContinuousAt T (e q) :=
    ContinuousAt.comp (g := levelTime g Θ c) (heq.symm ▸ h.continuousAt_levelTime hq hex)
      hsymm.continuousAt
  have hT : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞ T (e q) := by
    refine Manifold.contMDiffAt_root (F := fun t y => g (Θ t (e.symm y)) - c) ?_
      (d := (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (Θ (T (e q)) (e.symm (e q)))
        (v (Θ (T (e q)) (e.symm (e q))))))
      ((h.hasDerivAt_height _ _).sub_const c) ?_ hTc ?_
    · have hΘ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (𝓡∂ 3) ∞
          (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 (e.symm p.2)) (T (e q), e q) := by
        have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun p : ℝ × M => Θ p.1 p.2)
            (T (e q), e.symm (e q)) := h.contMDiffAt_flow (heq.symm ▸ hqi)
        exact h1.comp (T (e q), e q)
          (contMDiffAt_fst.prodMk (hsymm.comp (T (e q), e q) contMDiffAt_snd))
      exact ((h.contMDiff_height.contMDiffAt).comp _ hΘ).sub contMDiffAt_const
    · rw [heq]
      exact (h.mfderiv_pos _ (h.field_flow_ne_zero hq _)).ne'
    · filter_upwards [hsymm.continuousAt.eventually
        (heq.symm ▸ h.eventually_levelTime_mem hq hex one_pos)] with y hy
      exact sub_eq_zero.2 (apply_levelTime hy.1)
  refine (hT.comp q contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 3) q] with p hp
  simp only [comp_apply, T, e.left_inv hp]

/-- The point of crossing is smooth in the interior. -/
theorem contMDiffAt_flow_levelTime (hqi : q ∈ (𝓡∂ 3).interior M) (hq : v q ≠ 0)
    (hex : ∃ t, g (Θ t q) = c) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fun p => Θ (levelTime g Θ c p) p) q :=
  ContMDiffAt.comp (g := fun p : ℝ × M => Θ p.1 p.2) (f := fun p => (levelTime g Θ c p, p)) q
    (h.contMDiffAt_flow hqi) ((h.contMDiffAt_levelTime hqi hq hex).prodMk contMDiffAt_id)

/-- In a slab without zeros every higher level is reached. -/
theorem exists_time_of_slab_of_le {hi : ℝ} (hne : ∀ p, g p ∈ Icc (g q) hi → v p ≠ 0)
    (hc : c ∈ Icc (g q) hi) : ∃ t, g (Θ t q) = c := by
  have hgc := h.contMDiff_height.continuous
  have hd : Continuous fun p => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g p (v p)) :=
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field h.contMDiff_height
      h.contMDiff_field.contMDiffOn)).continuous
  set K := g ⁻¹' Icc (g q) hi
  have hK : IsCompact K := (isClosed_Icc.preimage hgc).isCompact
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn ⟨q, le_rfl, hc.1.trans hc.2⟩ hd.continuousOn
  set δ : ℝ := (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g p₀ (v p₀))
  have hδ : 0 < δ := h.mfderiv_pos p₀ (hne p₀ hp₀)
  set T := (c - g q) / δ
  have hT : 0 ≤ T := div_nonneg (sub_nonneg.2 hc.1) hδ.le
  have hcont : Continuous fun t => g (Θ t q) := hgc.comp (h.continuous_orbit q)
  suffices c ≤ g (Θ T q) by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT hcont.continuousOn
      ⟨by simpa [h.map_zero] using hc.1, this⟩
    exact ⟨t, ht⟩
  by_contra hlt
  have hmono := h.monotone_height q
  have hin : ∀ t ∈ Icc 0 T, Θ t q ∈ K := fun t ht =>
    ⟨by simpa [h.map_zero] using hmono ht.1, ((hmono ht.2).trans (not_le.1 hlt).le).trans hc.2⟩
  have := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv hcont.continuousOn
    (fun t _ => (h.hasDerivAt_height q t).differentiableAt.differentiableWithinAt)
    (C := δ) (fun t ht => by
      rw [(h.hasDerivAt_height q t).deriv]
      exact hmin (hin t (interior_subset ht)))
    0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
  simp only [sub_zero, h.map_zero] at this
  rw [mul_div_cancel₀ _ hδ.ne'] at this
  linarith [not_le.1 hlt]

/-- In a slab without zeros every level is reached. -/
theorem exists_time_of_slab {lo hi : ℝ} (hne : ∀ p, g p ∈ Icc lo hi → v p ≠ 0)
    (hq : g q ∈ Icc lo hi) (hc : c ∈ Icc lo hi) : ∃ t, g (Θ t q) = c := by
  rcases le_total (g q) c with hle | hle
  · exact h.exists_time_of_slab_of_le (hi := hi)
      (fun p hp => hne p ⟨hq.1.trans hp.1, hp.2⟩) ⟨hle, hc.2⟩
  · obtain ⟨t, ht⟩ := h.neg.exists_time_of_slab_of_le (q := q) (c := -c) (hi := -lo)
      (fun p hp => neg_ne_zero.2 (hne p
        ⟨by linarith [hp.2], (neg_le_neg_iff.1 hp.1).trans hq.2⟩))
      ⟨neg_le_neg hle, neg_le_neg hc.1⟩
    exact ⟨-t, neg_injective ht⟩

/-- An orbit either descends to the level or comes from a zero between it and the point. -/
theorem exists_time_or_tendsto_atBot (hq : v q ≠ 0) (hc : c ≤ g q)
    (hfin : {p | v p = 0 ∧ g p ∈ Icc c (g q)}.Finite) :
    (∃ t, g (Θ t q) = c) ∨
      ∃ p, v p = 0 ∧ g p ∈ Icc c (g q) ∧ Tendsto (fun t => Θ t q) atBot (𝓝 p) := by
  refine or_iff_not_imp_left.2 fun hno => ?_
  have hgc := h.contMDiff_height.continuous
  have hcont : Continuous fun t => g (Θ t q) := hgc.comp (h.continuous_orbit q)
  have hgt : ∀ t, c < g (Θ t q) := by
    intro t
    by_contra hle
    have ht0 : t ≤ 0 := (h.strictMono_height hq).le_iff_le.1
      (show g (Θ t q) ≤ g (Θ 0 q) by rw [h.map_zero]; exact (not_lt.1 hle).trans hc)
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht0 hcont.continuousOn
      ⟨not_lt.1 hle, by simpa [h.map_zero] using hc⟩
    exact hno ⟨s, hs⟩
  have hbdd : BddBelow (range fun t => g (Θ t q)) :=
    ⟨c, by rintro _ ⟨t, rfl⟩; exact (hgt t).le⟩
  set L := ⨅ t, g (Θ t q)
  have hL : Tendsto (fun t => g (Θ t q)) atBot (𝓝 L) :=
    tendsto_atBot_ciInf (h.monotone_height q) hbdd
  have hLc : L ∈ Icc c (g q) :=
    ⟨le_ciInf fun t => (hgt t).le, (ciInf_le hbdd 0).trans_eq (by simp [h.map_zero])⟩
  set Z := {p | v p = 0 ∧ g p ∈ Icc c (g q)}
  -- every point near which the orbit returns is one of the zeros
  have hZ : ∀ p, MapClusterPt p atBot (fun t => Θ t q) → p ∈ Z := by
    intro p hp
    have hlim : ∀ s, g (Θ s p) = L := fun s => by
      have h1 : MapClusterPt (g (Θ s p)) atBot fun t => g (Θ s (Θ t q)) :=
        hp.continuousAt_comp (f := fun x => g (Θ s x)) (hgc.comp (h.continuous_time s)).continuousAt
      have h2 : Tendsto (fun t => g (Θ s (Θ t q))) atBot (𝓝 L) := by
        simpa [comp_def, h.map_add] using
          hL.comp (tendsto_atBot_add_const_left atBot s tendsto_id)
      exact eq_of_nhds_neBot (h1.clusterPt.mono h2)
    refine ⟨by_contra fun hp0 => ?_, ?_⟩
    swap
    · rwa [show g p = L by simpa [h.map_zero] using hlim 0]
    exact (h.strictMono_height hp0 one_pos).ne ((hlim 0).trans (hlim 1).symm)
  obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
  have hev : ∀ᶠ t in atBot, Θ t q ∈ ⋃ p ∈ Z, U p := by
    by_contra hnot
    have hclosed : IsClosed (⋃ p ∈ Z, U p)ᶜ :=
      (isOpen_biUnion fun p _ => (hU p).2).isClosed_compl
    obtain ⟨p, hp, hpc⟩ := hclosed.isCompact.exists_mapClusterPt_of_frequently
      (l := atBot) (f := fun t => Θ t q) (not_eventually.1 hnot)
    exact hp (mem_iUnion₂.2 ⟨p, hZ p hpc, (hU p).1⟩)
  obtain ⟨T, hT⟩ := eventually_atBot.1 hev
  obtain ⟨p₀, hp₀, hTp₀⟩ := mem_iUnion₂.1 (hT T le_rfl)
  have hin : (fun t => Θ t q) '' Iic T ⊆ U p₀ := by
    refine (isPreconnected_Iic.image _
      (h.continuous_orbit q).continuousOn).subset_left_of_subset_union
      (v := ⋃ p ∈ Z \ {p₀}, U p) (hU p₀).2 (isOpen_biUnion fun p _ => (hU p).2) ?_ ?_
      ⟨Θ T q, ⟨T, self_mem_Iic, rfl⟩, hTp₀⟩
    · refine disjoint_iUnion₂_right.2 fun p hp => hdisj hp₀ hp.1 (Ne.symm hp.2)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 (hT t ht)
      rcases eq_or_ne p p₀ with rfl | hne
      · exact Or.inl htp
      · exact Or.inr (mem_iUnion₂.2 ⟨p, ⟨hp, hne⟩, htp⟩)
  refine ⟨p₀, hp₀.1, hp₀.2, tendsto_nhds_of_unique_mapClusterPt fun p hp => ?_⟩
  by_contra hne
  have hev' : ∀ᶠ t in atBot, Θ t q ∈ U p₀ := by
    filter_upwards [eventually_le_atBot T] with t ht
    exact hin ⟨t, ht, rfl⟩
  obtain ⟨t, ht, ht'⟩ := ((hp.frequently ((hU p).2.mem_nhds (hU p).1)).and_eventually hev').exists
  exact disjoint_left.1 (hdisj (hZ p hp) hp₀ hne) ht ht'

end IsHeightFlow

end Sutured
