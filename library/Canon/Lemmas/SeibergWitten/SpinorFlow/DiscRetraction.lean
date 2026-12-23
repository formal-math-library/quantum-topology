/-
A surface without points retracts onto the complement of discs.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.CrossingMap

/-!
# The retraction onto the complement of discs

## Main results

* `SeibergWitten.SpinorFlow.eventually_exists_retraction`: a surface without finitely many points
  retracts onto the complement of small discs about them.
-/

open Filter Set Topology

noncomputable section

namespace SeibergWitten.SpinorFlow

/-- What holds near zero holds in small balls. -/
theorem eventually_forall_norm_lt {E : Type*} [NormedAddCommGroup E] {p : E → Prop}
    (h : ∀ᶠ w in 𝓝 0, p w) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ w, ‖w‖ < r → p w := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr w hw
  exact h (by simpa using hw.trans hr.2)

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- Small discs about the points of a finite set are disjoint. -/
theorem eventually_chartPoint_injective [T2Space D] (C : Finset D) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (∀ c ∈ C, ∀ w, ‖w‖ < r → chartAt ℂ c c + w ∈ (chartAt ℂ c).target) ∧
      ∀ c ∈ C, ∀ c' ∈ C, ∀ w w', ‖w‖ < r → ‖w'‖ < r → chartPoint c w = chartPoint c' w' →
        c = c' ∧ w = w' := by
  have h1 (c : D) : ∀ᶠ w : ℂ in 𝓝 0, chartAt ℂ c c + w ∈ (chartAt ℂ c).target := by
    refine (by fun_prop : ContinuousAt (fun w => chartAt ℂ c c + w) 0).eventually
      ((chartAt ℂ c).open_target.mem_nhds ?_)
    simp
  have h2 := (Finset.eventually_all C).2 fun c _ => eventually_forall_norm_lt (h1 c)
  refine h2.and ((Finset.eventually_all C).2 fun c hc => (Finset.eventually_all C).2 fun c' _ => ?_)
  by_cases hcc : c = c'
  · subst hcc
    filter_upwards [h2] with r hr w w' hw hw' h
    exact ⟨rfl, add_left_cancel ((chartAt ℂ c).symm.injOn (hr c hc w hw) (hr c hc w' hw') h)⟩
  · obtain ⟨U, V, hU, hV, hcU, hcV, hUV⟩ := t2_separation hcc
    have h3 := (continuousAt_chartPoint c).eventually (hU.mem_nhds ((chartPoint_zero c).symm ▸ hcU))
    have h4 := (continuousAt_chartPoint c').eventually
      (hV.mem_nhds ((chartPoint_zero c').symm ▸ hcV))
    filter_upwards [eventually_forall_norm_lt h3, eventually_forall_norm_lt h4]
      with r hr hr' w w' hw hw' h
    exact absurd (h ▸ hr w hw) (disjoint_right.1 hUV (hr' w' hw'))

/-- **The retraction** of a surface without finitely many points onto the complement of small discs
about them. -/
theorem eventually_exists_retraction [T2Space D] (C : Finset D) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ ρ : D → D, (∀ z ∉ C, ContinuousAt ρ z) ∧
      (∀ z ∉ C, ∀ c ∈ C, ∀ w, ‖w‖ < r → ρ z ≠ chartPoint c w) ∧
      (∀ z, (∀ c ∈ C, ∀ w, ‖w‖ ≤ r → chartPoint c w ≠ z) → ∀ᶠ z' in 𝓝 z, ρ z' = z') ∧
      ∀ c ∈ C, ∀ w, w ≠ 0 → ‖w‖ ≤ r → ρ (chartPoint c w) = chartPoint c ((r / ‖w‖ : ℝ) • w) := by
  classical
  obtain ⟨r₀, ⟨ht, hinj⟩, hr₀⟩ :=
    ((eventually_chartPoint_injective C).and self_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  let P (z : D) : Prop := ∃ q : D × ℂ, q.1 ∈ C ∧ ‖q.2‖ ≤ r ∧ chartPoint q.1 q.2 = z
  let ρ (z : D) : D :=
    if h : P z then chartPoint h.choose.1 ((r / ‖h.choose.2‖ : ℝ) • h.choose.2) else z
  have h1 (c) (hc : c ∈ C) (w : ℂ) (hw : ‖w‖ ≤ r) :
      ρ (chartPoint c w) = chartPoint c ((r / ‖w‖ : ℝ) • w) := by
    have hP : P (chartPoint c w) := ⟨(c, w), hc, hw, rfl⟩
    obtain ⟨e1, e2⟩ := hinj _ hP.choose_spec.1 c hc _ w (hP.choose_spec.2.1.trans_lt hr.2)
      (hw.trans_lt hr.2) hP.choose_spec.2.2
    simp only [ρ, dif_pos hP]
    rw [e1, e2]
  have h2 (z) (hz : ¬ P z) : ρ z = z := dif_neg hz
  have hnorm (w : ℂ) (hw : w ≠ 0) : ‖(r / ‖w‖ : ℝ) • w‖ = r := by
    rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw),
      Real.norm_of_nonneg hr.1.le]
  have h0 (z) (hz : ∀ c ∈ C, ∀ w, ‖w‖ ≤ r → chartPoint c w ≠ z) : ∀ᶠ z' in 𝓝 z, ρ z' = z' := by
    have h3 (c) (hc : c ∈ C) : ∀ᶠ z' in 𝓝 z, ∀ w, ‖w‖ ≤ r → chartPoint c w ≠ z' := by
      have h4 : IsCompact (chartPoint c '' Metric.closedBall 0 r) :=
        (isCompact_closedBall _ _).image_of_continuousOn fun w hw =>
          (ContinuousAt.comp (g := (chartAt ℂ c).symm) ((chartAt ℂ c).continuousAt_symm
            (ht c hc w ((by simpa using hw : ‖w‖ ≤ r).trans_lt hr.2)))
              (by fun_prop)).continuousWithinAt
      filter_upwards [h4.isClosed.isOpen_compl.mem_nhds (x := z) fun ⟨w, hw, h⟩ =>
        hz c hc w (by simpa using hw) h] with z' hz' w hw h
      exact hz' ⟨w, by simpa using hw, h⟩
    filter_upwards [(Finset.eventually_all C).2 h3] with z' hz'
    exact h2 z' fun ⟨q, hq, hqr, h⟩ => hz' q.1 hq q.2 hqr h
  refine ⟨ρ, fun z hz => ?_, fun z hz c hc w hw h => ?_, h0, fun c hc w _ hw => h1 c hc w hw⟩
  · by_cases hzb : ∃ c ∈ C, ∃ w, ‖w‖ < r₀ ∧ chartPoint c w = z
    · -- near the disc
      obtain ⟨c, hc, w₀, hw₀, rfl⟩ := hzb
      set κ := chartAt ℂ c
      have hsrc : chartPoint c w₀ ∈ κ.source := κ.map_target (ht c hc w₀ hw₀)
      have hκw : κ (chartPoint c w₀) - κ c = w₀ := by
        rw [chartPoint, κ.right_inv (ht c hc w₀ hw₀), add_sub_cancel_left]
      have hw0 : w₀ ≠ 0 := fun h => hz (by rw [h, chartPoint_zero]; exact hc)
      have hcw : ContinuousAt (fun z => κ z - κ c) (chartPoint c w₀) :=
        (κ.continuousAt hsrc).sub continuousAt_const
      have h3 : ρ =ᶠ[𝓝 (chartPoint c w₀)] fun z =>
          chartPoint c ((max 1 (r / ‖κ z - κ c‖) : ℝ) • (κ z - κ c)) := by
        filter_upwards [κ.open_source.mem_nhds hsrc, hcw.norm.eventually_lt_const
          (show ‖κ (chartPoint c w₀) - κ c‖ < r₀ by rwa [hκw])] with z hzs hzr
        have h4 : chartPoint c (κ z - κ c) = z := by
          rw [chartPoint, add_sub_cancel, κ.left_inv hzs]
        by_cases h5 : ‖κ z - κ c‖ ≤ r
        · conv_lhs => rw [← h4]
          rw [h1 c hc _ h5]
          by_cases h6 : κ z - κ c = 0
          · simp [h6]
          · rw [max_eq_right ((one_le_div₀ (norm_pos_iff.2 h6)).2 h5)]
        · rw [h2 z, max_eq_left, one_smul, h4]
          · exact (div_le_one₀ (hr.1.trans (not_le.1 h5))).2 (not_le.1 h5).le
          · rintro ⟨q, hq, hqr, hqz⟩
            obtain ⟨-, h6⟩ := hinj q.1 hq c hc q.2 _ (hqr.trans_lt hr.2) hzr (hqz.trans h4.symm)
            exact h5 (h6 ▸ hqr)
      refine ContinuousAt.congr ?_ h3.symm
      have h4 : ContinuousAt (fun z => (max 1 (r / ‖κ z - κ c‖) : ℝ) • (κ z - κ c))
          (chartPoint c w₀) := by
        refine ContinuousAt.smul (continuousAt_const.max (continuousAt_const.div hcw.norm ?_)) hcw
        rwa [hκw, norm_ne_zero_iff]
      refine ContinuousAt.comp (g := κ.symm) (κ.continuousAt_symm ?_) (continuousAt_const.add h4)
      refine ht c hc _ ?_
      rw [hκw]
      rcases le_total ‖w₀‖ r with h5 | h5
      · rw [max_eq_right ((one_le_div₀ (norm_pos_iff.2 hw0)).2 h5), hnorm w₀ hw0]
        exact hr.2
      · rwa [max_eq_left ((div_le_one₀ (hr.1.trans_le h5)).2 h5), one_smul]
    · exact continuousAt_id.congr (EventuallyEq.symm (h0 z fun c hc w hw h =>
        hzb ⟨c, hc, w, hw.trans_lt hr.2, h⟩))
  · by_cases hP : P z
    · obtain ⟨q, hq, hqr, rfl⟩ := hP
      have hq0 : q.2 ≠ 0 := fun h => hz (by rw [h, chartPoint_zero]; exact hq)
      rw [h1 q.1 hq q.2 hqr] at h
      obtain ⟨-, h3⟩ := hinj q.1 hq c hc _ w ((hnorm _ hq0).trans_lt hr.2) (hw.trans hr.2) h
      exact hw.ne (h3 ▸ hnorm _ hq0)
    · exact hP ⟨(c, w), hc, hw.le, h.symm.trans (h2 z hP)⟩

end SeibergWitten.SpinorFlow
