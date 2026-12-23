import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Gluing

/-!
# The chart along a branch

The glued chart about a closed branch from a source to a saddle of index one is a chart for
cancellation.

## Main results

* `exists_cancellingChart`: the chart.
-/

noncomputable section

open Set Filter Metric Real
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

open MorseDynamics LinearZeroFlow

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {p q p' : M.carrier}

/-- A branch from a source to a saddle of index one has a chart for cancellation, when the other
branch into the saddle comes from another source. -/
theorem exists_cancellingChart {x x' : M.carrier} (hp : p ∈ H.zeros 0) (hp' : p' ∈ H.zeros 0)
    (hne : p ≠ p') (hq : q ∈ H.zeros 1) (hxp : Tendsto (fun t => H.flow t x) atBot (𝓝 p))
    (hxq : Tendsto (fun t => H.flow t x) atTop (𝓝 q))
    (hx'p : Tendsto (fun t => H.flow t x') atBot (𝓝 p'))
    (hx'q : Tendsto (fun t => H.flow t x') atTop (𝓝 q)) :
    Nonempty (CancellingChart H p q p') := by
  obtain ⟨e, f, hc⟩ := LinearZeroFlow.exists_linearCharts_common_point hp hq hxp hxq
  obtain ⟨g, k, B, W, ρ, E, hS, hEat, hPc, hinner, hρ1, hsrc, hE₁, hE₂, haxis, hpE, hEp, hqE⟩ :=
    hc.exists_gluedChart hne hp hp' hq hx'p hx'q
  obtain ⟨he, hf, hebox, hfbox, -⟩ := id hc
  set P := interpolationMap g k B
  set S₁ := e.source ∩ e ⁻¹' axisTube (-1) 2 ρ
  set S₂ := f.source ∩ f ⁻¹' axisTube (-1) (4 / 5) ρ
  have hS₁o : IsOpen S₁ := e.isOpen_inter_preimage (isOpen_axisTube _ _ _)
  have hS₂o : IsOpen S₂ := f.isOpen_inter_preimage (isOpen_axisTube _ _ _)
  set τ := fun z : ℝ => z + ramp (1 / 2) (2 / 3) z * (4 - 1 / z - z)
  have hmono := strictMonoOn_axis
  have hlt : (1 : ℝ) / 2 < 2 / 3 := by norm_num
  have hτ : ∀ {z : ℝ}, 2 / 3 ≤ z → τ z = 4 - 1 / z := fun {z} hz => by
    simp only [τ]
    rw [ramp_eq_one hlt hz]
    ring
  set N : Set Space := shiftSaddle ⁻¹' ({a | a 0 ∈ Ioo (-4 : ℝ) 4 ∧ ‖perp a‖ < 4} ∩
    (f.target ∩ f.symm ⁻¹' (E.source ∩ S₂)))
  have hNo : IsOpen N := IsOpen.preimage contDiff_shiftSaddle.continuous
    (((isOpen_Ioo.preimage (by fun_prop : Continuous fun y : Space => y 0)).inter
      (isOpen_lt continuous_perp.norm continuous_const)).inter
      (f.isOpen_inter_preimage_symm (E.open_source.inter hS₂o)))
  have hN4 : (EuclideanSpace.single 0 (4 : ℝ) : Space) ∈ N := by
    have h : shiftSaddle (EuclideanSpace.single 0 (4 : ℝ) : Space) = EuclideanSpace.single 0 0 := by
      simp [shiftSaddle]
    rw [mem_preimage, h]
    refine ⟨by simp, hfbox (single_mem_coordBox (by norm_num)), ?_⟩
    rw [mem_preimage, hc.symm_saddle_zero]
    exact hqE
  obtain ⟨rN, hrN, hballN⟩ := Metric.isOpen_iff.1 hNo _ hN4
  have hevT := exists_tube_subset (a := -(1 / 4)) (b := 4 + 1 / 4) E.open_target haxis
  obtain ⟨η, hη, hηT, hηm⟩ := (eventually_mem_nhdsWithin.and (hevT.and
    (nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < min (1 / 4) (rN / 3) by
      positivity))))).exists
  rw [mem_Ioi] at hη
  simp only [lt_min_iff] at hηm
  have hNtube : ∀ {y : Space}, |y 0 - 4| ≤ η → ‖perp y‖ ≤ η → y ∈ N := by
    intro y h1 h2
    refine hballN (mem_ball_iff_norm.2 ?_)
    rw [← smul_single_add_perp y, smul_single_one, add_sub_right_comm, ← PiLp.single_sub]
    refine (norm_add_le _ _).trans_lt ?_
    rw [PiLp.norm_single, Real.norm_eq_abs]
    linarith
  have hNsymm : ∀ {y : Space}, y ∈ N → E.symm y = f.symm (shiftSaddle y) := by
    rintro y ⟨-, hyt, hyS, hyS₂⟩
    have h := hE₂ _ hyS hyS₂
    rw [f.right_inv hyt, shiftSaddle_shiftSaddle] at h
    conv_lhs => rw [← h]
    exact E.left_inv hyS
  have htube : cancellingTube η ⊆ E.target := fun y hy =>
    hηT y ⟨by linarith [hy.1.1, hηm.1], by linarith [hy.1.2, hηm.1]⟩ hy.2
  -- the field in the two pieces
  have hcases : ∀ y ∈ cancellingTube η, (∃ x ∈ S₁, E.symm y = x ∧ P (e x) = y ∧
        chartVelocity E H.field y = fderiv ℝ P (e x) (e x)) ∨
      ∃ x ∈ S₂, E.symm y = x ∧ shiftSaddle (f x) = y ∧
        chartVelocity E H.field y = shiftLinear (rateMap 1 (f x)) := by
    intro y hy
    have hyt := htube hy
    set x := E.symm y
    have hxS : x ∈ E.source := E.map_target hyt
    have hFx : E x = y := E.right_inv hyt
    have h0 : H.flow 0 x ∈ E.source := by rw [H.isFlow.map_zero]; exact hxS
    have h1 := H.isFlow.hasDerivAt_chart hEat h0
    rw [H.isFlow.map_zero, show E x = y from hFx] at h1
    have hcont : ContinuousAt (fun s => H.flow s x) 0 :=
      (H.isFlow.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    by_cases hx2 : x ∈ S₂
    · refine Or.inr ⟨x, hx2, rfl, by rw [← hE₂ x hxS hx2]; exact hFx, ?_⟩
      have h2 := H.isFlow.hasDerivAt_chart hf.mem_atlas (x := x) (t := 0)
        (by rw [H.isFlow.map_zero]; exact hx2.1)
      rw [H.isFlow.map_zero] at h2
      have h3 := (hasFDerivAt_shiftSaddle (f x)).comp_hasDerivAt_of_eq (0 : ℝ) h2
        (by rw [H.isFlow.map_zero])
      have hev : (fun s => E (H.flow s x)) =ᶠ[𝓝 0]
          shiftSaddle ∘ fun s => f (H.flow s x) := by
        filter_upwards [hcont.preimage_mem_nhds ((E.open_source.inter hS₂o).mem_nhds
          (show H.flow 0 x ∈ E.source ∩ S₂ by rw [H.isFlow.map_zero]; exact ⟨hxS, hx2⟩))] with s hs
        exact hE₂ _ hs.1 hs.2
      rw [h1.unique (h3.congr_of_eventuallyEq hev), chartVelocity, f.left_inv hx2.1]
      congr 1
      ext l
      rw [hf.differential_apply _ hx2.1 l]
      rfl
    · have hx1 : x ∈ S₁ := (hsrc hxS).resolve_right hx2
      refine Or.inl ⟨x, hx1, rfl, by rw [← hE₁ x hxS hx1]; exact hFx, ?_⟩
      have h2 := H.isFlow.hasDerivAt_chart he.mem_atlas (x := x) (t := 0)
        (by rw [H.isFlow.map_zero]; exact hx1.1)
      rw [H.isFlow.map_zero] at h2
      have h3 := ((hPc _ hx1.2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) h2 (by rw [H.isFlow.map_zero])
      have hev : (fun s => E (H.flow s x)) =ᶠ[𝓝 0] P ∘ fun s => e (H.flow s x) := by
        filter_upwards [hcont.preimage_mem_nhds ((E.open_source.inter hS₁o).mem_nhds
          (show H.flow 0 x ∈ E.source ∩ S₁ by rw [H.isFlow.map_zero]; exact ⟨hxS, hx1⟩))] with s hs
        exact hE₁ _ hs.1 hs.2
      rw [h1.unique (h3.congr_of_eventuallyEq hev), chartVelocity, e.left_inv hx1.1]
      congr 1
      ext l
      rw [he.differential_apply _ hx1.1 l, morseSign_eq_one_iff.2 (Nat.zero_le _), one_mul]
  have haxis₁ : ∀ {x}, x ∈ S₁ → perp (P (e x)) = 0 →
      perp (e x) = 0 ∧ P (e x) 0 = τ (e x 0) := by
    intro x hx hperp
    have h0 : perp (e x) = 0 := by
      by_contra h
      have := hinner _ hx.2 h
      simp [hperp] at this
    refine ⟨h0, ?_⟩
    have hz : e x = EuclideanSpace.single 0 (e x 0) := by
      simpa [h0, smul_single_one] using (smul_single_add_perp (e x)).symm
    conv_lhs => rw [hz]
    change interpolationMap g k B _ 0 = _
    rw [hS.interpolationMap_single_zero]
    simp [τ]
  refine ⟨{ chart := E, radius := η, mem_atlas := hEat, radius_pos := hη, tube_subset := htube
            symm_source := ?_, symm_saddle := ?_, inner_pos := ?_, velocity_neg := ?_
            tendsto_axis := ?_, tendsto_beyond := ?_, flow_end := ?_ }⟩
  · rw [← hEp, E.left_inv hpE]
  · rw [hNsymm hN4, show shiftSaddle (EuclideanSpace.single 0 (4 : ℝ) : Space) =
      EuclideanSpace.single 0 0 by simp [shiftSaddle], hc.symm_saddle_zero]
  · intro y hy hne0
    rcases hcases y hy with ⟨x, hx, -, hxy, hv⟩ | ⟨x, hx, -, hxy, hv⟩
    · rw [hv, ← hxy]
      refine hinner _ hx.2 fun h => hne0 ?_
      rw [← hxy, perp_interpolationMap, h]
      simp [hS.transversal_zero]
    · have h : perp (shiftLinear (rateMap 1 (f x))) = perp (f x) := by
        ext l
        fin_cases l <;> simp [shiftLinear, rateMap, perp, morseSign]
      rw [hv, ← hxy, h, perp_shiftSaddle, real_inner_self_eq_norm_sq]
      have : perp (f x) ≠ 0 := by rwa [← hxy, perp_shiftSaddle] at hne0
      positivity
  · intro y hy hperp hy0
    rcases hcases y hy with ⟨x, hx, -, hxy, hv⟩ | ⟨x, hx, -, hxy, hv⟩
    · obtain ⟨h0, ht⟩ := haxis₁ hx (by rw [hxy, hperp])
      rw [hxy] at ht
      have hz : e x 0 < 0 := by
        rcases hy0 with h | h
        · by_contra hge
          have hle : τ 0 ≤ τ (e x 0) := hmono.monotoneOn (by norm_num)
            ⟨hx.2.1.1.le, hx.2.1.2.le⟩ (not_lt.1 hge)
          have : τ 0 = 0 := by
            simp only [τ]
            rw [ramp_eq_zero hlt (by norm_num)]
            ring
          linarith
        · have hle : τ (e x 0) ≤ τ 2 := hmono.monotoneOn ⟨hx.2.1.1.le, hx.2.1.2.le⟩
            (by norm_num) hx.2.1.2.le
          have h2 := hτ (show (2 / 3 : ℝ) ≤ 2 by norm_num)
          exfalso; linarith
      have hray := ((hPc _ hx.2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const (e x)) (by simp)
      have hev : (fun s : ℝ => (P ∘ fun s : ℝ => id s • e x) s 0) =ᶠ[𝓝 1]
          fun s => s * e x 0 := by
        filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with s hs
        change interpolationMap g k B (s • e x) 0 = _
        rw [interpolationMap_eq_of_le (by simp; nlinarith [mem_Ioi.1 hs])]
        simp [perp_apply_zero]
      have h1 : HasDerivAt (fun s : ℝ => (P ∘ fun s : ℝ => id s • e x) s 0)
          (fderiv ℝ P (e x) ((1 : ℝ) • e x) 0) 1 :=
        (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 1 hray
      have h2 := h1.unique (((hasDerivAt_id (1 : ℝ)).mul_const (e x 0)).congr_of_eventuallyEq hev)
      rw [one_smul, one_mul] at h2
      rw [hv, h2]
      exact hz
    · rw [hv]
      have h0 : y 0 = 4 - f x 0 := by rw [← hxy]; simp
      have h1 : shiftLinear (rateMap 1 (f x)) 0 = f x 0 := by
        simp [shiftLinear, rateMap, perp, morseSign]
      rw [h1]
      rcases hy0 with h | h <;> linarith [hx.2.1.2]
  · intro y hy hperp hy4
    rcases hcases y hy with ⟨x, hx, hxy', -, -⟩ | ⟨x, hx, hxy', hxy, -⟩
    · rw [hxy', ← e.left_inv hx.1]
      refine hc.tendsto_source fun l => ?_
      by_cases hl : l = 0
      · rw [hl, abs_le]; constructor <;> linarith [hx.2.1.1, hx.2.1.2]
      · have h : e x l = perp (e x) l := by simp [perp, hl]
        rw [h]
        exact le_trans ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (perp (e x)) l))
          (by linarith [show ‖perp (e x)‖ < ρ from hx.2.2])
    · have h0 : y 0 = 4 - f x 0 := by rw [← hxy]; simp
      have hp0 : perp (f x) = 0 := by rw [← hxy, perp_shiftSaddle] at hperp; exact hperp
      have hz : f x = EuclideanSpace.single 0 (f x 0) := by
        simpa [hp0, smul_single_one] using (smul_single_add_perp (f x)).symm
      rw [hxy', ← f.left_inv hx.1, hz]
      exact hc.tendsto_pos (by linarith) (by linarith [hx.2.1.2])
  · intro y hy hperp hy4
    rcases hcases y hy with ⟨x, hx, -, hxy, -⟩ | ⟨x, hx, hxy', hxy, -⟩
    · obtain ⟨-, ht⟩ := haxis₁ hx (by rw [hxy, hperp])
      rw [hxy] at ht
      have hle : τ (e x 0) ≤ τ 2 := hmono.monotoneOn ⟨hx.2.1.1.le, hx.2.1.2.le⟩
        (by norm_num) hx.2.1.2.le
      have h2 := hτ (show (2 / 3 : ℝ) ≤ 2 by norm_num)
      linarith
    · have h0 : y 0 = 4 - f x 0 := by rw [← hxy]; simp
      have hp0 : perp (f x) = 0 := by rw [← hxy, perp_shiftSaddle] at hperp; exact hperp
      have hz : f x = EuclideanSpace.single 0 (f x 0) := by
        simpa [hp0, smul_single_one] using (smul_single_add_perp (f x)).symm
      rw [hxy', ← f.left_inv hx.1, hz]
      exact hc.tendsto_neg hne hp' hq hx'p hx'q (by linarith) (by linarith [hx.2.1.1])
  · intro y hy hy4 s hs hsη
    have hyN : y ∈ N := hNtube (abs_le.2 ⟨by linarith, by linarith [hy.1.2]⟩) hy.2
    set y' : Space := EuclideanSpace.single 0 (4 + (y 0 - 4) * exp (-s)) + exp s • perp y
    have hy'N : y' ∈ N := by
      refine hNtube ?_ ?_
      · rw [single_add_apply_zero, add_sub_cancel_left,
          abs_of_pos (mul_pos (by linarith) (exp_pos _))]
        exact hsη
      · rw [perp_single_add, norm_smul, Real.norm_of_nonneg (exp_pos s).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 hs)).trans hy.2
    have hbox : ∀ {w : Space}, w ∈ N → shiftSaddle w ∈ coordBox 4 := fun {w} hw l => by
      by_cases hl : l = 0
      · rw [hl, abs_le]; exact ⟨hw.1.1.1.le, hw.1.1.2.le⟩
      · rw [show shiftSaddle w l = perp (shiftSaddle w) l by simp [perp, hl]]
        exact (PiLp.norm_apply_le _ l).trans hw.1.2.le
    have hlin : linFlow 1 s (shiftSaddle y) = shiftSaddle y' := by
      rw [linFlow_one_eq, shiftSaddle_apply_zero, perp_shiftSaddle, shiftSaddle,
        single_add_apply_zero, perp_single_add]
      congr 2
      ring
    rw [hNsymm hyN, hNsymm hy'N, hf.flow_symm H.isFlow H.contMDiff_field hfbox (hbox hyN)
      (hlin ▸ hbox hy'N), hlin]

end Canon
