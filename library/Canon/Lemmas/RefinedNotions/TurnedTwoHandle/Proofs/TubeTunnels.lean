/-
Tunnels of a tube above a side of a based three-manifold.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LinkTunnels
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.FlowsOff
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SplittingCriterion
import Canon.Lemmas.Links5.Proofs.Cerf.GradientLike
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeFunction

/-!
# Tunnels above a side

If the closed tube of a knot lies above a side of a based three-manifold, for a Morse function which
falls from the edge of the tube, then the part above the side is the tube with tunnels, up to a
diffeomorphism which is the identity near the knot.  Upside down that part is below a cut of a flow
which has the tube as a sublevel.  All sources off the tube are cancelled below the cut, and the
branches into the saddles off the tube are the tunnels.

## Main results

* `RefinedNotions.exists_cancel_eqOn_neg`: cancellations below a cut and off a closed set.
* `RefinedNotions.exists_linearZeroFlow_eqOn`: the flow of a pseudo-gradient.
* `RefinedNotions.exists_tunnelCharts_of_isBelow`: the tunnels.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RefinedNotions

open Canon Bridge HandleCalculus FloerAnalysis.Link

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3}

open Canon.LinearZeroFlow Canon.MorseDynamics in
open Classical in
/-- A source and a saddle below a cut, joined to another source, can be cancelled without changing
the field above the cut and on a closed set which misses the saddle and the points coming from the
source. -/
theorem exists_cancel_eqOn_neg {H : LinearZeroFlow M} (hH : H.HasBranchesToExtrema)
    {p p' q x y : M.carrier} (hp : p ∈ H.zeros 0) (hp' : p' ∈ H.zeros 0) (hne : p ≠ p')
    (hq : q ∈ H.zeros 1) (hxp : Tendsto (fun t => H.flow t x) atBot (𝓝 p))
    (hxq : Tendsto (fun t => H.flow t x) atTop (𝓝 q))
    (hyp : Tendsto (fun t => H.flow t y) atBot (𝓝 p'))
    (hyq : Tendsto (fun t => H.flow t y) atTop (𝓝 q)) {k : M.carrier → ℝ}
    (hk : IsFlowCut H.field k) (hkp : k p < 0) (hkq : k q < 0) {C : Set M.carrier}
    (hC : IsClosed C) (hqC : q ∉ C) (hpC : ∀ z ∈ C, ¬Tendsto (fun t => H.flow t z) atBot (𝓝 p)) :
    ∃ H' : LinearZeroFlow M, H'.HasBranchesToExtrema ∧ EqOn H'.field H.field (C ∪ {z | 0 ≤ k z}) ∧
      H'.zeros 0 = (H.zeros 0).erase p ∧ H'.zeros 1 = (H.zeros 1).erase q ∧
      ∀ i, 2 ≤ i → H'.zeros i = H.zeros i := by
  obtain ⟨P⟩ := exists_cancellingChart hp hp' hne hq hxp hxq hyp hyq
  have hη := P.radius_pos
  set S := P.chart.target ∩ P.chart.symm ⁻¹' (C ∪ {z | 0 ≤ k z})ᶜ
  have hS : IsOpen S := P.chart.isOpen_inter_preimage_symm
    (hC.union (isClosed_le continuous_const hk.contMDiff.continuous)).isOpen_compl
  obtain ⟨ε, hε, hline⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_cthickening_subset_open
    (hS.preimage continuous_single_zero) fun u hu => by
      have hu' := P.single_mem_tube (u := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      refine ⟨P.tube_subset hu', ?_⟩
      rintro (h | h)
      · rcases hu.2.eq_or_lt with rfl | hlt
        · exact hqC (by simpa [P.symm_saddle] using h)
        · exact hpC _ h (P.tendsto_axis _ hu' (perp_single u) (by simpa using hlt))
      · exact h.not_gt (P.segment_neg hk hkp hkq hu)
  rw [show Icc (0 : ℝ) 4 = Metric.closedBall 2 2 by
    rw [Real.closedBall_eq_Icc]; norm_num, cthickening_closedBall hε.le zero_le_two,
    Real.closedBall_eq_Icc] at hline
  obtain ⟨r, hrS, hr, hrε⟩ := ((exists_tube_subset hS fun u (hu : u ∈ Icc (-ε) (4 + ε)) =>
    hline ⟨by linarith [hu.1], by linarith [hu.2]⟩).and (eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (Iic_mem_nhds (lt_min hη hε))))).exists
  rw [mem_Ioi] at hr
  set P' := P.thin hr (hrε.trans (min_le_left _ _))
  obtain ⟨H', hH', heq, h0, h1, h2⟩ := P'.exists_cancel hp hq hp' hne hH
  exact ⟨H', hH', fun z hz => heq fun ⟨y, hy, hyz⟩ =>
    (hrS y ⟨by linarith [hy.1.1, show P'.radius = r from rfl, min_le_right P.radius ε],
      by linarith [hy.1.2, show P'.radius = r from rfl, min_le_right P.radius ε]⟩ hy.2).2
      (hyz ▸ hz), h0, h1, h2⟩

variable {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K}

open Canon.LinearZeroFlow in
/-- A flow with the tube of a knot as a sublevel and another cut becomes one with one source without
changing the field on the tube, and keeps both. -/
theorem exists_one_source_isLinkTubeCut [ConnectedSpace M.carrier] {H : LinearZeroFlow M}
    (hH : H.HasBranchesToExtrema) {h k : M.carrier → ℝ} (hT : IsLinkTubeCut H T h)
    (hk : H.IsCutBy k) :
    ∃ H' : LinearZeroFlow M, H'.HasBranchesToExtrema ∧ IsLinkTubeCut H' T h ∧ H'.IsCutBy k ∧
      EqOn H'.field H.field T.closedTube ∧ H'.zeros 0 = {compZero T 0 0} := by
  classical
  have hstep : CancelKeeps fun H₁ : LinearZeroFlow M =>
      IsLinkTubeCut H₁ T h ∧ H₁.IsCutBy k ∧ EqOn H₁.field H.field T.closedTube := by
    intro H₁ p p' q x y hH₁ hP hp hp' hne hq hxp hxq hyp hyq
    obtain ⟨hT₁, hk₁, he⟩ := hP
    wlog hpa : p ≠ compZero T 0 0 generalizing p p' x y
    · push Not at hpa
      exact this hp' hp hne.symm hyp hyq hxp hxq fun e => hne (hpa.trans e.symm)
    have hnot : ∀ z, h z ≤ 0 → ¬Tendsto (fun t => H₁.flow t z) atBot (𝓝 p) := fun z hz hlim => by
      obtain ⟨i, e | e⟩ := hT₁.eq_or_eq 0 p hp
        ((le_zero_of_tendsto_atBot hT₁.cut H₁.isFlow hz hlim).lt_of_ne
          (hT₁.cut.ne_zero_of_field_eq_zero (LinearZeroFlow.field_eq_zero hp)))
      · exact hpa (Subsingleton.elim i 0 ▸ e)
      · exact ne_of_mem_zeros_zero_of_mem_zeros_one hp (hT₁.saddle_mem i) e
    have hhq : 0 < h q := by
      refine lt_of_le_of_ne (not_lt.1 fun hneg => hnot x ?_ hxp)
        (hT₁.cut.ne_zero_of_field_eq_zero (LinearZeroFlow.field_eq_zero hq)).symm
      simpa [H₁.isFlow.map_zero] using (neg_of_tendsto_atTop hT₁.cut H₁.isFlow hneg hxq 0).le
    have hqK : q ∉ T.closedTube := by rw [hT₁.sublevel]; exact not_le.2 hhq
    obtain ⟨H', hH', hout, h0, h1, h2⟩ := exists_cancel_eqOn_neg hH₁ hp hp' hne hq hxp hxq hyp hyq
      hk₁.cut ((hk₁.neg_iff 0 p hp).2 zero_le_one) ((hk₁.neg_iff 1 q hq).2 le_rfl)
      T.isCompact_closedTube.isClosed hqK fun z hz => hnot z (by rwa [hT₁.sublevel] at hz)
    have hzeros : ∀ i, ∀ z ∈ H'.zeros i, z ∈ H₁.zeros i := fun i z hz => by
      rcases i with _ | _ | i
      · rw [h0] at hz; exact Finset.mem_of_mem_erase hz
      · rw [h1] at hz; exact Finset.mem_of_mem_erase hz
      · rwa [h2 _ (by omega)] at hz
    refine ⟨H', hH', ⟨⟨⟨hT₁.cut.contMDiff, fun z hz => ?_⟩, hT₁.sublevel, fun i => ?_, fun i => ?_,
      fun a z hz => hT₁.eq_or_eq a z (hzeros a z hz)⟩, ⟨⟨hk₁.cut.contMDiff, fun z hz => ?_⟩,
      fun i z hz => hk₁.neg_iff i z (hzeros i z hz)⟩, fun z hz => (hout (.inl hz)).trans (he hz)⟩,
      by rw [h0, Finset.card_erase_add_one hp], by rw [h1, Finset.card_erase_add_one hq],
      by rw [h2 2 le_rfl], by rw [h2 3 (by omega)]⟩
    · rw [hout (.inl (by rw [hT₁.sublevel]; exact hz.le))]
      exact hT₁.cut.pos z hz
    · rw [h0]
      exact Finset.mem_erase.2 ⟨fun e => hpa (Subsingleton.elim i 0 ▸ e.symm), hT₁.source_mem i⟩
    · rw [h1]
      exact Finset.mem_erase.2 ⟨fun e => hqK (e ▸ compZero_mem_closedTube T i 1), hT₁.saddle_mem i⟩
    · rw [hout (.inr hz.ge)]
      exact hk₁.cut.pos z hz
  obtain ⟨H', hH', ⟨hT', hk', he⟩, h1, -⟩ := LinearZeroFlow.exists_one_source hstep H hH
    ⟨hT, hk, fun _ _ => rfl⟩
  refine ⟨H', hH', hT', hk', he, ?_⟩
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
  have := hT'.source_mem 0
  rw [hp, Finset.mem_singleton] at this
  rw [hp, this]

/-- A pseudo-gradient of a Morse function is changed off a closed set without critical points to the
field of a flow with branches to extrema, whose zeros are the critical points of the function. -/
theorem exists_linearZeroFlow_eqOn {f : M.carrier → ℝ} {Y : M.carrier → E3}
    (hf : IsMorseFunction (𝓡 3) f) (hY : IsPseudoGradient f Y) {L : Set M.carrier}
    (hL : IsClosed L) (hLc : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∉ L) :
    ∃ H : LinearZeroFlow M, H.HasBranchesToExtrema ∧ EqOn H.field Y L ∧
      (∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i, p ∈ H.zeros i) ∧
      ∀ i, ∀ p ∈ H.zeros i, IsCriticalPoint (𝓡 3) f p ∧ (IsLowCritical f p ↔ i ≤ 1) ∧
        ∀ j, HasMorseIndex 3 f p j → j = i := by
  obtain ⟨i, e, he, hdis, hdisL⟩ := hf.exists_normalCharts hL hLc
  choose C hCn hCc hCs using fun q : {p // IsCriticalPoint (𝓡 3) f p} =>
    exists_mem_nhds_isClosed_subset ((e q).open_source.mem_nhds (he q).2.1.mem_source)
  obtain ⟨Z, hZ, hZL, hZe⟩ := hY.exists_isLinearChart hf (fun q => (he q).2.1) hdis hCc hCs
    (fun q => mem_interior_iff_mem_nhds.2 (hCn q)) hdisL
  have hlin : ∀ p (hp : IsCriticalPoint (𝓡 3) f p), IsLinearZero Z p (i ⟨p, hp⟩) := fun p hp =>
    ⟨(he ⟨p, hp⟩).1, _, (hZe ⟨p, hp⟩).mem_atlas, (hZe ⟨p, hp⟩).mem_source,
      (hZe ⟨p, hp⟩).map_center, (hZe ⟨p, hp⟩).differential_apply⟩
  obtain ⟨g, hg, hgZ, hgc⟩ := Links5.Cerf.exists_isGradientLike hf hZ fun p hp =>
    ⟨_, hlin p (hZ.eq_zero_iff.1 hp)⟩
  have hgM : IsMorseFunction (𝓡 3) g := ⟨hg, fun p hp => by
    obtain ⟨j, φ, hφ, -⟩ := hgZ.2.2 p hp
    exact hφ.isNondegenerateCriticalPoint (hg.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))⟩
  have hcrit : ∀ p, IsCriticalPoint (𝓡 3) g p ↔ IsCriticalPoint (𝓡 3) f p := fun p =>
    (hgc p).trans hZ.eq_zero_iff
  obtain ⟨Y', φ, hY', hφ, hYL, hYc, hB⟩ := hgZ.exists_branches_to_extrema hgM hL fun p hp =>
    have key : ∀ i, ¬IsLinearZero Z p i := fun i hi => hLc p (hZ.eq_zero_iff.1 hi.field_eq_zero) hp
    ⟨key 1, key 2⟩
  refine ⟨hY'.linearZeroFlow hgM hφ, hB, fun x hx => (hYL hx).trans (hZL hx), fun p hp =>
    ⟨_, (hY'.mem_linearZeroFlow_zeros hgM hφ).2 ((hlin p hp).congr (hYc p ((hcrit p).2 hp)))⟩,
    fun j p hp => ?_⟩
  have h1 := (hY'.mem_linearZeroFlow_zeros hgM hφ).1 hp
  have h2 := (hcrit p).1 (hY'.isCriticalPoint_of_field_eq_zero h1.field_eq_zero)
  obtain rfl := h1.unique ((hlin p h2).congr (hYc p ((hcrit p).2 h2)))
  obtain ⟨h3, -, A, hA⟩ := he ⟨p, h2⟩
  refine ⟨h2, isLowCritical_iff_le_one h2 h3 hA, fun j ⟨hj, ψ, hψ⟩ => ?_⟩
  obtain ⟨B, hB⟩ := hψ.exists_chartHessian_eq
  have hAB : ∀ v, morseForm (i ⟨p, h2⟩) (A v) = morseForm j (B v) := fun v => by
    have h := (hA v).symm.trans (hB v v)
    simp only [morseForm, Fin.sum_univ_three] at h ⊢
    linear_combination h / 2
  exact le_antisymm
    (index_le_of_morseForm (A := (B.symm.trans A : E3 →L[ℝ] E3)) (B.symm.trans A).injective
      (fun v => (hAB _).trans (congrArg _ (B.apply_symm_apply v))) hj h3)
    (index_le_of_morseForm (A := (A.symm.trans B : E3 →L[ℝ] E3)) (A.symm.trans B).injective
      (fun v => (hAB _).symm.trans (congrArg _ (A.apply_symm_apply v))) h3 hj)


section Side

open FloerAnalysis FloerAnalysis.Surgery GaugeAnalysis.KnotExterior FurtherTheory.FloerNaturality
  FurtherProofs.ContactClass FurtherProofs.FloerNaturality Manifold3 Manifold3.TunnelFilling

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {f : X.carrier → ℝ}

/-- The part above a side with the closed tube in it is the lower side of a cut of a flow which has
the tube as a sublevel. -/
theorem exists_isLinkTubeCut_of_isBelow
    (hf : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hw : X.basepoint ∉ T.closedTube) {U : BasedSide X} (hU : U.IsBelow f T.closedTube) :
    ∃ (H : LinearZeroFlow X.toClosed) (k : X.carrier → ℝ), H.HasBranchesToExtrema ∧
      IsLinkTubeCut H T (levelFn T) ∧ IsFlowCut H.field (fun x => levelFn T x + 1 / 4) ∧
      H.IsCutBy k ∧ {x | k x < 0} = (closure U.carrier)ᶜ := by
  classical
  obtain ⟨g, hg, hgf, ⟨Z, k, hs, hkU⟩, hdis⟩ := hU
  obtain ⟨q, hq, hq0, hqT, hψ⟩ := exists_tubeFunction_axis T
  have hl := contMDiff_levelFn T
  have hmem : ∀ x, x ∈ T.closedTube ↔ levelFn T x ≤ 0 := mem_closedTube_iff_levelFn
  set G : X.carrier → ℝ := {x | levelFn T x ≤ 0}.piecewise q fun x => -g x
  have hGq : ∀ x, levelFn T x ≤ 0 → G =ᶠ[𝓝 x] q := fun x hx => by
    rcases hx.lt_or_eq with hx | hx
    · exact (hl.continuous.continuousAt.eventually_lt_const hx).mono fun y hy =>
        piecewise_eq_of_mem _ _ _ (le_of_lt hy)
    · filter_upwards [hq0 x (by rw [hx]; norm_num), hf x hx, hgf x ((hmem x).2 hx.le)]
        with y h1 h2 h3
      by_cases hy : y ∈ {x | levelFn T x ≤ 0}
      · exact piecewise_eq_of_mem _ _ _ hy
      · exact (piecewise_eq_of_notMem _ _ _ hy).trans (by rw [h1, h3, h2]; ring)
  have hGg : ∀ x, 0 < levelFn T x → G =ᶠ[𝓝 x] fun x => -g x := fun x hx =>
    (hl.continuous.continuousAt.eventually_const_lt hx).mono fun y hy =>
      piecewise_eq_of_notMem _ _ _ (not_le.2 hy)
  -- the critical points in the tube
  have haxis : ∀ i : ℕ, levelFn T (tubeParam T (axisPoint (i * Real.pi))) = -1 := fun i => by
    refine (levelFn_apply T (tubeCoords (axisPoint (i * Real.pi))).1 (tubeCoords _).2).trans ?_
    rw [norm_sq_tubeCoords, profile_of_le] <;> simp [radialSq, axisPoint_apply]
  have hchart : ∀ i : ℕ, i ≤ 1 → HasMorseIndex 3 G (tubeParam T (axisPoint (i * Real.pi))) i :=
    fun i hi => by
      obtain ⟨ψ, hψ⟩ := hψ i hi
      exact ⟨by omega, _, hψ.restr (isOpen_lt hl.continuous continuous_const)
        (show levelFn T _ < 0 by rw [haxis]; norm_num) fun x hx =>
          piecewise_eq_of_mem _ _ _ (show levelFn T x ≤ 0 from le_of_lt hx)⟩
  have hT : ∀ p, levelFn T p ≤ 0 → IsCriticalPoint (𝓡 3) G p →
      ∃ i : ℕ, i ≤ 1 ∧ p = tubeParam T (axisPoint (i * Real.pi)) := fun p hp hc =>
    (hqT p hp).2 ((isCriticalPoint_iff_of_eventuallyEq (hGq p hp)).1 hc)
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := fun x => by
    rcases le_or_gt (levelFn T x) 0 with h | h
    · exact hq.contMDiffAt.congr_of_eventuallyEq (hGq x h)
    · exact hg.neg.1.contMDiffAt.congr_of_eventuallyEq (hGg x h)
  have hG : IsMorseFunction (𝓡 3) G := ⟨hGs, fun p hp => by
    rcases le_or_gt (levelFn T p) 0 with h | h
    · obtain ⟨i, hi, rfl⟩ := hT p h hp
      obtain ⟨-, ψ, hψ⟩ := hchart i hi
      exact hψ.isNondegenerateCriticalPoint (hGs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
    · exact (hg.neg.2 p ((isCriticalPoint_iff_of_eventuallyEq (hGg p h)).1
        hp)).congr_of_eventuallyEq (hGg p h)⟩
  -- the part above the side is a lower side of the function
  have hkT : ∀ x, levelFn T x ≤ 0 → 0 < k x := fun x hx => by
    have h1 := hdis x ((hmem x).2 hx) fun h => hw (h ▸ (hmem x).2 hx)
    rw [← hkU, ← mem_compl_iff, compl_closure_of_isSplitting hs] at h1
    exact neg_lt_zero.1 h1
  have hs' := isSplitting_neg hg hs
  obtain ⟨Y, k₁, hs₁, hk₁⟩ : IsSplittingSet G {x | -k x < 0} := by
    refine isSplittingSet_of_forall hG hs'.cut.contMDiff (fun x hx => ?_) fun p hp => ?_
    · have h1 := hGg x (not_le.1 fun h => (hkT x h).ne' (neg_eq_zero.1 hx))
      rw [differential, h1.mfderiv_eq]
      exact HandleCalculus.IsSplitting.exists_rise hs' hx
    · rcases le_or_gt (levelFn T p) 0 with h | h
      · obtain ⟨i, hi, rfl⟩ := hT p h hp
        obtain ⟨-, ψ, hψ⟩ := hchart i hi
        exact iff_of_true (neg_lt_zero.2 (hkT _ h)) ((hψ.isLowCritical_iff
          (hGs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).2 hi)
      · rw [isLowCritical_iff_of_eventuallyEq (hGg p h)]
        exact hs'.neg_iff p ((isCriticalPoint_iff_of_eventuallyEq (hGg p h)).1 hp)
  -- the flow
  have hlc := hl.continuous
  set L : Set X.carrier := {x | k₁ x = 0} ∪ {x | levelFn T x = 0 ∨ levelFn T x = -1 / 4}
  have hL : ∀ p, IsCriticalPoint (𝓡 3) G p → p ∉ L := fun p hp h => by
    rcases h with h | h
    · exact hs₁.cut.ne_zero_of_field_eq_zero (hs₁.pseudoGradient.eq_zero p hp) h
    · obtain ⟨i, -, rfl⟩ := hT p (by rcases h with h | h <;> rw [h]; norm_num) hp
      simp only [mem_ofPred_eq, haxis] at h
      norm_num at h
  obtain ⟨H, hH, hHY, hex, hall⟩ := exists_linearZeroFlow_eqOn (M := X.toClosed) hG
    hs₁.pseudoGradient ((isClosed_eq hs₁.cut.contMDiff.continuous continuous_const).union
      ((isClosed_eq hlc continuous_const).union (isClosed_eq hlc continuous_const))) hL
  have hcut : ∀ x, levelFn T x = 0 ∨ levelFn T x = -1 / 4 →
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (levelFn T) x (H.field x) := fun x hx => by
    have h1 : G =ᶠ[𝓝 x] fun y => -1 + levelFn T y :=
      ((hGq x (by rcases hx with h | h <;> rw [h]; norm_num)).trans
        (hq0 x (by rcases hx with h | h <;> rw [h] <;> norm_num))).trans
          (.of_forall fun y => by ring)
    rw [hHY (.inr hx), ← (isCritical_congr_const_add hl h1).1]
    exact hs₁.pseudoGradient.pos x fun h => hL x h (.inr hx)
  have hzero : ∀ i : ℕ, i ≤ 1 → tubeParam T (axisPoint (i * Real.pi)) ∈ H.zeros i := fun i hi => by
    obtain ⟨-, ψ, hψ⟩ := hchart i hi
    obtain ⟨j, hj⟩ := hex _ ((hψ.isLowCritical_iff
      (hGs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).2 hi).1
    exact (hall j _ hj).2.2 i (hchart i hi) ▸ hj
  refine ⟨H, k₁, hH, ⟨⟨hl, fun x hx => hcut x (.inl hx)⟩, Set.ext hmem, fun i => ?_, fun i => ?_,
    fun a p hp hneg => ?_⟩, ⟨hl.add contMDiff_const, fun x hx => ?_⟩, ⟨⟨hs₁.cut.contMDiff,
    fun x hx => ?_⟩, fun i p hp => (hs₁.neg_iff p (hall i p hp).1).trans (hall i p hp).2.1⟩, ?_⟩
  · exact Subsingleton.elim 0 i ▸ hzero 0 zero_le_one
  · exact Subsingleton.elim 0 i ▸ hzero 1 le_rfl
  · obtain ⟨i, hi, rfl⟩ := hT p hneg.le (hall a p hp).1
    interval_cases i
    exacts [⟨0, .inl rfl⟩, ⟨0, .inr rfl⟩]
  · rw [(isCritical_congr_const_add hl (c := 1 / 4) (.of_forall fun y => by ring)).1]
    exact hcut x (.inr (by linarith))
  · rw [hHY (.inl hx)]
    exact hs₁.cut.pos x hx
  · rw [hk₁, ← hkU, compl_closure_of_isSplitting hs]

/-- **Tunnels above a side.** The part above a side with the closed tube in it is the tube with
tunnels, which miss a meridian and a parallel, up to a diffeomorphism at rest near the knot. -/
theorem exists_tunnelCharts_of_isBelow
    (hf : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hw : X.basepoint ∉ T.closedTube) {U : BasedSide X} (hU : U.IsBelow f T.closedTube) :
    ∃ (t : ℕ) (φ : Fin t → E3 → X.carrier) (a θ : ℝ) (Φ : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier),
      IsTunnelCharts T.closedTube φ ∧ IsSmoothHandlebody (t + 1) (tunnelExterior T φ) ∧
      (∀ j, Disjoint (range fun u : Circle => T 0 (a, (u : ℂ))) (range (φ j))) ∧
      (∀ j, Disjoint (range fun s : ℝ => T 0 (s, (Circle.exp θ : ℂ))) (range (φ j))) ∧
      Φ '' tunnelBody T φ = U.carrierᶜ ∧ ∀ x, levelFn T x ≤ -1 / 4 → Φ x = x := by
  have : ConnectedSpace X.toClosed.carrier := X.connectedSpace
  obtain ⟨H₀, k, hH₀, hT₀, hl₀, hk₀, hkU⟩ := exists_isLinkTubeCut_of_isBelow hf hw hU
  obtain ⟨H, hH, hT, hk, he, hsrc⟩ := exists_one_source_isLinkTubeCut hH₀ hT₀ hk₀
  obtain ⟨t, φ, a, θ, δ, P, k', hφ, hδ, -, -, -, -, hZφ, hcut, hNk, h1⟩ :=
    exists_isCutBy_linkBody hH hT (by rw [hsrc]; simp)
  have hTU : ∀ x ∈ T.closedTube, k x < 0 := fun x hx => by
    obtain ⟨_, _, _, _, h⟩ := hU
    exact hkU.superset fun hx' => h x hx (fun e => hw (e ▸ hx)) hx'
  have hl : IsFlowCut H.field fun x => levelFn T x + 1 / 4 := ⟨hl₀.contMDiff, fun x hx => by
    rw [he ((mem_closedTube_iff_levelFn x).2 (by linarith))]
    exact hl₀.pos x hx⟩
  have hlc := (contMDiff_levelFn T).continuous
  have hneg : ∀ x, levelFn T x < 0 → k' x < 0 := fun x hx => by
    by_contra h
    have hc : Tendsto (fun s => levelFn T (H.flow s x)) (𝓝[>] 0) (𝓝 (levelFn T x)) :=
      ((hlc.comp (H.isFlow.continuous.comp (continuous_id.prodMk continuous_const))).tendsto' 0 _
        (congrArg (levelFn T) (H.isFlow.map_zero x))).mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((hc.eventually (gt_mem_nhds hx)).and self_mem_nhdsWithin).exists
    exact (hcut.cut.pos_of_lt H.isFlow (s := 0) (by rw [H.isFlow.map_zero]; exact not_lt.1 h)
      hs0).not_ge (hNk.subset (.inl ((mem_closedTube_iff_levelFn _).2 hs.le)))
  obtain ⟨Ψ, hΨ, hfix⟩ := (isFlowMovableOff_of_isFlowCut H.contMDiff_field H.isFlow
    H.exists_tendsto_atBot H.exists_tendsto_atTop hk.cut hcut.cut (fun p hp => by
      obtain ⟨i, hi⟩ := H.exists_mem_zeros p hp
      exact (hk.neg_iff i p hi).trans (hcut.neg_iff i p hi).symm)
    (N := {x | levelFn T x ≤ -1 / 4}) (isClosed_le hlc continuous_const)
    (fun x hx s hs => by
      rcases hs.lt_or_eq with hs | rfl
      · by_contra h
        have h1 := hl.pos_of_lt H.isFlow (x := x) (s := s) (t := 0)
          (by linarith [show -1 / 4 < levelFn T (H.flow s x) from not_le.1 h]) hs
        rw [H.isFlow.map_zero] at h1
        linarith [show levelFn T x ≤ -1 / 4 from hx]
      · rwa [H.isFlow.map_zero])
    (fun x hx => hTU x ((mem_closedTube_iff_levelFn x).2 (hx.trans (by norm_num))))
    fun x hx => hneg x (hx.trans_lt (by norm_num))).exists_diffeomorph
  refine ⟨t, φ, a 0, θ 0, Ψ.symm, hφ, ?_, fun j => ?_, fun j => ?_, ?_, fun x hx => ?_⟩
  · have h2 : tunnelExterior T φ = {x | 0 ≤ k' x} := by
      have h3 : (tunnelBody T φ)ᶜ = {x | -k' x < 0} := by
        rw [show tunnelBody T φ = {x | k' x ≤ 0} from hNk]
        exact Set.ext fun x => by simp
      rw [tunnelExterior, h3]
      refine subset_antisymm (closure_minimal (fun x (hx : -k' x < 0) => (neg_lt_zero.1 hx).le)
        (isClosed_le continuous_const hcut.cut.contMDiff.continuous)) fun x hx =>
          mem_closure_of_cut hcut.cut.opposite H.isFlow.reverse (neg_nonpos.2 hx)
    rw [h2]
    refine isSmoothHandlebody_compl_of_isCutBy hcut hH ?_
    rw [LinearZeroFlow.genus, h1, hsrc]
    simp
  · refine (hZφ j).mono_left ?_
    rintro _ ⟨u, rfl⟩
    exact mem_iUnion.2 ⟨0, _, .inl ⟨⟨by simp [hδ.le], by simp [hδ.le]⟩,
      mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)⟩, rfl⟩
  · refine (hZφ j).mono_left ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb, hs⟩ := (show Periodic (fun b : ℝ => T 0 (b, (Circle.exp (θ 0) : ℂ)))
      (2 * Real.pi) from fun b => T.periodic 0 b _).exists_mem_Ico₀ Real.two_pi_pos s
    exact mem_iUnion.2 ⟨0, (b, _), .inr ⟨Ico_subset_Icc_self hb, rfl⟩, hs.symm⟩
  · have h2 : closure {x | k' x < 0} = tunnelBody T φ := by
      rw [show tunnelBody T φ = {x | k' x ≤ 0} from hNk]
      exact subset_antisymm (closure_minimal (fun x (hx : k' x < 0) => hx.le)
        (isClosed_le hcut.cut.contMDiff.continuous continuous_const)) fun x hx =>
          mem_closure_of_cut hcut.cut H.isFlow hx
    rw [← h2, show Ψ.symm '' closure {x | k' x < 0} = closure (Ψ.symm '' {x | k' x < 0}) from
      Ψ.symm.toHomeomorph.image_closure _, ← hΨ, ← image_comp,
      show ⇑Ψ.symm ∘ ⇑Ψ = id from funext Ψ.symm_apply_apply, image_id, hkU, ← compl_inj_iff,
      compl_closure_compl_closure, compl_compl]
  · exact Ψ.toEquiv.symm_apply_eq.2 (hfix x hx).symm

end Side

end RefinedNotions

end
