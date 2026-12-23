import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CancelIteration

/-!
# Flows which carry a knot

A flow with linear zeros carries a closed curve when the points `1` and `-1` of the curve are a
source and a sink and the two arcs between them are orbits from the first to the second.
Cancellations of sources against saddles of index one can be made away from such a curve, so a
flow with one source and one sink carrying it is obtained from any flow which carries it.

## Main definitions

* `LinearZeroFlow.CarriesKnot H K`: the flow carries the curve.

## Main results

* `LinearZeroFlow.CarriesKnot.notMem_lowGraph`, `notMem_highGraph`: the curve meets the two
  graphs at its source and its sink only;
* `LinearZeroFlow.CarriesKnot.range_flow_eq`: each arc is one orbit;
* `exists_heegaardFlow_carriesKnot_of_linearZeroFlow`: down to one source and one sink.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics

namespace LinearZeroFlow

/-- The flow has a source at `K 1` and a sink at `K (-1)`, and every other point of the curve `K`
moves along the curve from the first to the second. -/
structure CarriesKnot {M : ClosedOrientedManifold 3} (H : LinearZeroFlow M)
    (K : Circle → M.carrier) : Prop where
  continuous : Continuous K
  injective : Function.Injective K
  source_mem : K 1 ∈ H.zeros 0
  sink_mem : K (-1) ∈ H.zeros 3
  flow_mem : ∀ t z, H.flow t (K z) ∈ range K
  tendsto_atBot : ∀ z, z ≠ -1 → Tendsto (fun t => H.flow t (K z)) atBot (𝓝 (K 1))
  tendsto_atTop : ∀ z, z ≠ 1 → Tendsto (fun t => H.flow t (K z)) atTop (𝓝 (K (-1)))

namespace CarriesKnot

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {K : Circle → M.carrier}

/-- A curve carried by a flow is closed. -/
theorem isClosed_range (h : H.CarriesKnot K) : IsClosed (range K) :=
  (isCompact_range h.continuous).isClosed

/-- The source of the curve is not its sink. -/
theorem source_ne_sink (h : H.CarriesKnot K) : K 1 ≠ K (-1) := fun e =>
  notMem_zeros_of_le_one zero_le_one (show 2 ≤ 3 by omega) h.source_mem (e ▸ h.sink_mem)

/-- A zero on the curve is its source or its sink. -/
theorem eq_or_eq_of_mem_zeros (h : H.CarriesKnot K) {z : Circle} {i : ℕ}
    (hz : K z ∈ H.zeros i) : z = 1 ∨ z = -1 := by
  by_contra! hne
  exact h.source_ne_sink
    ((tendsto_nhds_unique (h.tendsto_atBot z hne.2) (tendsto_atBot_self hz)).trans
    (tendsto_nhds_unique (h.tendsto_atTop z hne.1) (tendsto_atTop_self hz)).symm)

/-- Off its source the curve misses the lower graph. -/
theorem notMem_lowGraph (h : H.CarriesKnot K) {z : Circle} (hz : z ≠ 1) :
    K z ∉ H.lowGraph := by
  have hlim := h.tendsto_atTop z hz
  rintro (h0 | ⟨q, hq, hq'⟩)
  · exact notMem_zeros_of_le_one zero_le_one (show 2 ≤ 3 by omega) h0
      (tendsto_nhds_unique hlim (tendsto_atTop_self h0) ▸ h.sink_mem)
  · exact notMem_zeros_of_le_one le_rfl (show 2 ≤ 3 by omega) hq
      (tendsto_nhds_unique hlim hq' ▸ h.sink_mem)

/-- Run backwards, the flow carries the curve with its two ends exchanged. -/
theorem reverse (h : H.CarriesKnot K) : H.reverse.CarriesKnot fun z => K (-z) where
  continuous := h.continuous.comp continuous_neg
  injective := h.injective.comp neg_injective
  source_mem := by rw [H.reverse_zeros (by omega)]; exact h.sink_mem
  sink_mem := by
    rw [H.reverse_zeros le_rfl, neg_neg]
    exact h.source_mem
  flow_mem t z := by
    obtain ⟨w, hw⟩ := h.flow_mem (-t) (-z)
    exact ⟨-w, by simpa [reverse_flow] using hw⟩
  tendsto_atBot z hz := H.tendsto_reverse_atBot_iff.2 <| h.tendsto_atTop (-z) fun e => hz <| by
    rw [← e, neg_neg]
  tendsto_atTop z hz := by
    rw [neg_neg]
    exact H.tendsto_reverse_atTop_iff.2 <| h.tendsto_atBot (-z) fun e => hz (neg_injective e)

/-- Off its sink the curve misses the upper graph. -/
theorem notMem_highGraph (h : H.CarriesKnot K) {z : Circle} (hz : z ≠ -1) :
    K z ∉ H.highGraph := by
  have := h.reverse.notMem_lowGraph (z := -z) fun e => hz (by rw [← e, neg_neg])
  rwa [H.lowGraph_reverse, neg_neg] at this

/-- An arc of the curve between its source and its sink is one orbit. -/
theorem range_flow_eq (h : H.CarriesKnot K) {z : Circle} (hz : 0 < (z : ℂ).im) :
    (range fun t => H.flow t (K z)) = K '' {w | 0 < (w : ℂ).im} := by
  have hne1 : z ≠ 1 := fun e => by simp [e] at hz
  have hne2 : z ≠ -1 := fun e => by simp [e] at hz
  have hemb := (h.continuous.isClosedEmbedding h.injective).isEmbedding
  choose γ hγ using fun t => h.flow_mem t z
  have hγc : Continuous γ := hemb.continuous_iff.2 <| by
    rw [show K ∘ γ = fun t => H.flow t (K z) from funext hγ]
    exact H.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
  have hγ0 : γ 0 = z := h.injective ((hγ 0).trans (H.isFlow.map_zero _))
  have hfix : ∀ {t}, γ t = 1 ∨ γ t = -1 → False := fun {t} ht => by
    have key : ∀ {w : Circle} {i}, K w ∈ H.zeros i → γ t = w → z = w := fun {w i} hw e =>
      h.injective <| by
        have := congrArg (H.flow (-t)) ((hγ t).symm.trans (congrArg K e))
        rwa [H.isFlow.neg_apply, H.flow_zero_eq hw] at this
    rcases ht with e | e
    exacts [hne1 (key h.source_mem e), hne2 (key h.sink_mem e)]
  have him : ∀ t, (γ t : ℂ).im ≠ 0 := fun t h0 => by
    have hsq : (γ t : ℂ).re * (γ t : ℂ).re = 1 := by
      have := Circle.normSq_coe (γ t)
      rw [Complex.normSq_apply, h0] at this
      simpa using this
    refine hfix (t := t) ?_
    rcases mul_self_eq_one_iff.1 hsq with e | e
    · exact Or.inl (Circle.ext (Complex.ext (by simp [e]) (by simp [h0])))
    · exact Or.inr (Circle.ext (Complex.ext (by simp [e]) (by simp [h0])))
  have himc : Continuous fun t => (γ t : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp hγc)
  have hpos : ∀ t, 0 < (γ t : ℂ).im := by
    intro t
    by_contra! hle
    obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ 0)
      himc.continuousOn ⟨hle, by rw [hγ0]; exact hz.le⟩
    exact him s hs
  have hrec : Continuous fun t => (γ t : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp hγc)
  have hlim : ∀ {w : Circle} {l : Filter ℝ}, Tendsto (fun t => H.flow t (K z)) l (𝓝 (K w)) →
      Tendsto (fun t => (γ t : ℂ).re) l (𝓝 (w : ℂ).re) := fun {w l} hl =>
    ((Complex.continuous_re.comp continuous_subtype_val).tendsto w).comp
      (hemb.isInducing.tendsto_nhds_iff.2 (hl.congr fun t => (hγ t).symm))
  have hbot := hlim (h.tendsto_atBot z hne2)
  have htop := hlim (h.tendsto_atTop z hne1)
  simp only [Circle.coe_one, Complex.one_re] at hbot
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨γ t, hpos t, hγ t⟩
  · rintro ⟨w, hw, rfl⟩
    have hw2 : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    have hw0 : 0 < (w : ℂ).im := hw
    have hwre : (w : ℂ).re ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨t₁, ht₁⟩ := (hbot.eventually (lt_mem_nhds hwre.2)).exists
    obtain ⟨t₂, ht₂⟩ := (htop.eventually (gt_mem_nhds (show ((-1 : Circle) : ℂ).re < (w : ℂ).re
      by simpa using hwre.1))).exists
    obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ t₂) (mem_univ t₁)
      hrec.continuousOn ⟨ht₂.le, ht₁.le⟩
    refine ⟨t, (hγ t).symm.trans (congrArg K (Circle.ext (Complex.ext ht ?_)))⟩
    have ht' : (γ t : ℂ).re * (γ t : ℂ).re + (γ t : ℂ).im * (γ t : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    rw [show (γ t : ℂ).re = (w : ℂ).re from ht] at ht'
    rcases mul_self_eq_mul_self_iff.1 (show (γ t : ℂ).im * (γ t : ℂ).im = (w : ℂ).im * (w : ℂ).im by
      linarith) with e | e
    · exact e
    · linarith [hpos t]

end CarriesKnot

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {p q p' : M.carrier}

/-- A chart for cancellation stays one when its tube is thinned. -/
def _root_.Canon.CancellingChart.thin (P : CancellingChart H p q p') {r : ℝ} (hr : 0 < r)
    (hrP : r ≤ P.radius) : CancellingChart H p q p' :=
  have hsub : cancellingTube r ⊆ cancellingTube P.radius := fun y hy =>
    ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hy.2.trans hrP⟩
  { chart := P.chart
    radius := r
    mem_atlas := P.mem_atlas
    radius_pos := hr
    tube_subset := hsub.trans P.tube_subset
    symm_source := P.symm_source
    symm_saddle := P.symm_saddle
    inner_pos := fun y hy => P.inner_pos y (hsub hy)
    velocity_neg := fun y hy => P.velocity_neg y (hsub hy)
    tendsto_axis := fun y hy => P.tendsto_axis y (hsub hy)
    tendsto_beyond := fun y hy => P.tendsto_beyond y (hsub hy)
    flow_end := fun y hy h4 s hs hse => P.flow_end y (hsub hy) h4 s hs (hse.trans hrP) }

/-- Cancellations can be made away from a curve which the flow carries. -/
theorem cancelKeeps_carriesKnot (K : Circle → M.carrier) :
    CancelKeeps fun H : LinearZeroFlow M => H.CarriesKnot K := by
  classical
  intro H p p' q x y hH hK hp hp' hne hq hxp hxq hyp hyq
  wlog hpa : p ≠ K 1 generalizing p p' x y
  · push Not at hpa
    exact this hp' hp hne.symm hyp hyq hxp hxq fun e => hne (hpa.trans e.symm)
  obtain ⟨P⟩ := exists_cancellingChart hp hp' hne hq hxp hxq hyp hyq
  have hqK : q ∉ range K := by
    rintro ⟨w, rfl⟩
    rcases hK.eq_or_eq_of_mem_zeros hq with rfl | rfl
    · exact ne_of_mem_zeros_zero_of_mem_zeros_one hK.source_mem hq rfl
    · exact notMem_zeros_of_le_one le_rfl (show 2 ≤ 3 by omega) hq hK.sink_mem
  have hW : IsOpen (P.chart.target ∩ P.chart.symm ⁻¹' (range K)ᶜ) :=
    P.chart.isOpen_inter_preimage_symm hK.isClosed_range.isOpen_compl
  have hη := P.radius_pos
  have haxis : ∀ u ∈ Icc (-P.radius) (4 + P.radius),
      (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 3)) ∈ cancellingTube P.radius :=
    fun u hu => P.single_mem_tube hu
  have hbefore : ∀ u ∈ Icc (-P.radius) 4,
      (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 3)) ∈
        P.chart.target ∩ P.chart.symm ⁻¹' (range K)ᶜ := by
    intro u hu
    have hu' := haxis u ⟨hu.1, by linarith [hu.2]⟩
    refine ⟨P.tube_subset hu', ?_⟩
    rcases hu.2.eq_or_lt with rfl | hlt
    · simpa [P.symm_saddle] using hqK
    rintro ⟨w, hw⟩
    have hlim := P.tendsto_axis _ hu' (perp_single u) (by simpa using hlt)
    rw [← hw] at hlim
    by_cases hw1 : w = -1
    · subst hw1
      exact notMem_zeros_of_le_one zero_le_one (show 2 ≤ 3 by omega) hp
        (tendsto_nhds_unique hlim (tendsto_atBot_self hK.sink_mem) ▸ hK.sink_mem)
    · exact hpa (tendsto_nhds_unique hlim (hK.tendsto_atBot w hw1))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ (hbefore 4 ⟨by linarith, le_rfl⟩)
  set ε' := min P.radius (ε / 2)
  have hε' : 0 < ε' := lt_min hη (by linarith)
  have hε'η : ε' ≤ P.radius := min_le_left _ _
  have hline : ∀ u ∈ Icc (-ε') (4 + ε'), (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 3)) ∈
      P.chart.target ∩ P.chart.symm ⁻¹' (range K)ᶜ := by
    intro u hu
    rcases le_or_gt u 4 with h4 | h4
    · exact hbefore u ⟨by linarith [hu.1], h4⟩
    · refine hball (mem_ball_iff_norm.2 ?_)
      rw [← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith [hu.2, min_le_right P.radius (ε / 2)]
  obtain ⟨r, hrW, hr, hrε⟩ := ((exists_tube_subset hW hline).and
    (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iic_mem_nhds hε')))).exists
  rw [mem_Ioi] at hr
  set P' := P.thin hr (hrε.trans hε'η)
  obtain ⟨H', hH', heq, h0, h1, h2⟩ := P'.exists_cancel hp hq hp' hne hH
  have hout : ∀ z, H'.field (K z) = H.field (K z) := fun z => heq fun ⟨y, hy, hyz⟩ =>
    (hrW y ⟨by linarith [hy.1.1, show P'.radius = r from rfl],
      by linarith [hy.1.2, show P'.radius = r from rfl]⟩ hy.2).2 ⟨z, hyz.symm⟩
  have hflow : ∀ t z, H.flow t (K z) = H'.flow t (K z) := fun t z =>
    (H.isFlow.eq_of_forall_eq H'.isFlow H'.contMDiff_field (fun s => by
      obtain ⟨w, hw⟩ := hK.flow_mem s z
      rw [← hw, hout]) t).symm
  refine ⟨H', hH', ⟨hK.continuous, hK.injective, ?_, ?_, fun t z => ?_, fun z hz => ?_,
    fun z hz => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [h0]
    exact Finset.mem_erase.2 ⟨hpa.symm, hK.source_mem⟩
  · rw [h2 3 (by omega)]
    exact hK.sink_mem
  · rw [← hflow]
    exact hK.flow_mem t z
  · simpa only [← hflow] using hK.tendsto_atBot z hz
  · simpa only [← hflow] using hK.tendsto_atTop z hz
  · rw [h0, Finset.card_erase_add_one hp]
  · rw [h1, Finset.card_erase_add_one hq]
  · rw [h2 2 le_rfl]
  · rw [h2 3 (by omega)]

end LinearZeroFlow

open LinearZeroFlow

variable {M : ClosedOrientedManifold 3}

/-- On a connected manifold a flow which carries a curve becomes one with one source and one
sink which carries it. -/
theorem exists_heegaardFlow_carriesKnot_of_linearZeroFlow [ConnectedSpace M.carrier]
    (H : LinearZeroFlow M) (hH : H.HasBranchesToExtrema) {K : Circle → M.carrier}
    (hK : H.CarriesKnot K) :
    ∃ H' : HeegaardFlow M, H'.toLinearZeroFlow.CarriesKnot K := by
  obtain ⟨H', h, -⟩ := exists_heegaardFlow_of_cancelKeeps (cancelKeeps_carriesKnot K)
    (cancelKeeps_carriesKnot (M := M.reverse) fun z => K (-z)) (fun _ h => h.reverse)
    (fun H' h => by
      have h' := h.reverse
      simp only [neg_neg] at h'
      exact ⟨h'.continuous, h'.injective, h'.source_mem, h'.sink_mem, h'.flow_mem,
        h'.tendsto_atBot, h'.tendsto_atTop⟩) H hH hK
  exact ⟨H', h⟩

end Canon

end
