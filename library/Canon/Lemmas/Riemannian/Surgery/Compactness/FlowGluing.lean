/-
Two Ricci flows in coordinates that agree at a time glue to one flow.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.LocalLimit

/-!
# Flows that meet at a time

By the equation the time derivatives of all space derivatives of a flow are determined by the
slice, so two flows with the same slice at a common end of their intervals form one smooth flow.

* `Riemannian.Coord.IsFlowOn.hasDerivWithinAt_iteratedFDeriv`: the differentiated equation up to
  the ends of the interval.
* `Riemannian.Coord.IsFlowOn.glue`: the two flows glue.
* `Riemannian.Coord.IsFlowOn.of_locally`: being a flow is local in space.
-/

open Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 5

namespace Riemannian

namespace Coord

variable {n : ℕ} {U : Set (Space n)} {G G₁ G₂ : ℝ → Space n → Form n} {a b c : ℝ}

/-- A smooth function of the two-jet of a smooth family has space derivatives that are continuous
in time and space.  Stated for abstract spaces, as instance paths on the jets of forms are slow to
check. -/
private theorem continuousOn_iteratedFDeriv_twoJet {E F W : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {I : Set ℝ} {U : Set E} {G : ℝ → E → F}
    {O : Set ((F × (E →L[ℝ] F)) × (E →L[ℝ] E →L[ℝ] F))}
    {Φ : (F × (E →L[ℝ] F)) × (E →L[ℝ] E →L[ℝ] F) → W}
    (hI : UniqueDiffOn ℝ I) (hU : IsOpen U) (hΦ : IsSmoothOnJets Φ O) (c : ℝ)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (I ×ˢ U))
    (hsl : ∀ t ∈ I, ContDiffOn ℝ ∞ (G t) U)
    (hm : ∀ t ∈ I, ∀ z ∈ U, ((G t z, fderiv ℝ (G t) z), fderiv ℝ (fderiv ℝ (G t)) z) ∈ O)
    (l : ℕ) :
    ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ l
      (fun z => c • Φ ((G p.1 z, fderiv ℝ (G p.1) z), fderiv ℝ (fderiv ℝ (G p.1)) z)) p.2)
      (I ×ˢ U) := by
  have h1 : ∀ t ∈ I, ContDiffOn ℝ ∞ (fderiv ℝ (G t)) U := fun t ht =>
    (hsl t ht).fderiv_of_isOpen hU (by simp)
  have h2 : ∀ t ∈ I, ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (G t))) U := fun t ht =>
    (h1 t ht).fderiv_of_isOpen hU (by simp)
  have hs : ∀ k, ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω)
      (fun p : ℝ × E => iteratedFDeriv ℝ k (G p.1) p.2) (I ×ˢ U) := fun k =>
    (SmoothLimit.contDiffOn_iteratedFDeriv_slice hI hU hG k).of_le (WithTop.coe_le_coe.2 le_top)
  exact (SmoothLimit.contDiffOn_iteratedFDeriv_comp (N := 0) (I := I) hU l
    (Φ := fun J => c • Φ J)
    (f := fun t z => ((G t z, fderiv ℝ (G t) z), fderiv ℝ (fderiv ℝ (G t)) z))
    hΦ.isOpen (hΦ.contDiffOn.const_smul c)
    (fun t ht => ((hsl t ht).prodMk (h1 t ht)).prodMk (h2 t ht)) hm
    (SmoothLimit.contDiffOn_iteratedFDeriv_prodMk hU (fun t ht => (hsl t ht).prodMk (h1 t ht)) h2
      (SmoothLimit.contDiffOn_iteratedFDeriv_prodMk hU hsl h1 hs
        (SmoothLimit.contDiffOn_iteratedFDeriv_fderiv hs))
      (SmoothLimit.contDiffOn_iteratedFDeriv_fderiv (f := fun t => fderiv ℝ (G t))
        (SmoothLimit.contDiffOn_iteratedFDeriv_fderiv hs)))).continuousOn

/-- The iterated space derivatives of the right hand side of a flow on a closed interval are
continuous in time and space. -/
theorem IsFlowOn.continuousOn_iteratedFDeriv_flowRate (hG : IsFlowOn G (Icc a b) U) (hab : a < b)
    (l : ℕ) : ContinuousOn (fun p : ℝ × Space n => iteratedFDeriv ℝ l (flowRate (G p.1)) p.2)
      (Icc a b ×ˢ U) :=
  continuousOn_iteratedFDeriv_twoJet (Φ := ricOfJet (n := n))
    (uniqueDiffOn_Icc hab) (hG.isMetricOn a).isOpen isSmoothOnJets_ricOfJet (-2) hG.contDiffOn
    (fun t _ => (hG.isMetricOn t).contDiffOn)
    (fun t _ _ hz => jetTwo_mem_domain (hG.isMetricOn t) hz) l

/-- **The differentiated equation**: along a flow on a closed interval every iterated space
derivative has the one of `-2 Ric` as derivative in time, also at the ends. -/
theorem IsFlowOn.hasDerivWithinAt_iteratedFDeriv (hG : IsFlowOn G (Icc a b) U) (hab : a < b)
    (l : ℕ) {t : ℝ} (ht : t ∈ Icc a b) {y : Space n} (hy : y ∈ U) :
    HasDerivWithinAt (fun s => iteratedFDeriv ℝ l (G s) y)
      (iteratedFDeriv ℝ l (flowRate (G t)) y) (Icc a b) t := by
  have hU := (hG.isMetricOn a).isOpen
  refine SmoothLimit.hasDerivWithinAt_of_interior
    (R := fun s => iteratedFDeriv ℝ l (flowRate (G s)) y) hab
    (SmoothLimit.continuousOn_iteratedFDeriv_slice (uniqueDiffOn_Icc hab) hU hG.contDiffOn l hy)
    (fun s hs => ?_) ht (((hG.continuousOn_iteratedFDeriv_flowRate hab l).comp
      (f := fun s : ℝ => (s, y)) (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, hy⟩) t ht)
  exact (SmoothLimit.hasDerivAt_iteratedFDeriv isOpen_Ioo hU
    (hG.contDiffOn.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
    (f' := fun r => flowRate (G r))
    (fun r hr z hz => (hG.hasDerivWithinAt_ricOfJet (Ioo_subset_Icc_self hr) hz).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)) l).2 s hs y hy

/-- The right hand side of the flow only sees the metric near the point. -/
theorem flowRate_congr {g g' : Space n → Form n} {y : Space n} (h : g =ᶠ[𝓝 y] g') :
    flowRate g =ᶠ[𝓝 y] flowRate g' := by
  filter_upwards [h, h.fderiv (𝕜 := ℝ), (h.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)] with z h0 h1 h2
  simp only [flowRate, h0, h1, h2]

/-- **Being a flow is local in space**: metrics that agree near each point, at the times of `I`,
with a flow are a flow. -/
theorem IsFlowOn.of_locally {I : Set ℝ} {H : ℝ → Space n → Form n}
    (hH : ∀ t, IsMetricOn (H t) U)
    (h : ∀ y ∈ U, ∃ (V : Set (Space n)) (G : ℝ → Space n → Form n), y ∈ V ∧ IsFlowOn G I V ∧
      ∀ t ∈ I, EqOn (H t) (G t) V) : IsFlowOn H I U := by
  refine ⟨hH, contDiffOn_of_locally_contDiffOn fun p hp => ?_, fun t ht y hy i j => ?_⟩
  · obtain ⟨V, G, hpV, hG, he⟩ := h p.2 hp.2
    exact ⟨univ ×ˢ V, isOpen_univ.prod (hG.isMetricOn 0).isOpen, ⟨mem_univ _, hpV⟩,
      hG.contDiffOn.congr_mono (fun q hq => he q.1 hq.1.1 hq.2.2) fun q hq => ⟨hq.1.1, hq.2.2⟩⟩
  · obtain ⟨V, G, hyV, hG, he⟩ := h y hy
    have hd : HasDerivWithinAt (fun s => H s y) (flowRate (H t) y) I t := by
      rw [(flowRate_congr ((he t ht).eventuallyEq_of_mem
        ((hG.isMetricOn t).isOpen.mem_nhds hyV))).eq_of_nhds]
      exact (hG.hasDerivWithinAt_ricOfJet ht hyV).congr (fun s hs => he s hs hyV) (he t ht hyV)
    rw [flowRate, ricOfJet_eq (hH t) hy] at hd
    refine ((evalForm (vec i) (vec j)).hasFDerivAt.comp_hasDerivWithinAt t hd).congr_deriv ?_
    simp [evalForm, tensorMap_apply, ricJetVal, ricComp, covIter]

/-- **Two flows that agree at a time are one flow.** -/
theorem IsFlowOn.glue (hab : a < b) (hbc : b < c) (h₁ : IsFlowOn G₁ (Icc a b) U)
    (h₂ : IsFlowOn G₂ (Icc b c) U) (hb : EqOn (G₁ b) (G₂ b) U) :
    IsFlowOn (fun t => if b ≤ t then G₂ t else G₁ t) (Icc a c) U := by
  have hU := (h₁.isMetricOn a).isOpen
  set H : ℝ → Space n → Form n := fun t => if b ≤ t then G₂ t else G₁ t
  have e₂ : ∀ t, b ≤ t → ∀ y ∈ U, H t =ᶠ[𝓝 y] G₂ t := fun t ht y _ =>
    .of_eq (if_pos ht)
  have e₁ : ∀ t, t ≤ b → ∀ y ∈ U, H t =ᶠ[𝓝 y] G₁ t := fun t ht y hy => by
    rcases ht.eq_or_lt with h | h
    · subst h
      exact (e₂ t le_rfl y hy).trans (eventually_of_mem (hU.mem_nhds hy) fun z hz => (hb hz).symm)
    · exact .of_eq (if_neg h.not_ge)
  refine isFlowOn_of_flowRate ordConnected_Icc (nontrivial_of_mem_mem_ne
    (left_mem_Icc.2 (hab.trans hbc).le) (right_mem_Icc.2 (hab.trans hbc).le) (hab.trans hbc).ne)
    hU (fun t => ?_) (fun l => ?_) (fun l t ht y hy => ?_)
  · simp only [H]
    split_ifs
    exacts [h₂.isMetricOn t, h₁.isMetricOn t]
  · have hc₁ : ContinuousOn (fun p : ℝ × Space n => iteratedFDeriv ℝ l (H p.1) p.2)
        (Icc a b ×ˢ U) :=
      (SmoothLimit.contDiffOn_iteratedFDeriv_slice (uniqueDiffOn_Icc hab) hU h₁.contDiffOn
        l).continuousOn.congr fun p hp => ((e₁ p.1 hp.1.2 p.2 hp.2).iteratedFDeriv ℝ l).eq_of_nhds
    have hc₂ : ContinuousOn (fun p : ℝ × Space n => iteratedFDeriv ℝ l (H p.1) p.2)
        (Icc b c ×ˢ U) :=
      (SmoothLimit.contDiffOn_iteratedFDeriv_slice (uniqueDiffOn_Icc hbc) hU h₂.contDiffOn
        l).continuousOn.congr fun p hp => ((e₂ p.1 hp.1.1 p.2 hp.2).iteratedFDeriv ℝ l).eq_of_nhds
    rw [← Icc_union_Icc_eq_Icc hab.le hbc.le, union_prod]
    intro p hp
    have hside : ∀ J : Set ℝ, IsClosed J →
        ContinuousOn (fun p : ℝ × Space n => iteratedFDeriv ℝ l (H p.1) p.2) (J ×ˢ U) →
        ContinuousWithinAt (fun p : ℝ × Space n => iteratedFDeriv ℝ l (H p.1) p.2) (J ×ˢ U) p := by
      intro J hJ hcJ
      by_cases hpJ : p.1 ∈ J
      · exact hcJ p ⟨hpJ, hp.elim (fun h => h.2) (fun h => h.2)⟩
      · refine continuousWithinAt_of_notMem_closure fun hc => hpJ ?_
        have := (closure_prod_eq (s := J) (t := U) ▸ hc).1
        rwa [hJ.closure_eq] at this
    exact (hside _ isClosed_Icc hc₁).union (hside _ isClosed_Icc hc₂)
  · have hd₁ : t ≤ b → HasDerivWithinAt (fun s => iteratedFDeriv ℝ l (H s) y)
        (iteratedFDeriv ℝ l (flowRate (H t)) y) (Icc a b) t := fun htb => by
      refine ((h₁.hasDerivWithinAt_iteratedFDeriv hab l ⟨ht.1, htb⟩ hy).congr
        (fun s hs => ((e₁ s hs.2 y hy).iteratedFDeriv ℝ l).eq_of_nhds)
        ((e₁ t htb y hy).iteratedFDeriv ℝ l).eq_of_nhds).congr_deriv ?_
      exact ((flowRate_congr (e₁ t htb y hy)).iteratedFDeriv ℝ l).eq_of_nhds.symm
    have hd₂ : b ≤ t → HasDerivWithinAt (fun s => iteratedFDeriv ℝ l (H s) y)
        (iteratedFDeriv ℝ l (flowRate (H t)) y) (Icc b c) t := fun hbt => by
      refine ((h₂.hasDerivWithinAt_iteratedFDeriv hbc l ⟨hbt, ht.2⟩ hy).congr
        (fun s hs => ((e₂ s hs.1 y hy).iteratedFDeriv ℝ l).eq_of_nhds)
        ((e₂ t hbt y hy).iteratedFDeriv ℝ l).eq_of_nhds).congr_deriv ?_
      exact ((flowRate_congr (e₂ t hbt y hy)).iteratedFDeriv ℝ l).eq_of_nhds.symm
    rcases lt_trichotomy t b with htb | htb | htb
    · exact (hd₁ htb.le).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
        ⟨Iio b, isOpen_Iio, htb, fun s hs => ⟨hs.2.1, (mem_Iio.1 hs.1).le⟩⟩)
    · rw [← Icc_union_Icc_eq_Icc hab.le hbc.le]
      exact (hd₁ htb.le).union (hd₂ htb.ge)
    · exact (hd₂ htb.le).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
        ⟨Ioi b, isOpen_Ioi, htb, fun s hs => ⟨(mem_Ioi.1 hs.1).le, hs.2.2⟩⟩)

end Coord

end Riemannian
