/-
Piecewise-linear stretches of paths.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Reparam

/-!
# Piecewise-linear stretches of paths

A path that is piecewise linear on an interval up to its parameter is so on smaller intervals and
after any increasing change of the time. A path that is piecewise linear near every time is
piecewise linear.

## Main results

* `Links5.StringNet.IsPLBetween.mono`, `Links5.StringNet.IsPLBetween.comp`: smaller intervals and
  changes of the time.
* `Links5.StringNet.isPLBetween_of_isPLNear`: from the neighbourhoods to the whole path.
-/

open Set Filter Topology Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNets (continuousOn_invFunOn_of_isCompact isPLMap_comp_affine
  isPLMap_congr)

universe s

/-- Small closed intervals are neighbourhoods in the unit interval. -/
theorem exists_Icc_mem_nhdsWithin {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {O : Set ℝ}
    (hO : O ∈ 𝓝[Icc 0 1] t) :
    ∃ a b, a < b ∧ Icc a b ∈ 𝓝[Icc 0 1] t ∧ Icc a b ⊆ Icc 0 1 ∩ O := by
  obtain ⟨V, hV, hVO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hO
  obtain ⟨b, c, hbc, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds hV
  have hb : b < t ∧ t < c := by
    have := mem_interior_iff_mem_nhds.2 hn
    rwa [interior_Icc] at this
  refine ⟨max b 0, min c 1, max_lt (lt_min (hb.1.trans hb.2) (hb.1.trans_le ht.2))
    (lt_min (ht.1.trans_lt hb.2) one_pos), ?_, ?_⟩ <;> rw [← Icc_inter_Icc]
  · exact inter_mem (mem_nhdsWithin_of_mem_nhds hn) self_mem_nhdsWithin
  · exact fun r hr => ⟨hr.2, hVO ⟨hs hr.1, hr.2⟩⟩

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {γ γ' : ℝ → S} {a b : ℝ}

/-- Only the points on the interval matter. -/
theorem IsPLBetween.congr (h : IsPLBetween γ a b) (he : EqOn γ' γ (Icc a b)) :
    IsPLBetween γ' a b := by
  obtain ⟨φ, h0, h1, hm, hc, hp⟩ := h
  refine ⟨φ, h0, h1, hm, hc, isPLMap_congr hp fun t ht => he ⟨?_, ?_⟩⟩
  · exact h0 ▸ hm.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1
  · exact h1 ▸ hm.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2

/-- A piecewise-linear path is piecewise linear on smaller intervals. -/
theorem IsPLBetween.mono (h : IsPLBetween γ a b) {a' b' : ℝ} (ha : a ≤ a') (hab : a' < b')
    (hb : b' ≤ b) : IsPLBetween γ a' b' := by
  obtain ⟨φ, rfl, rfl, hm, hc, hp⟩ := h
  have hsub := intermediate_value_Icc zero_le_one hc
  obtain ⟨s, hs, rfl⟩ := hsub ⟨ha, hab.le.trans hb⟩
  obtain ⟨t, ht, rfl⟩ := hsub ⟨ha.trans hab.le, hb⟩
  have hst := (hm.lt_iff_lt hs ht).1 hab
  let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap s t
  have hA : StrictMono A := fun x y hxy => by
    simp only [A, AffineMap.lineMap_apply_ring']
    nlinarith
  have hI : MapsTo A (Icc 0 1) (Icc 0 1) := fun x hx => by
    have h0 := hA.monotone hx.1
    have h1 := hA.monotone hx.2
    simp only [A, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h0 h1
    exact ⟨hs.1.trans h0, h1.trans ht.2⟩
  exact ⟨φ ∘ A, by simp [A], by simp [A], hm.comp (hA.strictMonoOn _) hI,
    hc.comp A.continuous_of_finiteDimensional.continuousOn hI, isPLMap_comp_affine hp A hI⟩

/-- A piecewise-linear path stays so after a change of the time. -/
theorem IsPLBetween.comp {ψ : ℝ → ℝ} (hab : a ≤ b) (h : IsPLBetween γ (ψ a) (ψ b))
    (hm : StrictMonoOn ψ (Icc a b)) (hc : ContinuousOn ψ (Icc a b)) :
    IsPLBetween (γ ∘ ψ) a b := by
  obtain ⟨φ, h0, h1, hφ, hφc, hp⟩ := h
  have hsub := intermediate_value_Icc hab hc
  have hI : MapsTo φ (Icc 0 1) (Icc (ψ a) (ψ b)) := fun t ht =>
    ⟨h0 ▸ hφ.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
      h1 ▸ hφ.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, invFunOn ψ (Icc a b) (φ t) ∈ Icc a b ∧
      ψ (invFunOn ψ (Icc a b) (φ t)) = φ t := fun t ht =>
    ⟨invFunOn_mem (hsub (hI ht)), invFunOn_eq (hsub (hI ht))⟩
  refine ⟨invFunOn ψ (Icc a b) ∘ φ, ?_, ?_, fun t ht t' ht' htt => ?_,
    ((continuousOn_invFunOn_of_isCompact isCompact_Icc hc hm.injOn).mono hsub).comp hφc hI,
    isPLMap_congr hp fun t ht => congrArg γ (hmem t ht).2⟩
  · exact hm.injOn (hmem 0 (left_mem_Icc.2 zero_le_one)).1 (left_mem_Icc.2 hab)
      ((hmem 0 (left_mem_Icc.2 zero_le_one)).2.trans h0)
  · exact hm.injOn (hmem 1 (right_mem_Icc.2 zero_le_one)).1 (right_mem_Icc.2 hab)
      ((hmem 1 (right_mem_Icc.2 zero_le_one)).2.trans h1)
  · refine (hm.lt_iff_lt (hmem t ht).1 (hmem t' ht').1).1 ?_
    rw [(hmem t ht).2, (hmem t' ht').2]
    exact hφ ht ht' htt

/-- Only the points near the time matter. -/
theorem IsPLNear.congr {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : IsPLNear γ t)
    (he : γ' =ᶠ[𝓝[Icc 0 1] t] γ) : IsPLNear γ' t := by
  obtain ⟨a, b, -, hn, -, hp⟩ := h
  obtain ⟨a', b', hab', hn', hs⟩ := exists_Icc_mem_nhdsWithin ht (inter_mem hn he)
  have ha := (hs (left_mem_Icc.2 hab'.le)).2.1.1
  have hb := (hs (right_mem_Icc.2 hab'.le)).2.1.2
  exact ⟨a', b', hab', hn', fun r hr => (hs hr).1, (hp.mono ha hab' hb).congr fun r hr =>
    (hs hr).2.2⟩

/-- **A path that is piecewise linear near every time is piecewise linear.** -/
theorem isPLBetween_of_isPLNear (h : ∀ t ∈ Icc (0 : ℝ) 1, IsPLNear γ t) : IsPLBetween γ 0 1 := by
  choose! a b hab hn hI hp using h
  choose! O hO hOt hOs using fun t ht => mem_nhdsWithin.1 (hn t ht)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun t : Icc (0 : ℝ) 1 => O t) (fun t => hO t t.2) fun t ht =>
      mem_iUnion.2 ⟨⟨t, ht⟩, hOt t ht⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN' : (0 : ℝ) < N := (one_div_pos.2 hδ).trans hN
  have hlt : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hN']
    rwa [div_lt_iff₀ hδ, mul_comm] at hN
  obtain ⟨φ, hφ, -, hφp, -⟩ := exists_timeChange (γ := γ) (Nat.cast_pos.1 hN') fun i hi => by
    have h0 : (i : ℝ) / N < (i + 1 : ℝ) / N := div_lt_div_of_pos_right (by linarith) hN'
    have hi1 : ∀ r ∈ Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N), r ∈ Icc (0 : ℝ) 1 := fun r hr =>
      ⟨(by positivity : (0 : ℝ) ≤ i / N).trans hr.1, hr.2.trans ((div_le_one hN').2 (by
        exact_mod_cast hi))⟩
    obtain ⟨t, ht⟩ := hball _ (hi1 _ (left_mem_Icc.2 h0.le))
    have hs : ∀ r ∈ Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N), r ∈ Icc (a t) (b t) := fun r hr =>
      hOs t t.2 ⟨ht (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
        have := hr.2
        rw [add_div] at this
        linarith), hi1 r hr⟩
    exact (hp t t.2).mono (hs _ (left_mem_Icc.2 h0.le)).1 h0 (hs _ (right_mem_Icc.2 h0.le)).2
  exact ⟨φ, hφ.zero, hφ.one, hφ.strictMonoOn, hφ.continuousOn, hφp⟩

end Links5.StringNet
