/-
The distance of the curves of a smooth family from a marked point.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.RegularMulticurve

/-!
# Smooth families of regular multicurves

In a smooth family of regular multicurves the ends of the arcs stand still. In a chart at a marked
point the distance of a curve of the family from this point is a smooth function of the time and the
parameter, also at the end of an arc there, as the arc is immersed.

## Main definitions and results

* `Published3.Links.MarkedLink.IsRegularFamily`: smooth families of regular multicurves.
* `Published3.Links.MarkedLink.IsRegularFamily.contDiffWithinAt_norm`: the distance is smooth.
-/

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface

section Quotient

variable {G : Type} [NormedAddCommGroup G] {J I : Set ℝ} {b : ℝ} {F : ℝ × ℝ → G}

/-- A smooth function of two variables which vanishes where the second one has the value `b` is a
multiple of the difference of the second variable and `b`. -/
theorem exists_contDiffOn_eq_sub_smul [NormedSpace ℝ G] [CompleteSpace G] (hJ : Convex ℝ J)
    (hJu : UniqueDiffOn ℝ J) (hI : Convex ℝ I) (hIu : UniqueDiffOn ℝ I) (hb : b ∈ I)
    (hF : ContDiffOn ℝ ∞ F (J ×ˢ I)) (h0 : ∀ s ∈ J, F (s, b) = 0) :
    ∃ g : ℝ × ℝ → G, ContDiffOn ℝ ∞ g (J ×ˢ I) ∧ ∀ p ∈ J ×ˢ I, F p = (p.2 - b) • g p := by
  have hK : Convex ℝ (J ×ˢ I) := hJ.prod hI
  have hKu : UniqueDiffOn ℝ (J ×ˢ I) := hJu.prod hIu
  set D : ℝ × ℝ → G := fun p => fderivWithin ℝ F (J ×ˢ I) p (0, 1) with hD
  have hDc : ContDiffOn ℝ ∞ D (J ×ˢ I) :=
    (hF.fderivWithin hKu (by simp)).clm_apply contDiffOn_const
  have hmem : ∀ p ∈ J ×ˢ I, ∀ τ ∈ Icc (0 : ℝ) 1, (p.1, b + τ * (p.2 - b)) ∈ J ×ˢ I :=
    fun p hp τ hτ => ⟨hp.1, by
      have := hI hb hp.2 (sub_nonneg.2 hτ.2) hτ.1 (by ring)
      simp only [smul_eq_mul] at this
      convert this using 1
      ring⟩
  refine ⟨fun p => ∫ τ in (0 : ℝ)..1, D (p.1, b + τ * (p.2 - b)), ?_, fun p hp => ?_⟩
  · refine contDiffOn_intervalIntegral_of_convex hK hKu
      (ψ := fun p τ => D (p.1, b + τ * (p.2 - b))) ?_
    have h1 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => (z.1.1, b + z.2 * (z.1.2 - b)) :=
      contDiff_fst.fst.prodMk (contDiff_const.add
        (contDiff_snd.mul (contDiff_fst.snd.sub contDiff_const)))
    exact hDc.comp h1.contDiffOn fun z hz => hmem z.1 hz.1 z.2 hz.2
  · have hc : ContinuousOn (fun τ => (p.2 - b) • D (p.1, b + τ * (p.2 - b))) (Icc (0 : ℝ) 1) :=
      continuousOn_const.smul (hDc.continuousOn.comp (by fun_prop) (hmem p hp))
    have hder : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun τ => F (p.1, b + τ * (p.2 - b)))
        ((p.2 - b) • D (p.1, b + τ * (p.2 - b))) τ := fun τ hτ => by
      have h1 : HasDerivAt (fun τ : ℝ => (p.1, b + τ * (p.2 - b))) (0, 1 * (p.2 - b)) τ :=
        (hasDerivAt_const τ p.1).prodMk (((hasDerivAt_id τ).mul_const (p.2 - b)).const_add b)
      rw [one_mul] at h1
      have h2 := ((hF.differentiableOn (by simp) _ (hmem p hp τ (Ioo_subset_Icc_self hτ))
        ).hasFDerivWithinAt.comp_hasDerivWithinAt τ h1.hasDerivWithinAt (hmem p hp)).hasDerivAt
          (Icc_mem_nhds hτ.1 hτ.2)
      refine h2.congr_deriv ?_
      rw [show ((0 : ℝ), p.2 - b) = (p.2 - b) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hF.continuousOn.comp (by fun_prop) (hmem p hp)) hder
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one]))
    rw [intervalIntegral.integral_smul] at h
    simpa [h0 _ hp.1] using h.symm

/-- The norm of a smooth function of the time and of the parameter of an arc which vanishes at an
end, with a derivative that does not vanish, is smooth there. -/
theorem contDiffWithinAt_norm_end [InnerProductSpace ℝ G] [CompleteSpace G] {N : Set (ℝ × ℝ)}
    {s₀ : ℝ} {e : Bool} {v : G} (hN : N ∈ 𝓝 (s₀, endParam e))
    (hF : ContDiffOn ℝ ∞ F (N ∩ univ ×ˢ Icc 0 1))
    (h0 : ∀ s, (s, endParam e) ∈ N → F (s, endParam e) = 0)
    (hd : HasDerivWithinAt (fun t => F (s₀, t)) v (Icc 0 1) (endParam e)) (hv : v ≠ 0) :
    ContDiffWithinAt ℝ ∞ (fun p => ‖F p‖) (univ ×ˢ Icc 0 1) (s₀, endParam e) := by
  have he : endParam e ∈ Icc (0 : ℝ) 1 := endParam_mem_paramDomain e
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  set J := Metric.ball s₀ ε
  set I := Icc (0 : ℝ) 1 ∩ Metric.ball (endParam e) ε
  have hsub : J ×ˢ I ⊆ N ∩ univ ×ˢ Icc 0 1 := fun p hp =>
    ⟨hball (by rw [← ball_prod_same]; exact ⟨hp.1, hp.2.2⟩), trivial, hp.2.1⟩
  have heI : endParam e ∈ I := ⟨he, Metric.mem_ball_self hε⟩
  have hsJ : s₀ ∈ J := Metric.mem_ball_self hε
  have hIu : UniqueDiffOn ℝ I := (uniqueDiffOn_Icc zero_lt_one).inter Metric.isOpen_ball
  obtain ⟨g, hg, hFg⟩ := exists_contDiffOn_eq_sub_smul (convex_ball _ _)
    Metric.isOpen_ball.uniqueDiffOn ((convex_Icc _ _).inter (convex_ball _ _)) hIu heI
    (hF.mono hsub) fun s hs => h0 s (hsub ⟨hs, heI⟩).1
  -- the factor is the derivative at the end
  have hg0 : g (s₀, endParam e) ≠ 0 := by
    have h1 : DifferentiableWithinAt ℝ (fun t => g (s₀, t)) I (endParam e) :=
      ((hg.differentiableOn (by simp)) _ ⟨hsJ, heI⟩).comp (endParam e)
        (f := fun t => (s₀, t)) (by fun_prop) fun t ht => ⟨hsJ, ht⟩
    have h2 := ((hasDerivWithinAt_id (endParam e) I).sub_const (endParam e)).smul
      h1.hasDerivWithinAt
    have h3 := UniqueDiffWithinAt.eq_deriv I (hIu _ heI) (hd.mono inter_subset_left)
      (h2.congr (fun t ht => hFg (s₀, t) ⟨hsJ, ht⟩) (hFg (s₀, endParam e) ⟨hsJ, heI⟩))
    simp only [id, sub_self, zero_smul, one_smul, zero_add] at h3
    exact h3 ▸ hv
  have hnorm : ∀ p ∈ J ×ˢ I, ‖F p‖ = (bif e then (-1 : ℝ) else 1) * (p.2 - endParam e) * ‖g p‖ :=
    fun p hp => by
      rw [hFg p hp, norm_smul, Real.norm_eq_abs]
      have h1 := hp.2.1
      cases e
      · simp [endParam, abs_of_nonneg h1.1]
      · simp [endParam, abs_of_nonpos (sub_nonpos.2 h1.2)]
  have hmem : J ×ˢ I ∈ 𝓝[univ ×ˢ Icc 0 1] (s₀, endParam e) := by
    refine mem_nhdsWithin.2 ⟨J ×ˢ Metric.ball (endParam e) ε,
      Metric.isOpen_ball.prod Metric.isOpen_ball, ⟨hsJ, heI.2⟩,
      fun p hp => ⟨hp.1.1, hp.2.2, hp.1.2⟩⟩
  have h1 : ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ => (bif e then (-1 : ℝ) else 1) *
      (p.2 - endParam e) * ‖g p‖) (J ×ˢ I) (s₀, endParam e) :=
    (contDiffWithinAt_const.mul (contDiff_snd.contDiffWithinAt.sub contDiffWithinAt_const)).mul
      ((hg _ ⟨hsJ, heI⟩).norm ℝ hg0)
  exact (h1.congr hnorm (hnorm _ ⟨hsJ, heI⟩)).mono_of_mem_nhdsWithin hmem

end Quotient

variable {S : Canon.MarkedSurface} {n : ℕ}

/-- A smooth family of regular multicurves. -/
structure IsRegularFamily (S : Canon.MarkedSurface) (isArc : Fin n → Bool)
    (c : Fin n → ℝ → ℝ → S.carrier) : Prop where
  contMDiffOn : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => c i p.1 p.2)
    (univ ×ˢ paramDomain (isArc i))
  isRegular : ∀ s, IsRegular S isArc fun i => c i s

variable {isArc : Fin n → Bool} {c : Fin n → ℝ → ℝ → S.carrier}

/-- The ends of the arcs stand still. -/
theorem IsRegularFamily.end_eq (hc : IsRegularFamily S isArc c) {i : Fin n} (hi : isArc i = true)
    (b : Bool) (s s' : ℝ) : c i s (endParam b) = c i s' (endParam b) := by
  have hb := endParam_mem_paramDomain b
  rw [← hi] at hb
  have hcont : Continuous fun s => c i s (endParam b) :=
    continuousOn_univ.1 ((hc.contMDiffOn i).continuousOn.comp (s := univ)
      (Continuous.prodMk_left (endParam b)).continuousOn fun _ _ => ⟨trivial, hb⟩)
  have hm : ∀ s, c i s (endParam b) ∈ (S.marked : Set S.carrier) :=
    fun s => (hc.isRegular s).end_mem i hi b
  have hg : Continuous fun s => (⟨_, hm s⟩ : (S.marked : Set S.carrier)) := hcont.subtype_mk _
  exact congrArg Subtype.val (PreconnectedSpace.constant inferInstance hg : _ = (⟨_, hm s'⟩ :
    (S.marked : Set S.carrier)))

/-- **The distance from a marked point is smooth along the arcs.** In the chart at the marked point
where an arc ends, the distance of the point `c i s t` from it is a smooth function of `s` and `t`
near the end. -/
theorem IsRegularFamily.contDiffWithinAt_norm (hc : IsRegularFamily S isArc c) {i : Fin n}
    (hi : isArc i = true) (b : Bool) (s₀ : ℝ) {q : S.carrier} (hq : c i s₀ (endParam b) = q) :
    ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ =>
      ‖extChartAt (𝓡∂ 2) q (c i p.1 p.2) - extChartAt (𝓡∂ 2) q q‖) (univ ×ˢ paramDomain (isArc i))
      (s₀, endParam b) := by
  have hsm := hc.contMDiffOn i
  have hb := endParam_mem_paramDomain b
  have hdi : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (c i s₀) (paramDomain true) (endParam b) := by
    have := ((hc.isRegular s₀).contMDiffOn i)
    rw [hi] at this
    exact (this _ hb).mdifferentiableWithinAt (by simp)
  have hv := (hc.isRegular s₀).velocity_ne_zero i (endParam b)
  rw [hi] at hsm hv ⊢
  have hqs : c i s₀ (endParam b) ∈ (chartAt (EuclideanHalfSpace 2) q).source :=
    hq ▸ mem_chart_source _ _
  -- where the arc runs in the chart
  obtain ⟨N, hN, hbN, hsub⟩ := mem_nhdsWithin.1 ((hsm.continuousOn (s₀, endParam b)
    ⟨trivial, hb⟩).preimage_mem_nhdsWithin ((chartAt (EuclideanHalfSpace 2) q).open_source.mem_nhds
      hqs))
  refine contDiffWithinAt_norm_end (hN.mem_nhds hbN) ?_ (fun s _ => ?_)
    ((hasDerivWithinAt_chart q hdi hqs).sub_const _) fun h => hv hb ?_
  · have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun p : ℝ × ℝ => extChartAt (𝓡∂ 2) q (c i p.1 p.2)) (N ∩ univ ×ˢ paramDomain true) :=
      (contMDiffOn_extChartAt (x := q)).comp (hsm.mono inter_subset_right) fun p hp => hsub hp
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    exact (contMDiffOn_iff_contDiffOn.1 h1).sub contDiffOn_const
  · rw [hc.end_eq hi b s s₀, hq, sub_self]
  · exact (isInvertible_mfderiv_extChartAt (by rwa [extChartAt_source])).injective
      (h.trans (map_zero _).symm)

end Published3.Links.MarkedLink
