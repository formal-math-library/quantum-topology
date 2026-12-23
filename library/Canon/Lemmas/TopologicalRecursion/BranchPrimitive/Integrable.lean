/-
The integral of `du` along a path from a branchpoint.
-/
import Canon.Lemmas.ComplementaryLemmas.BranchedCover.PeriodMatrix
import Canon.Lemmas.Supplements.RamifiedRoot.RamifiedBase

/-!
# The integral of `du` along a path

The form `du` has simple poles at the zeros and poles of `m`.  The function `u = log m` tends to
infinity there, so that a path along which it is continuous meets no such point.

## Main results

* `TopologicalRecursion.intervalIntegrable_formAlong_du`: then `du` is integrable along the path.
* `TopologicalRecursion.intervalIntegrable_formAlong_du_of_sq`: this is so if `√(u - u(o))` is
  continuous along a path from a branchpoint `o`.
-/

noncomputable section

open Filter Set MeasureTheory EynardOrantin Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations StableMappingClass.Moduli
open scoped Topology Manifold

namespace TopologicalRecursion

/-- The logarithmic derivative of a meromorphic function has simple poles at most. -/
theorem exists_logDeriv_eq_add {f : ℂ → ℂ} {c : ℂ} (hf : MeromorphicAt f c) :
    ∃ (k : ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h c ∧
      ∀ᶠ w in 𝓝[≠] c, logDeriv f w = k / (w - c) + h w := by
  by_cases ht : meromorphicOrderAt f c = ⊤
  · have h0 : f =ᶠ[𝓝[≠] c] fun _ => 0 := meromorphicOrderAt_eq_top_iff.1 ht
    refine ⟨0, fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [h0] with w hw
    rw [logDeriv_apply, hw, div_zero, zero_div, add_zero]
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ht
    obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
    have hfg' : f =ᶠ[𝓝[≠] c] fun z => (z - c) ^ n * g z := hfg
    refine ⟨n, logDeriv g, hg.deriv.div hg hg0, ?_⟩
    filter_upwards [hfg'.nhdsNE_deriv, hfg', self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hg.continuousAt.eventually_ne hg0),
      mem_nhdsWithin_of_mem_nhds hg.eventually_analyticAt] with z h3 h4 h5 h6 h7
    have h8 : z - c ≠ 0 := sub_ne_zero.2 h5
    have h9 : HasDerivAt (fun z => (z - c) ^ n * g z)
        (n * (z - c) ^ (n - 1) * 1 * g z + (z - c) ^ n * deriv g z) z :=
      (HasDerivAt.comp (h := fun z => z - c) z (hasDerivAt_zpow n _ (Or.inl h8))
        ((hasDerivAt_id z).sub_const c)).mul h7.differentiableAt.hasDerivAt
    rw [logDeriv_apply, h3, h9.deriv, h4, logDeriv_apply, zpow_sub_one₀ h8]
    have := zpow_ne_zero n h8
    field_simp

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {γ : ℝ → X}
  {η : X → ℂ}

/-- A form is integrable along a path near a time at which it has no pole. -/
theorem integrableAtFilter_formAlong (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {t : ℝ} {h : ℂ → ℂ}
    (hh : AnalyticAt ℂ h (extChartAt 𝓘(ℂ) (γ t) (γ t)))
    (hη : ∀ᶠ w in 𝓝[≠] (extChartAt 𝓘(ℂ) (γ t) (γ t)), chartCoeff η (γ t) w = h w) :
    IntegrableAtFilter (formAlong η γ) (𝓝 t) := by
  set ζ : ℝ → ℂ := fun s => chartAt ℂ (γ t) (γ s) with hζ
  have h1 : ContDiffAt ℝ 1 ζ t := contDiffAt_chart hγ t
  have h2 : ∀ᶠ s in 𝓝 t, ContinuousAt (fun s => h (ζ s) * deriv ζ s) s := by
    filter_upwards [h1.eventually (by simp), h1.continuousAt.eventually hh.eventually_analyticAt]
      with s e1 e2
    have e3 : ContinuousAt (deriv ζ) s :=
      ((e1.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        (continuousAt_const (y := (1 : ℝ)))).congr (.of_forall fun _ => fderiv_apply_one_eq_deriv)
    exact (ContinuousAt.comp (g := h) (f := ζ) e2.continuousAt e1.continuousAt).mul e3
  obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 h2
  have h3 : IntegrableAtFilter (fun s => h (ζ s) * deriv ζ s) (𝓝 t) :=
    (hU t htU).tendsto.integrableAtFilter
      (ContinuousAt.stronglyMeasurableAtFilter hUo hU t htU) (Measure.finiteAt_nhds _ _)
  -- the times at which the path passes the point with a velocity other than zero are isolated
  set Z : Set ℝ := {s | γ s = γ t} with hZ
  set D : Set ℝ := {s ∈ Z | 𝓝[Z ∩ Ioi s] s = ⊥} with hD
  have hDc : D.Countable := countable_setOfPred_isolated_right_within
  have h4 : ∀ᶠ s in 𝓝 t, s ∉ D → h (ζ s) * deriv ζ s = formAlong η γ s := by
    filter_upwards [eventually_chart hγ t,
      h1.continuousAt.eventually (eventually_nhdsWithin_iff.1 hη)] with s e1 e2 hs
    rw [formAlong_eq_formOf η hγ.continuous (e := chartMem (γ t)) e1.1 e1.2,
      formOf_eq_chartCoeff η ((chartAt ℂ (γ t)).map_source e1.1)]
    by_cases e3 : ζ s = chartAt ℂ (γ t) (γ t)
    · suffices e4 : deriv ζ s = 0 by
        rw [e4, mul_zero, mul_zero]
      by_contra e4
      have e5 : s ∈ Z := (chartAt ℂ (γ t)).injOn e1.1 (mem_chart_source ℂ (γ t)) e3
      refine hs ⟨e5, eventually_false_iff_eq_bot.1 ?_⟩
      have e6 : ∀ᶠ u in 𝓝[≠] s, ζ u ≠ ζ s := e1.2.hasDerivAt.eventually_ne e4
      filter_upwards [self_mem_nhdsWithin, (eventually_nhdsWithin_iff.1 e6).filter_mono
        nhdsWithin_le_nhds] with u e7 e8
      exact e8 (ne_of_gt e7.2) (congrArg (chartAt ℂ (γ t)) (e7.1.trans e5.symm))
    · exact congrArg (· * _) (e2 e3).symm
  obtain ⟨V, hV, hVo, htV⟩ := eventually_nhds_iff.1 h4
  obtain ⟨W, hW, hgW⟩ := h3
  refine ⟨W ∩ V, inter_mem hW (hVo.mem_nhds htV),
    (hgW.mono_set inter_subset_left).congr_fun_ae ?_⟩
  refine ae_restrict_of_ae_restrict_of_subset inter_subset_right
    ((ae_restrict_iff' hVo.measurableSet).2 ?_)
  filter_upwards [hDc.ae_notMem volume] with s hs hsV using hV s hsV hs

variable [CompactSpace X] [ConnectedSpace X] {g d : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X}
  (S : EynardOrantin.SpectralCurve x ℓ A B d)

/-- Next to each point the form `du` is analytic. -/
theorem eventually_analyticAt_du (p : X) : ∀ᶠ q in 𝓝[≠] p,
    AnalyticAt ℂ (chartCoeff S.du q) (extChartAt 𝓘(ℂ) q q) := by
  have h1 : Tendsto (chartAt ℂ p) (𝓝[≠] p) (𝓝[≠] (chartAt ℂ p p)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((chartAt ℂ p).continuousAt
      (mem_chart_source ℂ p)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with q hq hqs h
    exact hq ((chartAt ℂ p).injOn hqs (mem_chart_source ℂ p) h)
  filter_upwards [h1.eventually (meromorphicAt_du (S.meromorphic p).1).eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
    with q e1 e2
  have h2 := ComplementaryLemmas.BranchedCover.analyticAt_chartCoeff_of_analyticAt
    ((chartAt ℂ p).map_source e2) e1
  rwa [(chartAt ℂ p).left_inv e2] at h2

variable {S}

/-- **The path meets no pole of `du`** if the integral of `du` along it is continuous, so that `du`
is integrable. -/
theorem intervalIntegrable_formAlong_du (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h0 : AnalyticAt ℂ (chartCoeff S.du (γ 0)) (extChartAt 𝓘(ℂ) (γ 0) (γ 0)))
    (hF : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, formAlong S.du γ t) (Icc 0 1)) :
    IntervalIntegrable (formAlong S.du γ) volume 0 1 := by
  set f := formAlong S.du γ with hf
  set F : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..s, f t with hFdef
  -- the poles are isolated
  set P : Set X := {p | ¬∃ h : ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) p p) ∧
    ∀ᶠ w in 𝓝[≠] (extChartAt 𝓘(ℂ) p p), chartCoeff S.du p w = h w} with hP
  have hP1 (p : X) (hp : AnalyticAt ℂ (chartCoeff S.du p) (extChartAt 𝓘(ℂ) p p)) : p ∉ P :=
    not_not.2 ⟨_, hp, .of_forall fun _ => rfl⟩
  have hPc : IsClosed P := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
    filter_upwards [eventually_nhdsWithin_iff.1 (eventually_analyticAt_du S p)] with q hq
    by_cases h : q = p
    exacts [h ▸ hp, hP1 q (hq h)]
  have hI (s : ℝ) (hs : 0 ≤ s) (h : ∀ t ∈ Icc 0 s, γ t ∉ P) : IntervalIntegrable f volume 0 s := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hs).2
      (LocallyIntegrableOn.integrableOn_isCompact (fun t ht => ?_) isCompact_Icc)
    obtain ⟨h, hh, h1⟩ := not_not.1 (h t ht)
    exact (integrableAtFilter_formAlong hγ hh h1).filter_mono nhdsWithin_le_nhds
  suffices hT : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ P from hI 1 zero_le_one hT
  by_contra! hT
  obtain ⟨t₁, ⟨ht₁, ht₁P : γ t₁ ∈ P⟩, hmin⟩ := (isCompact_Icc.inter_right
    (hPc.preimage hγ.continuous)).exists_isLeast hT
  have ht0 : 0 < t₁ := ht₁.1.lt_of_ne fun h => hP1 (γ 0) h0 (h ▸ ht₁P)
  have hlt (s : ℝ) (hs : s ∈ Ico 0 t₁) : γ s ∉ P := fun h =>
    hs.2.not_ge (hmin ⟨⟨hs.1, hs.2.le.trans ht₁.2⟩, h⟩)
  -- the pole is simple
  set c := extChartAt 𝓘(ℂ) (γ t₁) (γ t₁) with hc
  obtain ⟨k, h, hh, h1⟩ : ∃ (k : ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h c ∧
      ∀ᶠ w in 𝓝[≠] c, chartCoeff S.du (γ t₁) w = k / (w - c) + h w := by
    obtain ⟨k, h, hh, h1⟩ := exists_logDeriv_eq_add (S.meromorphic (γ t₁)).1
    refine ⟨k / d, fun w => h w / d, hh.div_const, ?_⟩
    filter_upwards [h1, mem_nhdsWithin_of_mem_nhds (chartCoeff_du x (γ t₁) (c := d))] with w e1 e2
    refine e2.trans ?_
    rw [e1]
    ring
  have hk : k ≠ 0 := by
    rintro rfl
    exact ht₁P ⟨h, hh, h1.mono fun w hw => by rw [hw, zero_div, zero_add]⟩
  obtain ⟨G, hG, h2, -⟩ := exists_valueDiff_eq_sub hh
  set ζ : ℝ → ℂ := fun s => chartAt ℂ (γ t₁) (γ s) with hζ
  have hζc : Tendsto ζ (𝓝 t₁) (𝓝 c) := (contDiffAt_chart hγ t₁).continuousAt
  have h3 : ∀ᶠ s in 𝓝[<] t₁, 0 < s ∧ ζ s ≠ c ∧ ContinuousAt f s ∧ DifferentiableAt ℝ ζ s ∧
      f s = (k / (ζ s - c) + h (ζ s)) * deriv ζ s ∧ HasDerivAt G (h (ζ s)) (ζ s) := by
    have h4 : ∀ᶠ s in 𝓝[<] t₁, γ s ≠ γ t₁ := by
      filter_upwards [Ioo_mem_nhdsLT ht0] with s hs h
      exact hlt s ⟨hs.1.le, hs.2⟩ (h ▸ ht₁P)
    filter_upwards [Ioo_mem_nhdsLT ht0, h4, (eventually_chart hγ t₁).filter_mono nhdsWithin_le_nhds,
      (hζc.eventually (eventually_nhdsWithin_iff.1 h1)).filter_mono nhdsWithin_le_nhds,
      (hζc.eventually (h2.and hG.eventually_analyticAt)).filter_mono nhdsWithin_le_nhds,
      (hγ.continuous.continuousAt.eventually (eventually_nhdsWithin_iff.1
        (eventually_analyticAt_du S (γ t₁)))).filter_mono nhdsWithin_le_nhds]
      with s e1 e2 e3 e4 e5 e6
    have e7 : ζ s ≠ c := fun h =>
      e2 ((chartAt ℂ (γ t₁)).injOn e3.1 (mem_chart_source ℂ (γ t₁)) h)
    refine ⟨e1.1, e7, continuousAt_formAlong hγ (e6 e2), e3.2, ?_,
      e5.1 ▸ e5.2.differentiableAt.hasDerivAt⟩
    rw [hf, formAlong_eq_formOf S.du hγ.continuous (e := chartMem (γ t₁)) e3.1 e3.2,
      formOf_eq_chartCoeff S.du ((chartAt ℂ (γ t₁)).map_source e3.1), ← e4 e7]
  obtain ⟨l, hl : l < t₁, h4⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht0).1 h3
  -- up to the pole the following function is constant
  set E : ℝ → ℂ := fun s => (ζ s - c) * Complex.exp ((G (ζ s) - F s) / k) with hE
  have h5 : ∀ s ∈ Ioo l t₁, HasDerivAt E 0 s := fun s hs => by
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h4 hs
    have e7 : HasDerivAt F (f s) s := intervalIntegral.integral_hasDerivAt_right
      (hI s e1.le fun t ht => hlt t ⟨ht.1, ht.2.trans_lt hs.2⟩)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo (fun t ht => (h4 ht).2.2.1) s hs) e3
    have e8 := ((e6.scomp s e4.hasDerivAt).fun_sub e7).div_const k
    refine ((e4.hasDerivAt.sub_const c).fun_mul e8.cexp).congr_deriv ?_
    have e9 : ζ s - c ≠ 0 := sub_ne_zero.2 e2
    rw [e5]
    simp only [Function.comp_apply, smul_eq_mul]
    field_simp
    ring
  have h6 : Tendsto E (𝓝[<] t₁) (𝓝 0) := by
    have e1 : Tendsto ζ (𝓝[<] t₁) (𝓝 c) := hζc.mono_left nhdsWithin_le_nhds
    have e2 : Tendsto F (𝓝[<] t₁) (𝓝 (F t₁)) := (hF t₁ ht₁).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht0) fun s hs =>
        ⟨hs.1.le, hs.2.le.trans ht₁.2⟩))
    have e3 := (e1.sub_const c).mul
      ((((hG.continuousAt.tendsto.comp e1).sub e2).div_const k).cexp)
    rwa [sub_self, zero_mul] at e3
  have h7 : (l + t₁) / 2 ∈ Ioo l t₁ := ⟨by linarith, by linarith⟩
  refine mul_ne_zero (sub_ne_zero.2 (h4 h7).2.1) (Complex.exp_ne_zero _)
    (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h6 : E ((l + t₁) / 2) = 0)
  filter_upwards [Ioo_mem_nhdsLT hl] with s hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (h5 s hs).differentiableAt.differentiableWithinAt) (fun s hs => (h5 s hs).deriv)
      h7 hs

/-- The same for a path from a branchpoint `o` along which `√(u - u(o))` is continuous. -/
theorem intervalIntegrable_formAlong_du_of_sq (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h0 : γ 0 ∈ S.ramification) {z : ℝ → ℂ} (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :
    IntervalIntegrable (formAlong S.du γ) volume 0 1 :=
  intervalIntegrable_formAlong_du hγ (S.isDeckInvolution_conj _ h0).2.2.2.2.1
    ((hz.pow 2).congr fun s hs => (hz2 s hs).symm)

end TopologicalRecursion

end
