/-
Symmetric forms in two points with a double pole on the diagonal are bidifferentials.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Bidifferential.Connection
import Canon.Lemmas.Supplements.SeveralVariables.Hartogs
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Symmetric kernels with a double pole

A symmetric form in two points that is holomorphic in one of them off the other, with a double pole
there, is holomorphic in both by Hartogs' theorem, off the diagonal and after the pole is taken
away.

## Main results

* `FarTopology.ConformalBlocks.isNormalisedBidifferential_of_symm`.
-/

open Set Filter Metric AlgebraicTopology BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2} [ChartedSpace ℂ S.carrier]
  [RiemannSurface S.carrier] {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
  {β : S.carrier → CovectorField S.carrier}

/-- **Symmetric kernels are bidifferentials.** -/
theorem isNormalisedBidifferential_of_symm (hC : HasRegularCharts S.carrier)
    (hol : ∀ q, IsHolomorphicFormOn (β q) {q}ᶜ)
    (hpole : ∀ q, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (chartAt ℂ q q) ∧ ∀ᶠ y in 𝓝[≠] q, ∀ v,
      β q y v = (1 / (chartAt ℂ q y - chartAt ℂ q q) ^ 2 + g (chartAt ℂ q y)) *
        coordinateDifferential (chartAt ℂ q) y v)
    (hsymm : ∀ p q, p ≠ q → ∀ (v : TangentSpace (𝓡 2) p) (w : TangentSpace (𝓡 2) q),
      coordinateDifferential (chartAt ℂ q) q w * β q p v =
        coordinateDifferential (chartAt ℂ p) p v * β p q w)
    (hper : ∀ q, HasZeroPeriods S (β q) {q}ᶜ L) :
    IsNormalisedBidifferential S L fun q w => coordinateDifferential (chartAt ℂ q) q w • β q := by
  have hτ : ∀ (e : OpenPartialHomeomorph S.carrier ℂ) (q : S.carrier),
      ∃ v : TangentSpace (𝓡 2) q, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier → q ∈ e.source →
        coordinateDifferential e q v = 1 := fun e q => by
    by_cases h : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier ∧ q ∈ e.source
    · exact (hC.exists_eq_one h.1 h.2).imp fun v hv _ _ => hv
    · exact ⟨0, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose τ hτ using hτ
  -- the coefficient in two charts
  obtain ⟨K, hK⟩ : ∃ K : OpenPartialHomeomorph S.carrier ℂ → OpenPartialHomeomorph S.carrier ℂ →
      S.carrier → S.carrier → ℂ, ∀ e e' y q, K e e' y q =
        coordinateDifferential (chartAt ℂ q) q (τ e' q) * β q y (τ e y) := ⟨_, fun _ _ _ _ => rfl⟩
  have hval : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier,
      ∀ e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier, ∀ y ∈ e.source, ∀ q ∈ e'.source, y ≠ q →
        ∀ (v : TangentSpace (𝓡 2) y) (w : TangentSpace (𝓡 2) q),
          (coordinateDifferential (chartAt ℂ q) q w • β q) y v =
            K e e' y q * (coordinateDifferential e y v * coordinateDifferential e' q w) := by
    intro e he e' he' y hy q hq hyq v w
    obtain ⟨g, -, hg⟩ := hol q e he
    have hw := coordinateDifferential_change hC he' (IsManifold.chart_mem_maximalAtlas q) hq
      (mem_chart_source ℂ q)
    show coordinateDifferential (chartAt ℂ q) q w * β q y v = _
    rw [hK, hg y ⟨hy, hyq⟩ v, hg y ⟨hy, hyq⟩ (τ e y), hτ e y he hy, hw w, hw (τ e' q),
      hτ e' q he' hq]
    ring
  have hd : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier,
      ∀ (e' : OpenPartialHomeomorph S.carrier ℂ) (q : S.carrier), ∀ z ∈ e.target, e.symm z ≠ q →
        DifferentiableAt ℂ (fun z => K e e' (e.symm z) q) z := by
    intro e he e' q z hz hzq
    obtain ⟨g, hgd, hg⟩ := hol q e he
    have hmem : e '' (e.source ∩ {q}ᶜ) ∈ 𝓝 z :=
      (e.isOpen_image_of_subset_source (e.open_source.inter isOpen_compl_singleton)
        inter_subset_left).mem_nhds ⟨_, ⟨e.map_target hz, hzq⟩, e.right_inv hz⟩
    refine ((hgd.differentiableAt hmem).const_mul (coordinateDifferential (chartAt ℂ q) q
      (τ e' q))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with _ ⟨y, hy, hyz⟩
    rw [← hyz, e.left_inv hy.1, hK, hg y hy, hτ e y he hy.1, mul_one]
  have hcomm : ∀ e e' y q, y ≠ q → K e e' y q = K e' e q y := fun e e' y q h => by
    rw [hK, hK, hsymm _ _ h]
  refine ⟨fun e he e' he' => ⟨fun p => K e e' (e.symm p.1) (e'.symm p.2),
    fun y hy q hq hyq => ⟨?_, ?_⟩⟩, fun e he => ?_, fun q w => ?_⟩
  · obtain ⟨U, V, hU, hV, hyU, hqV, hUV⟩ := t2_separation hyq
    have hU' := e.isOpen_inter_preimage_symm hU
    have hV' := e'.isOpen_inter_preimage_symm hV
    exact StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn (hU'.prod hV')
      (Supplements.SeveralVariables.differentiableOn_uncurry
        (f := fun z w => K e e' (e.symm z) (e'.symm w)) hU' hV' (fun w hw z hz =>
          (hd e he e' _ z hz.1 (hUV.ne_of_mem hz.2 hw.2)).differentiableWithinAt)
          fun z hz w hw => by
            refine ((hd e' he' e _ w hw.1 (hUV.ne_of_mem hz.2 hw.2).symm).congr_of_eventuallyEq
              ?_).differentiableWithinAt
            filter_upwards [hV'.mem_nhds hw] with w hw
            exact hcomm e e' _ _ (hUV.ne_of_mem hz.2 hw.2)) (e y, e' q)
      ⟨⟨e.map_source hy, by rwa [mem_preimage, e.left_inv hy]⟩,
        ⟨e'.map_source hq, by rwa [mem_preimage, e'.left_inv hq]⟩⟩
  · simp only [e.left_inv hy, e'.left_inv hq]
    exact hval e he e' he' y hy q hq hyq
  · -- the finite part in each variable
    have hG : ∀ w ∈ e.target, ∃ G : ℂ → ℂ, AnalyticAt ℂ G w ∧ ∀ᶠ z in 𝓝[≠] w,
        K e e (e.symm z) (e.symm w) - 1 / (z - w) ^ 2 = G z := by
      intro w hw
      obtain ⟨q, hqw⟩ : ∃ q, e.symm w = q := ⟨_, rfl⟩
      obtain ⟨g, hg, hgq⟩ := hpole q
      have hq : q ∈ e.source := hqw ▸ e.map_target hw
      have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
      set φ := e.symm ≫ₕ chartAt ℂ q
      have hwφ : w ∈ φ.source := ⟨hw, by simp [hqw]⟩
      have hφw : φ w = chartAt ℂ q q := congrArg (chartAt ℂ q) hqw
      have hφ := differentiableOn_maximalAtlas_change he hc
      have hφa : AnalyticAt ℂ φ w := hφ.analyticAt (φ.open_source.mem_nhds hwφ)
      have hew : e q = w := by rw [← hqw, e.right_inv hw]
      have hτq : coordinateDifferential (chartAt ℂ q) q (τ e q) = deriv φ w := by
        rw [coordinateDifferential_change hC he hc hq (mem_chart_source ℂ q), hτ e q he hq, hew,
          mul_one]
      have hφ0 : deriv φ w ≠ 0 := by
        obtain ⟨v, hv⟩ := hC.exists_eq_one hc (mem_chart_source ℂ q)
        rw [coordinateDifferential_change hC he hc hq (mem_chart_source ℂ q), hew] at hv
        exact left_ne_zero_of_mul_eq_one hv
      obtain ⟨G, hGd, hG⟩ := TopologicalRecursion.exists_differentiableOn_sub_sq φ.open_source hφ
        φ.injOn hwφ hφ0
      refine ⟨fun z => G z + deriv φ w * (g (φ z) * deriv φ z),
        (hGd.analyticAt (φ.open_source.mem_nhds hwφ)).fun_add (analyticAt_const.fun_mul
          ((hg.comp_of_eq hφa hφw).fun_mul hφa.deriv)), ?_⟩
      have ht : Tendsto e.symm (𝓝[≠] w) (𝓝[≠] q) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hqw ▸ (e.continuousAt_symm hw).tendsto.mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (e.open_target.mem_nhds hw)]
          with z (hzw : z ≠ w) hz h
        exact hzw (e.symm.injOn hz hw (h.trans hqw.symm))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_source.mem_nhds hwφ),
        ht.eventually hgq] with z (hzw : z ≠ w) hz hzq
      have hze : e.symm z ∈ e.source := e.map_target hz.1
      rw [hqw, hK, hτq, hzq, coordinateDifferential_change hC he hc hze hz.2, hτ e _ he hze,
        e.right_inv (show z ∈ e.target from hz.1), hG z hz hzw, hφw]
      change deriv φ w * ((1 / (φ z - chartAt ℂ q q) ^ 2 + g (φ z)) * (deriv φ z * 1)) - _ = _
      ring
    let h (z w : ℂ) : ℂ := if z = w then
      limUnder (𝓝[≠] w) fun z => K e e (e.symm z) (e.symm w) - 1 / (z - w) ^ 2
        else K e e (e.symm z) (e.symm w) - 1 / (z - w) ^ 2
    have hne : ∀ {z w}, z ∈ e.target → w ∈ e.target → z ≠ w → e.symm z ≠ e.symm w :=
      fun hz hw hzw h => hzw (e.symm.injOn hz hw h)
    have hh : ∀ w ∈ e.target, ∀ z ∈ e.target, DifferentiableAt ℂ (fun z => h z w) z := by
      intro w hw z hz
      obtain rfl | hzw := eq_or_ne z w
      · obtain ⟨G, hGa, hG⟩ := hG z hz
        refine hGa.differentiableAt.congr_of_eventuallyEq ?_
        filter_upwards [eventually_nhdsWithin_iff.1 hG] with y hy
        by_cases hyz : y = z
        · rw [hyz]
          exact (if_pos rfl).trans ((hGa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
            (hG.mono fun _ h => h.symm)).limUnder_eq
        · exact (if_neg hyz).trans (hy hyz)
      · refine ((hd e he e _ z hz (hne hz hw hzw)).fun_sub ((differentiableAt_const (1 : ℂ)).fun_div
          ((differentiableAt_fun_id.sub_const w).fun_pow 2)
            (pow_ne_zero 2 (sub_ne_zero.2 hzw)))).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds hzw] with y hy using if_neg hy
    have hhc : ∀ z ∈ e.target, ∀ w ∈ e.target, h z w = h w z := by
      intro z hz w hw
      obtain rfl | hzw := eq_or_ne z w
      · rfl
      · simp only [h, if_neg hzw, if_neg hzw.symm]
        rw [hcomm e e _ _ (hne hz hw hzw), ← neg_sub w z, neg_sq]
    refine ⟨Function.uncurry h, StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn
      (e.open_target.prod e.open_target) (Supplements.SeveralVariables.differentiableOn_uncurry
        e.open_target e.open_target (fun w hw z hz => (hh w hw z hz).differentiableWithinAt)
          fun z hz w hw => (hh z hz w hw).differentiableWithinAt.congr (fun w hw => hhc z hz w hw)
            (hhc z hz w hw)), fun y hy q hq hyq v w => ?_⟩
    rw [hval e he e he y hy q hq hyq]
    have hyq' : e y ≠ e q := fun h => hyq (e.injOn hy hq h)
    simp only [Function.uncurry, h, if_neg hyq', e.left_inv hy, e.left_inv hq, add_sub_cancel]
  · intro a ha γ hγ hγq
    exact (intervalIntegral.integral_const_mul (coordinateDifferential (chartAt ℂ q) q w) _).trans
      (mul_eq_zero_of_right _ (hper q a ha γ hγ hγq))

end FarTopology.ConformalBlocks
