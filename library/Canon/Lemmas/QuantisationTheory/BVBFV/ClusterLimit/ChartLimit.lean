/-
Limits of integrals of products in one chart at a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.Strata
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumFamily

/-!
# Limits in a chart at a seam

Configurations in a chart are tuples of points with a linear height and further parameters, and
the integrands are products of families of forms in configuration and width.  Off the seam the
product is constant for small widths.  Near each configuration at the seam every factor has a flat
limit, and the product of the flat limits integrates to zero over the relative coordinates.  Then
the integrands and their limit are integrable on compact sets and the integrals converge.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.isLimitOn_of_flatLimits`: **the limit in a chart.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Filter Set Metric Function BVBFV
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

/-- **Fatou's lemma along the width**: functions which are equal to `f₀` almost everywhere for
small widths and have bounded mass make `f₀` integrable. -/
theorem integrableOn_of_eventually_eq {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {f : ℝ → Z → ℝ} {f₀ : Z → ℝ} {T : Set Z} {C : ℝ}
    (hb : ∀ᶠ h in 𝓝[>] 0, IntegrableOn (f h) T μ ∧ ∫ z in T, |f h z| ∂μ ≤ C)
    (heq : ∀ᵐ z ∂μ.restrict T, ∀ᶠ h in 𝓝[>] 0, f h z = f₀ z) : IntegrableOn f₀ T μ := by
  obtain ⟨h₁, hh₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hb
  set a : ℕ → ℝ := fun m => h₁ / (m + 1)
  have ha : ∀ m, a m ∈ Ioc 0 h₁ := fun m => by
    have h0 : (0 : ℝ) < m + 1 := by positivity
    exact ⟨div_pos hh₁ h0, (div_le_iff₀ h0).2 (le_mul_of_one_le_right hh₁.le (by simp))⟩
  have ha0 : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun m => (ha m).1⟩
  have hlim : ∀ᵐ z ∂μ.restrict T, Tendsto (fun m => f (a m) z) atTop (𝓝 (f₀ z)) :=
    heq.mono fun z hz => tendsto_const_nhds.congr' ((ha0.eventually hz).mono fun m hm => hm.symm)
  have hint := fun m => hsub (ha m)
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun m => (hint m).1.aestronglyMeasurable) hlim,
    lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))⟩
  have hfat : ∫⁻ z in T, ‖f₀ z‖ₑ ∂μ ≤
      liminf (fun m => ∫⁻ z in T, ‖f (a m) z‖ₑ ∂μ) atTop :=
    lintegral_congr_ae (hlim.mono fun z hz => hz.enorm.liminf_eq) ▸
      lintegral_liminf_le' fun m => (hint m).1.aestronglyMeasurable.aemeasurable.enorm
  refine hfat.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_))
  rw [← ofReal_integral_norm_eq_lintegral_enorm (hint m).1]
  exact ENNReal.ofReal_le_ofReal (hint m).2

variable {n N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V Q : Type*} [Fintype V]
  {l : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ} {e : EuclideanSpace ℝ (Fin (n + 1))} {cls : V → Q}
  {ι : Type} {L : List ι} {q : ι → ℕ}
  {η : ∀ i, ℝ → (V → EuclideanSpace ℝ (Fin (n + 1))) × E →
    (((V → EuclideanSpace ℝ (Fin (n + 1))) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ}

/-- The flat limits at a configuration at the seam, with zero integral in relative coordinates. -/
def HasFlatLimit (l : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (e : EuclideanSpace ℝ (Fin (n + 1)))
    (cls : V → Q) (b : Basis (Fin N) ℝ ((V → EuclideanSpace ℝ (Fin (n + 1))) × E)) (L : List ι)
    (q : ι → ℕ) (η : ∀ i, ℝ → (V → EuclideanSpace ℝ (Fin (n + 1))) × E →
      (((V → EuclideanSpace ℝ (Fin (n + 1))) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ)
    (z : (V → EuclideanSpace ℝ (Fin (n + 1))) × E) : Prop :=
  ∃ (J K : Type) (_ : Fintype J) (_ : Fintype K)
    (H : J → (V → EuclideanSpace ℝ (Fin (n + 1))) × E →L[ℝ] ℝ)
    (D : K → (V → EuclideanSpace ℝ (Fin (n + 1))) × E →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (S : Set ((V → EuclideanSpace ℝ (Fin (n + 1))) × E))
    (flat : ∀ i, ℝ → (V → EuclideanSpace ℝ (Fin (n + 1))) × E →
      (((V → EuclideanSpace ℝ (Fin (n + 1))) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ),
    (∀ j, H j ≠ 0) ∧ (∀ a, D a ≠ 0) ∧ IsCompact S ∧ S ∈ 𝓝 z ∧
    (∀ i ∈ L, IsFlatFamily (stratumRel l e cls z) H D S (flat i)) ∧
    (∀ i ∈ L, IsFlatLimit (stratumRel l e cls z) H D S (η i) (flat i)) ∧
    ∀ (μ₁ : Measure (LinearMap.ker (stratumRel l e cls z).toLinearMap)) [μ₁.IsAddHaarMeasure]
      (ν : Measure (LinearMap.range (stratumRel l e cls z).toLinearMap)) [ν.IsAddHaarMeasure],
      ∀ᵐ x ∂μ₁, x.1 ∈ S → ∫ y, factorValue L q flat b 1 (x.1 + y.1) ∂ν = 0

variable (he : l e = 1) (μ : Measure ((V → EuclideanSpace ℝ (Fin (n + 1))) × E))
  [μ.IsAddHaarMeasure] {b : Basis (Fin N) ℝ ((V → EuclideanSpace ℝ (Fin (n + 1))) × E)}
  {U : Set ((V → EuclideanSpace ℝ (Fin (n + 1))) × E)}
  {f₀ : (V → EuclideanSpace ℝ (Fin (n + 1))) × E → ℝ}
  (hm : ∀ᶠ h in 𝓝[>] 0, AEStronglyMeasurable (factorValue L q η b h) μ)
  (hoff : ∀ z ∈ U, seamSet l z = ∅ → ∃ W ∈ 𝓝 z, IntegrableOn f₀ W μ ∧
    ∀ᶠ h in 𝓝[>] 0, EqOn (factorValue L q η b h) f₀ W)
  (hseam : ∀ z ∈ U, (seamSet l z).Nonempty → HasFlatLimit l e cls b L q η z)

omit [Fintype V] in
include he in
/-- Almost no configuration has a point on the seam. -/
theorem ae_seamSet_eq_empty [Fintype V] : ∀ᵐ w ∂μ, seamSet l w = ∅ := by
  have h : ∀ v : V, ∀ᵐ w ∂μ, l (w.1 v) ≠ 0 := fun v => by
    classical
    set g := (l.comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : V => EuclideanSpace ℝ (Fin (n + 1))) v)).comp
        (ContinuousLinearMap.fst ℝ (V → EuclideanSpace ℝ (Fin (n + 1))) E)
    have hker : LinearMap.ker g.toLinearMap ≠ ⊤ := fun h0 => one_ne_zero (α := ℝ) (by
      have h1 : g (Pi.single v e, 0) = 0 :=
        DFunLike.congr_fun (LinearMap.ker_eq_top.1 h0) (Pi.single v e, (0 : E))
      simp [g, he] at h1)
    rw [ae_iff]
    exact le_antisymm ((measure_mono fun w hw => by simpa [g] using hw).trans_eq
      (Measure.addHaar_submodule μ _ hker)) bot_le
  filter_upwards [ae_all_iff.2 h] with w hw
  exact Finset.eq_empty_of_forall_notMem fun v hv => hw v (mem_seamSet.1 hv)

include he hm hoff hseam

/-- **The integrands and their limit are integrable on compact sets.** -/
theorem eventually_integrableOn_of_flatLimits {K : Set ((V → EuclideanSpace ℝ (Fin (n + 1))) × E)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    (∀ᶠ h in 𝓝[>] 0, IntegrableOn (factorValue L q η b h) K μ) ∧ IntegrableOn f₀ K μ := by
  have key : ∀ z ∈ K, ∃ W ∈ 𝓝 z, (∀ᶠ h in 𝓝[>] 0,
      IntegrableOn (factorValue L q η b h) (W ∩ K) μ) ∧ IntegrableOn f₀ (W ∩ K) μ := fun z hz => by
    rcases (seamSet l z).eq_empty_or_nonempty with hs | hs
    · obtain ⟨W, hW, hi, heq⟩ := hoff z (hKU hz) hs
      obtain ⟨W', hW'W, hW'o, hzW'⟩ := _root_.mem_nhds_iff.1 hW
      have hsub : W' ∩ K ⊆ W := inter_subset_left.trans hW'W
      refine ⟨W', hW'o.mem_nhds hzW', ?_, hi.mono_set hsub⟩
      filter_upwards [heq] with h hh
      exact (hi.mono_set hsub).congr_fun (hh.symm.mono hsub) (hW'o.measurableSet.inter
        hK.measurableSet)
    · obtain ⟨J, K', _, _, H, D, S, flat, hH, hD, hS, hSz, hflat, hlim, -⟩ := hseam z (hKU hz) hs
      set R := stratumRel l e cls z
      obtain ⟨r, hr, C', hC'⟩ :=
        exists_tube_bound (stratumRel_stratumRel he) μ b hH hD hS L hflat hlim hm
      have hR0 : R z = 0 := (stratumRel_eq_zero_iff he z).2
        ⟨fun v hv => mem_seamSet.1 hv, fun p hp => (mem_collapsedPairs.1 hp).2.2.2.2⟩
      have htube : radiusTube R S r ∈ 𝓝 z := by
        refine inter_mem ((continuous_id.sub R.continuous).continuousAt.preimage_mem_nhds ?_) ?_
        · simpa [hR0] using hSz
        · refine mem_of_superset (R.continuous.continuousAt.preimage_mem_nhds
            (closedBall_mem_nhds (R z) hr)) fun w hw => ?_
          show ‖R w‖ ≤ r
          simpa [hR0] using hw
      refine ⟨_, htube, hC'.mono fun h hh => hh.1.mono_set inter_subset_left,
        IntegrableOn.mono_set (t := radiusTube R S r ∩ K) ?_ (subset_inter inter_subset_left
          inter_subset_right)⟩
      have hm' : MeasurableSet (radiusTube R S r) :=
        (hS.measurableSet.preimage (measurable_id.sub R.continuous.measurable)).inter
          (measurableSet_le R.continuous.measurable.norm measurable_const)
      refine integrableOn_of_eventually_eq (f := fun h => factorValue L q η b h) (C := C') ?_ ?_
      · filter_upwards [hC'] with h hh
        exact ⟨hh.1.mono_set inter_subset_left, (setIntegral_mono_set hh.1.abs
          (Eventually.of_forall fun _ => abs_nonneg _)
          (LE.le.eventuallyLE inter_subset_left)).trans hh.2⟩
      · filter_upwards [ae_restrict_mem (hm'.inter hK.measurableSet),
          ae_restrict_of_ae (ae_seamSet_eq_empty he μ)] with w hw hws
        obtain ⟨W, hW, -, heq⟩ := hoff w (hKU hw.2) hws
        exact heq.mono fun h hh => hh (mem_of_mem_nhds hW)
  choose! W hW hWf hW₀ using key
  obtain ⟨T, hT, hcov⟩ := hK.elim_nhds_subcover W hW
  have hK' : K ⊆ ⋃ z ∈ T, W z ∩ K := fun w hw => by
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (hcov hw)
    exact mem_iUnion₂.2 ⟨z, hz, hwz, hw⟩
  refine ⟨?_, ((integrableOn_finset_iUnion).2 fun z hz => hW₀ z (hT z hz)).mono_set hK'⟩
  filter_upwards [(Finset.eventually_all T).2 fun z hz => hWf z (hT z hz)] with h hh
  exact ((integrableOn_finset_iUnion).2 hh).mono_set hK'

/-- **The limit in a chart.** -/
theorem isLimitOn_of_flatLimits (hU : IsOpen U) :
    IsLimitOn μ (factorValue L q η b) f₀ U := by
  intro χ hχ hc hsub
  obtain ⟨K, hK, hsK, hKU⟩ := exists_compact_between hc hU hsub
  obtain ⟨hint, hint₀⟩ := eventually_integrableOn_of_flatLimits he μ hm hoff hseam hK hKU
  set g := fun h => K.indicator (factorValue L q η b h)
  set g₀ := K.indicator f₀
  have hχg : ∀ {θ : (V → EuclideanSpace ℝ (Fin (n + 1))) × E → ℝ} (φ : _ → ℝ),
      tsupport θ ⊆ interior K → ∀ w, θ w * K.indicator φ w = θ w * φ w := fun {θ} φ hθ w => by
    by_cases hw : w ∈ tsupport θ
    · rw [indicator_of_mem (interior_subset (hθ hw))]
    · simp [image_eq_zero_of_notMem_tsupport hw]
  suffices h : IsLimitOn μ g g₀ (interior K) by
    simpa only [g, g₀, hχg _ hsK] using h χ hχ hc hsK
  refine isLimitOn_of_seamStrata μ he cls (hint.mono fun h hh =>
      ((integrable_indicator_iff hK.measurableSet).2 hh).locallyIntegrable)
    ((integrable_indicator_iff hK.measurableSet).2 hint₀).locallyIntegrable isOpen_interior ?_
    fun z hz hs => ?_
  · have hopen : IsOpen {w | w ∈ interior K ∧ ∀ v, l (w.1 v) ≠ 0} := by
      rw [Set.ofPred_and, Set.ofPred_forall]
      exact isOpen_interior.inter (isOpen_iInter_of_finite fun v => isOpen_ne_fun
        (l.continuous.comp ((continuous_apply v).comp continuous_fst)) continuous_const)
    refine IsLimitOn.of_forall_nhds (hint.mono fun h hh =>
        ((integrable_indicator_iff hK.measurableSet).2 hh).locallyIntegrable)
      ((integrable_indicator_iff hK.measurableSet).2 hint₀).locallyIntegrable fun w hw => ?_
    have hs : seamSet l w = ∅ :=
      Finset.eq_empty_of_forall_notMem fun v hv => hw.2 v (mem_seamSet.1 hv)
    obtain ⟨W, hW, -, heq⟩ := hoff w (hKU (interior_subset hw.1)) hs
    obtain ⟨W', hW'W, hW'o, hwW'⟩ := _root_.mem_nhds_iff.1 hW
    refine ⟨W' ∩ interior K, hW'o.inter isOpen_interior, ⟨hwW', hw.1⟩, fun θ hθ _ hsub' => ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [heq] with h hh
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport θ
    · simp only [indicator_of_mem (interior_subset (hsub' hx).2), hh (hW'W (hsub' hx).1)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · obtain ⟨J, K', _, _, H, D, S, flat, hH, hD, hS, hSz, hflat, hlim, hzero⟩ :=
      hseam z (hKU (interior_subset hz)) hs
    set R := stratumRel l e cls z
    have hR := stratumRel_stratumRel (z := z) (cls := cls) he
    let μ₁ : Measure (LinearMap.ker R.toLinearMap) := Measure.addHaar
    let ν : Measure (LinearMap.range R.toLinearMap) := Measure.addHaar
    obtain ⟨C, hC⟩ := exists_negligible_of_projection hR μ μ₁ ν b hH hD
    obtain ⟨M, hM, r₀, hr₀, κ, hκ, hunif⟩ := exists_uniform_flatLimit C L hflat hlim
    have hR0 : R z = 0 := (stratumRel_eq_zero_iff he z).2
      ⟨fun v hv => mem_seamSet.1 hv, fun p hp => (mem_collapsedPairs.1 hp).2.2.2.2⟩
    refine ⟨(fun w => w - R w) ⁻¹' interior S ∩ interior K,
      (isOpen_interior.preimage (continuous_id.sub R.continuous)).inter isOpen_interior,
      ⟨by simpa [hR0] using mem_interior_iff_mem_nhds.2 hSz, hz⟩,
      fun θ' hθ'c hθ's hsub' θ hθ hθ1 hθ0 ε hε => ?_⟩
    have hflatm : AEStronglyMeasurable (factorValue L q flat b 1) μ :=
      aestronglyMeasurable_wedgeValue L q (fun w i => flat i 1 w)
        (fun i hi u => ((hflat i hi).measurable u).aestronglyMeasurable) _
    filter_upwards [hC S hS r₀ hr₀ L q η flat M hM κ hκ hunif
      (fun i hi => (hflat i hi).homogeneous) hflatm hm (hzero μ₁ ν) θ' hθ'c hθ's
      (fun w hw => image_eq_zero_of_notMem_tsupport fun h =>
        hw (interior_subset (s := S) (hsub' h).1)) θ hθ hθ1 hθ0 ε hε] with r hr
    filter_upwards [hr] with h hh
    refine le_of_eq_of_le (congrArg abs (integral_congr_ae (Eventually.of_forall fun w => ?_))) hh
    by_cases hw : w ∈ tsupport θ'
    · simp only [indicator_of_mem (interior_subset (hsub' hw).2), R]
    · simp [image_eq_zero_of_notMem_tsupport hw]

end QuantisationTheory.BVBFV.ClusterLimit

end
