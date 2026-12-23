/-
The flux of the cutoff tends to the sum of the faces.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.ScaledLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The limit of the flux of the cutoff

For forms bounded on trees that have limits in the coordinates of every scale, the integrands of
the faces are integrable and the integral of the flux of the cutoff tends to the sum of their
integrals over the divisions with a block of more than one member, also after integrating the
parameter of the family.

## Main results

* `Manifold3.KKT.integrable_faceDensity`
* `Manifold3.KKT.tendsto_integral_cutoffIntegrand`
* `Manifold3.KKT.tendsto_intervalIntegral_cutoffIntegrand`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi.PointClusters
open scoped Topology ENNReal Interval

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ} {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}
  {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι}
  (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
  {β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {γ : BlockMap cl → Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} {W : (Fin m → R3) → ℝ}

omit [DecidableEq ι] in
/-- The offsets whose collapsed configuration has two blocks at one place form a null set. -/
theorem volume_crossSet (f : BlockMap cl) {c : Option (Fin m) × Option (Fin m)}
    (h : f.first c.1 ≠ f.first c.2) :
    volume {q : Fin m → R3 | pairVector c (f.scaleMap 0 q) = 0} = 0 := by
  set L : (Fin m → R3) →ₗ[ℝ] R3 :=
    ((pairVector c).comp (f.scaleMap 0)).toLinearMap with hL
  refine Measure.addHaar_submodule volume (LinearMap.ker L) fun htop => ?_
  have hzero : ∀ q, position (f.first c.1) q = position (f.first c.2) q := fun q => by
    have h0 : q ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hL] at h0
    have h1 : position c.1 (f.scaleMap 0 q) - position c.2 (f.scaleMap 0 q) = 0 := h0
    simpa [f.position_scaleMap, sub_eq_zero] using h1
  have hne : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3) ≠ 0 := by simp
  rcases ha : f.first c.1 with _ | v
  · rcases hb : f.first c.2 with _ | w
    · exact h (ha.trans hb.symm)
    · refine hne ?_
      simpa [ha, hb, position_apply] using
        (hzero (Pi.single w (EuclideanSpace.single 0 1))).symm
  · refine hne ?_
    have h2 := hzero (Pi.single v (EuclideanSpace.single 0 1))
    rcases hb : f.first c.2 with _ | w
    · simp [ha, hb, position_apply] at h2
    · have hwv : w ≠ v := fun e => h (by rw [ha, hb, e])
      simp [ha, hb, position_apply, hwv] at h2

/-- Almost all offsets give a collapsed configuration with the blocks apart. -/
theorem ae_cross_ne (f : BlockMap cl) : ∀ᵐ q : Fin m → R3,
    ∀ c ∈ f.crossPairs, pairVector c (f.scaleMap 0 q) ≠ 0 := by
  refine (ae_ball_iff f.crossPairs.countable_toSet).2 fun c hc => ?_
  rw [ae_iff]
  simpa using volume_crossSet f (Finset.mem_filter.1 hc).2

variable (hU : IsOpen U) (hW : Continuous W) (hWc : HasCompactSupport W) (hWU : tsupport W ⊆ U)
  (hdiam : ∀ w ∈ tsupport W, ∀ a b : Option (Fin m), cl a = cl b →
    ‖a.elim 0 w - b.elim 0 w‖ ≤ 1)
  (hcont : ∀ h ∈ T, ∀ t, ∀ x ∈ U, x ∈ separatedSet cl → ContinuousAt (β h) (t, x))
  (hbdd : IsTreeBounded cl T β I (tsupport W))
  (hlim : ∀ f : BlockMap cl, f.Nontrivial → f.HasScaledLimit T β (γ f) I U)

include hWc hW hdiam hbdd

/-- The absolute integral of the weighted flux of the cutoff is bounded, and small at
intermediate distances. -/
theorem exists_bound_cutoffIntegrand : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ G : ℝ → ℝ≥0∞,
    Tendsto G (𝓝[>] 0) (𝓝 0) ∧
    (∀ ε, 0 < ε → ∀ t ∈ I, ∫⁻ x, ‖cutoffIntegrand hp hT cl β W t ε x‖ₑ ≤ C) ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ε, 0 < ε → ∀ t ∈ I,
      ∫⁻ x in intermediateSet cl δ ε, ‖cutoffIntegrand hp hT cl β W t ε x‖ₑ ≤ G δ := by
  have hK := hWc.isCompact
  obtain ⟨C, hC, hCle⟩ := exists_lintegral_cutoff_flux_le hp hT hK.isBounded
    hK.measurableSet hdiam hbdd
  obtain ⟨G, hG, hGle⟩ := exists_lintegral_intermediate_le hp hT hK.isBounded
    hK.measurableSet hdiam hbdd
  obtain ⟨Cw, hCw⟩ := hW.bounded_above_of_compact_support hWc
  have hle : ∀ t ε, ∀ x, ‖cutoffIntegrand hp hT cl β W t ε x‖ₑ ≤
      (tsupport W).indicator (fun x => ENNReal.ofReal Cw * cutoffFlux hp hT cl β t ε x) x := by
    intro t ε x
    by_cases hx : x ∈ tsupport W
    · rw [indicator_of_mem hx, cutoffIntegrand, enorm_mul, cutoffFlux]
      exact mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hCw x))
        le_rfl
    · simp [cutoffIntegrand, image_eq_zero_of_notMem_tsupport hx]
  refine ⟨ENNReal.ofReal Cw * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,
    fun δ => ENNReal.ofReal Cw * G δ, ?_, fun ε hε t ht => ?_, ?_⟩
  · simpa using ENNReal.Tendsto.const_mul hG (Or.inr ENNReal.ofReal_ne_top)
  · refine (lintegral_mono (hle t ε)).trans ?_
    rw [lintegral_indicator hK.measurableSet,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (hCle ε hε t ht)
  · filter_upwards [hGle] with δ hδ ε hε t ht
    refine (lintegral_mono (hle t ε)).trans ?_
    rw [setLIntegral_indicator hK.measurableSet, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (hδ ε hε t ht)

include hU hWU hcont hlim

/-- **The integrand of a face is integrable.** -/
theorem integrable_faceDensity {f : BlockMap cl} (hf : f.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    Integrable (f.faceDensity hp hT W (γ f) t) := by
  classical
  obtain ⟨C, hC, -, -, hCle, -⟩ := exists_bound_cutoffIntegrand hp hT hW hWc hdiam hbdd
  have hcont' : ∀ h ∈ T, ∀ s ∈ I, ∀ x ∈ U, x ∈ separatedSet cl →
      ContinuousAt (fun y => β h (s, y)) x := fun h hh s _ x hx hs =>
    (hcont h hh s x hx hs).comp (continuous_const.prodMk continuous_id).continuousAt
  have hmeas : AEStronglyMeasurable (f.faceDensity hp hT W (γ f) t) volume := by
    set S : Set (Fin m → R3) := {q | ∀ c ∈ f.crossPairs, pairVector c (f.scaleMap 0 q) ≠ 0}
      with hS
    have hSo : IsOpen S := by
      simp only [hS, ofPred_forall]
      exact isOpen_biInter_finset fun c _ =>
        isOpen_ne.preimage ((pairVector c).continuous.comp (f.scaleMap 0).continuous)
    suffices h : ContinuousOn (f.faceDensity hp hT W (γ f) t) S by
      have h1 := h.aestronglyMeasurable (μ := volume) hSo.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem (s := S) (ae_cross_ne f)] at h1
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hqW : f.scaleMap 0 q ∈ tsupport W
    swap
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [((f.scaleMap 0).continuous.tendsto q).eventually
        (notMem_tsupport_iff_eventuallyEq.1 hqW)] with y hy
      simp [BlockMap.faceDensity, hy]
    by_cases hb : ∀ c ∈ f.blockPairs, f.offsetVector c q ≠ 0
    swap
    · push Not at hb
      obtain ⟨c, hc, h0⟩ := hb
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      have hev : f.blockCutoff =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        filter_upwards [((f.offsetVector c).continuous.norm.tendsto q).eventually_lt_const
          (show ‖f.offsetVector c q‖ < 1 by simp [h0])] with y hy
        exact Finset.prod_eq_zero hc (pairBump_of_le hy.le)
      filter_upwards [hev.fderiv (𝕜 := ℝ)] with y hy
      simp [BlockMap.faceDensity, hy, fluxDensity, fluxForm_apply]
    have hGo : IsOpen (f.genericSet U) := by
      simp only [BlockMap.genericSet, ofPred_and, ofPred_forall]
      exact (hU.preimage (f.scaleMap 0).continuous).inter ((isOpen_biInter_finset fun c _ =>
        isOpen_ne.preimage (f.offsetVector c).continuous).inter (isOpen_biInter_finset fun c _ =>
        isOpen_ne.preimage ((pairVector c).continuous.comp (f.scaleMap 0).continuous)))
    refine (hW.comp (f.scaleMap 0).continuous).continuousAt.mul (continuousAt_fluxDensity hp hT
      (β := γ f) (γ := fun y => (t, y)) (fun h hh => ?_)
      (f.contDiff_blockCutoff.continuous_fderiv (by simp)).continuousAt)
    exact ((hlim f hf).continuousOn t ht h hh).continuousAt
      (hGo.mem_nhds ⟨hWU hqW, hb, hq⟩)
  set δs : ℕ → ℝ := fun n => 1 / (n + 1)
  have hδs : ∀ n, 0 < δs n := fun n => by positivity
  have hbound : ∀ n, ∫⁻ q, ‖f.limitWeight (δs n) q * f.faceDensity hp hT W (γ f) t q‖ₑ ≤ C := by
    intro n
    have hint : Integrable fun q => f.limitWeight (δs n) q * f.faceDensity hp hT W (γ f) t q := by
      obtain ⟨Q, hQ, hQG, hQev⟩ := f.exists_compact_generic hU hWc.isCompact hWU (hδs n)
      obtain ⟨Cγ, hCγ⟩ := (hlim f hf).bounded Q hQ hQG
      obtain ⟨Cw, hCw⟩ := hW.bounded_above_of_compact_support hWc
      obtain ⟨Cd, hCd⟩ := hQ.exists_bound_of_continuousOn
        (f := fun q => ∑ c, |fderiv ℝ f.blockCutoff q (screenVector c)|)
        (continuous_finsetSum _ fun c _ =>
          ((f.contDiff_blockCutoff.continuous_fderiv (by simp)).clm_apply
            continuous_const).abs).continuousOn
      -- off the compact set the product vanishes, on it it is bounded
      have hsupp : Function.support (fun q => f.limitWeight (δs n) q *
          f.faceDensity hp hT W (γ f) t q) ⊆ Q := by
        intro q hq
        obtain ⟨hw, hi⟩ := mul_ne_zero_iff.1 (Function.mem_support.1 hq)
        obtain ⟨hwb, hwc⟩ := mul_ne_zero_iff.1 hw
        obtain ⟨hWq, hflux⟩ := mul_ne_zero_iff.1 hi
        have hd : fderiv ℝ f.blockCutoff q ≠ 0 := fun h => hflux (by
          simp [h, fluxDensity, fluxForm_apply])
        have hblock : ∀ c ∈ f.blockPairs,
            1 ≤ ‖f.offsetVector c q‖ ∧ ‖f.offsetVector c q‖ ≤ 2 / δs n := fun c hc => by
          refine ⟨not_lt.1 fun h => hd ?_, not_lt.1 fun h => ?_⟩
          · have hev : f.blockCutoff =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
              filter_upwards [((f.offsetVector c).continuous.norm.tendsto q).eventually_lt_const h]
                with y hy
              exact Finset.prod_eq_zero hc (pairBump_of_le hy.le)
            rw [hev.fderiv_eq]
            exact fderiv_const_apply (0 : ℝ)
          · refine hwb (Finset.prod_eq_zero hc (clampUnit_of_nonpos ?_))
            rw [sub_nonpos, mul_comm]
            exact ((div_lt_iff₀ (hδs n)).1 h).le
        have h1 : Tendsto (fun ε : ℝ => f.scaleMap ε q) (𝓝[>] 0) (𝓝 (f.scaleMap 0 q)) := by
          refine (tendsto_pi_nhds.2 fun v => ?_).mono_left nhdsWithin_le_nhds
          refine Continuous.tendsto' ?_ 0 _ rfl
          simp only [BlockMap.scaleMap, ContinuousLinearMap.pi_apply, add_apply, smul_apply]
          exact continuous_const.add (continuous_id.smul continuous_const)
        have hcross : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ f.crossPairs,
            δs n ≤ ‖pairVector c (f.scaleMap ε q)‖ := by
          refine f.crossPairs.eventually_all.2 fun c hc => ?_
          have hlt : δs n < ‖pairVector c (f.scaleMap 0 q)‖ := not_le.1 fun h =>
            hwc (Finset.prod_eq_zero hc (clampUnit_of_nonpos (by
              rw [sub_nonpos, div_le_one (hδs n)]; exact h)))
          exact ((((pairVector c).continuous.tendsto _).comp h1).norm.eventually_const_lt hlt).mono
            fun ε h => h.le
        obtain ⟨ε, h2, h3, h4⟩ :=
          (hQev.and ((((hW.tendsto _).comp h1).eventually_ne hWq).and hcross)).exists
        exact h2 q (subset_tsupport _ h3) hblock h4
      refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
      refine Measure.integrableOn_of_bounded (M := |Cw| *
        (Fintype.card (Equiv.Perm (Fin m × Fin 3)) * |Cγ| ^ T.card * |Cd|))
        hQ.measure_lt_top.ne ((f.continuous_limitWeight _).aestronglyMeasurable.mul hmeas) ?_
      filter_upwards [ae_restrict_mem hQ.measurableSet] with q hqQ
      rw [norm_mul, Real.norm_of_nonneg (f.limitWeight_nonneg _ _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (f.limitWeight_le_one _ _)).trans ?_
      rw [BlockMap.faceDensity, norm_mul]
      refine mul_le_mul ((hCw _).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _)
      have hγle : ∀ h ∈ T, ∀ u v, |γ f h (t, q) u v| ≤ Cγ * ‖u‖ * ‖v‖ := fun h hh u v =>
        le_of_tendsto ((hlim f hf).tendsto t ht q (hQG hqQ) h hh u v).abs
          (hCγ.mono fun ε hε => hε t ht q hqQ h hh u v)
      refine (abs_fluxDensity_le hp hT (γ f) hγle _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (le_abs_self _).trans ((hCd q hqQ).trans (le_abs_self _))
    have hlim' := f.tendsto_integral_abs_weight hp hT hU hW hWc hWU hcont' (hlim f hf) (hδs n) ht
    refine (ofReal_integral_norm_eq_lintegral_enorm hint).symm.le.trans ?_
    refine le_of_tendsto (ENNReal.tendsto_ofReal
      (by simpa only [← Real.norm_eq_abs] using hlim')) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hcI : Continuous fun x => f.weight (δs n) ε x * cutoffIntegrand hp hT cl β W t ε x :=
      (f.continuous_weight _ ε).mul (continuous_cutoffIntegrand hp hT hW hε
        fun h hh x hx hs => hcont' h hh t ht x (hWU hx) hs)
    have hcs : HasCompactSupport fun x =>
        f.weight (δs n) ε x * cutoffIntegrand hp hT cl β W t ε x :=
      (HasCompactSupport.mul_right hWc).mul_left
    rw [ofReal_integral_norm_eq_lintegral_enorm (hcI.integrable_of_hasCompactSupport hcs)]
    refine (lintegral_mono fun x => ?_).trans (hCle ε hε t ht)
    rw [enorm_mul]
    refine mul_le_of_le_one_left zero_le ?_
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (f.weight_nonneg _ _ _)]
    exact ENNReal.ofReal_le_one.2 (f.weight_le_one _ _ _)
  refine ⟨hmeas, lt_of_le_of_lt ?_ hC.lt_top⟩
  calc ∫⁻ q, ‖f.faceDensity hp hT W (γ f) t q‖ₑ
      = ∫⁻ q, liminf (fun n => ‖f.limitWeight (δs n) q * f.faceDensity hp hT W (γ f) t q‖ₑ)
          atTop := by
        refine lintegral_congr_ae ((ae_cross_ne f).mono fun q hq => (Tendsto.liminf_eq ?_).symm)
        have h1 : Tendsto δs atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
          ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hδs⟩
        simpa using ((f.tendsto_limitWeight hq).comp h1).mul_const
          (f.faceDensity hp hT W (γ f) t q) |>.enorm
    _ ≤ liminf (fun n => ∫⁻ q, ‖f.limitWeight (δs n) q * f.faceDensity hp hT W (γ f) t q‖ₑ)
          atTop :=
        lintegral_liminf_le' fun n =>
          ((f.continuous_limitWeight _).aestronglyMeasurable.mul hmeas).enorm
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall hbound)

open scoped Classical in
/-- **The integral of the flux of the cutoff tends to the sum of the faces.** -/
theorem tendsto_integral_cutoffIntegrand [Fintype (BlockMap cl)] {t : ℝ} (ht : t ∈ I) :
    Tendsto (fun ε => ∫ x, cutoffIntegrand hp hT cl β W t ε x) (𝓝[>] 0)
      (𝓝 (∑ f ∈ Finset.univ.filter (BlockMap.Nontrivial (cl := cl)),
        ∫ q, f.faceDensity hp hT W (γ f) t q)) := by
  obtain ⟨C, -, G, hG, -, hGle⟩ := exists_bound_cutoffIntegrand hp hT hW hWc hdiam hbdd
  have hcont' : ∀ h ∈ T, ∀ s ∈ I, ∀ x ∈ U, x ∈ separatedSet cl →
      ContinuousAt (fun y => β h (s, y)) x := fun h hh s _ x hx hs =>
    (hcont h hh s x hx hs).comp (continuous_const.prodMk continuous_id).continuousAt
  set N := Finset.univ.filter (BlockMap.Nontrivial (cl := cl))
  -- the limits of the weighted parts
  have hface : Tendsto (fun δ => ∑ f ∈ N, ∫ q, f.limitWeight δ q *
      f.faceDensity hp hT W (γ f) t q) (𝓝[>] 0)
      (𝓝 (∑ f ∈ N, ∫ q, f.faceDensity hp hT W (γ f) t q)) := by
    refine tendsto_finsetSum _ fun f hf => ?_
    have hfi := integrable_faceDensity hp hT hU hW hWc hWU hdiam hcont hbdd hlim
      (Finset.mem_filter.1 hf).2 ht
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q => ‖f.faceDensity hp hT W (γ f) t q‖)
      (Eventually.of_forall fun δ => (f.continuous_limitWeight δ).aestronglyMeasurable.mul hfi.1)
      (Eventually.of_forall fun δ => Eventually.of_forall fun q => ?_) hfi.norm ?_
    · rw [norm_mul, Real.norm_of_nonneg (f.limitWeight_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (f.limitWeight_le_one _ _)
    · filter_upwards [ae_cross_ne f] with q hq
      simpa using (f.tendsto_limitWeight hq).mul_const (f.faceDensity hp hT W (γ f) t q)
  rw [Metric.tendsto_nhds]
  intro η hη
  set D : ℝ := Fintype.card (BlockMap cl) + 1
  have hG2 : Tendsto (fun δ => G (2 * δ)) (𝓝[>] 0) (𝓝 0) := hG.comp (tendsto_nhdsWithin_iff.2
    ⟨((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun δ hδ => Set.mem_Ioi.2 (mul_pos two_pos (Set.mem_Ioi.1 hδ))⟩)
  have hDpos : 0 < D := by positivity
  obtain ⟨δ, hδf, hδG, hδle, hδ1, hδ0⟩ := ((Metric.tendsto_nhds.1 hface (η / 3) (by positivity)).and
    ((hG2.eventually_le_const (show (0 : ℝ≥0∞) < ENNReal.ofReal (η / (3 * D)) from
        ENNReal.ofReal_pos.2 (by positivity))).and
      (((tendsto_nhdsWithin_iff.2
        ⟨((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun δ hδ => Set.mem_Ioi.2 (mul_pos two_pos (Set.mem_Ioi.1 hδ))⟩ :
          Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝[>] 0)).eventually hGle).and
        ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos)).and
          self_mem_nhdsWithin)))).exists
  replace hδ0 : (0 : ℝ) < δ := hδ0
  have hsum : Tendsto (fun ε => ∑ f ∈ N, ∫ x, f.weight δ ε x *
      cutoffIntegrand hp hT cl β W t ε x) (𝓝[>] 0)
      (𝓝 (∑ f ∈ N, ∫ q, f.limitWeight δ q * f.faceDensity hp hT W (γ f) t q)) :=
    tendsto_finsetSum _ fun f hf => f.tendsto_integral_weight hp hT hU hW hWc hWU hcont'
      (hlim f (Finset.mem_filter.1 hf).2) hδ0 ht
  filter_upwards [Metric.tendsto_nhds.1 hsum (η / 3) (by positivity), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (pow_pos hδ0 2))]
    with ε hεs hε hεδ
  replace hε : (0 : ℝ) < ε := hε
  have hci : Continuous (cutoffIntegrand hp hT cl β W t ε) :=
    continuous_cutoffIntegrand hp hT hW hε fun h hh x hx hs => hcont' h hh t ht x (hWU hx) hs
  have hint : Integrable (cutoffIntegrand hp hT cl β W t ε) :=
    hci.integrable_of_hasCompactSupport hWc.mul_right
  have hwint : ∀ f : BlockMap cl,
      Integrable fun x => f.weight δ ε x * cutoffIntegrand hp hT cl β W t ε x := fun f =>
    hint.bdd_mul (c := 1) (f.continuous_weight δ ε).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (f.weight_nonneg _ _ _)]; exact f.weight_le_one _ _ _)
  -- the rest lives at intermediate distances
  set R : (Fin m → R3) → ℝ := fun x =>
    (1 - BlockMap.weightSum (cl := cl) δ ε x) * cutoffIntegrand hp hT cl β W t ε x with hR
  have hdiff : (∫ x, cutoffIntegrand hp hT cl β W t ε x) -
      ∑ f ∈ N, ∫ x, f.weight δ ε x * cutoffIntegrand hp hT cl β W t ε x = ∫ x, R x := by
    rw [← integral_finsetSum _ fun f _ => hwint f, ← integral_sub hint
      (integrable_finsetSum _ fun f _ => hwint f)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hR, BlockMap.weightSum, sub_mul, one_mul, Finset.sum_mul]
    rfl
  have hRle : |∫ x, R x| ≤ η / 3 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm R).trans ?_
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc ∫⁻ x, ENNReal.ofReal ‖R x‖
          ≤ ∫⁻ x, (intermediateSet cl (2 * δ) ε).indicator
              (fun x => ENNReal.ofReal D * ‖cutoffIntegrand hp hT cl β W t ε x‖ₑ) x := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ intermediateSet cl (2 * δ) ε
            · rw [indicator_of_mem hx, hR, norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
                ofReal_norm (cutoffIntegrand hp hT cl β W t ε x)]
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
              rw [Real.norm_eq_abs, abs_sub_comm]
              exact BlockMap.abs_sum_weight_sub_one_le δ ε x
            · rw [indicator_of_notMem hx, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, norm_le_zero_iff]
              by_cases hd : fderiv ℝ (cutoff cl ε) x = 0
              · simp [hR, cutoffIntegrand, hd, fluxDensity, fluxForm_apply]
              · simp [hR, BlockMap.sum_weight_eq_one hε hδ0 hδ1 hεδ hx hd]
        _ = ENNReal.ofReal D * ∫⁻ x in intermediateSet cl (2 * δ) ε,
              ‖cutoffIntegrand hp hT cl β W t ε x‖ₑ := by
            rw [lintegral_indicator (measurableSet_intermediateSet _ _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (η / 3) := by
            refine (mul_le_mul' le_rfl ((hδle ε hε t ht).trans hδG)).trans (le_of_eq ?_)
            rw [← ENNReal.ofReal_mul hDpos.le]
            congr 1
            field_simp
  rw [Real.dist_eq] at hεs hδf ⊢
  rw [abs_lt] at hεs hδf
  rw [abs_le, ← hdiff] at hRle
  exact abs_lt.2 ⟨by linarith, by linarith⟩

omit hU hdiam hbdd hlim in
/-- The integral of the flux of the cutoff is continuous in the parameter. -/
theorem continuous_integral_cutoffIntegrand {ε : ℝ} (hε : 0 < ε) :
    Continuous fun t => ∫ x, cutoffIntegrand hp hT cl β W t ε x := by
  refine continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun t x => cutoffIntegrand hp hT cl β W t ε x) ?_ hWc.isCompact |>.congr fun t => ?_
  swap
  · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [cutoffIntegrand, image_eq_zero_of_notMem_tsupport hx]
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  show ContinuousAt (fun q : ℝ × (Fin m → R3) =>
    cutoffIntegrand hp hT cl β W q.1 ε q.2) (t, x)
  by_cases hx : x ∈ tsupport W
  swap
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(continuous_snd.tendsto (t, x)).eventually
      (notMem_tsupport_iff_eventuallyEq.1 hx)] with q hq
    simp [cutoffIntegrand, hq]
  by_cases hs : x ∈ separatedSet cl
  · exact (hW.comp continuous_snd).continuousAt.mul
      (continuousAt_fluxDensity hp hT (γ := fun q : ℝ × (Fin m → R3) => (q.1, q.2))
        (fun h hh => hcont h hh t x (hWU hx) hs)
        (((contDiff_cutoff cl ε).continuous_fderiv (by simp)).comp continuous_snd).continuousAt)
  · simp only [separatedSet, mem_ofPred_eq, not_forall] at hs
    obtain ⟨a, b, hab, hcl, heq⟩ := hs
    have h0 : cutoff cl ε =ᶠ[𝓝 x] 0 := cutoff_eventuallyEq_zero hε (c := (a, b))
      ((mem_clusterPairs cl).2 ⟨hab, hcl⟩)
      (by rw [pairVector_apply, not_not.1 heq, sub_self, norm_zero]; exact hε)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(continuous_snd.tendsto (t, x)).eventually (h0.fderiv (𝕜 := ℝ))] with q hq
    simp [cutoffIntegrand, hq, fluxDensity, fluxForm_apply]

open scoped Classical in
/-- **The same after integrating the parameter.** -/
theorem tendsto_intervalIntegral_cutoffIntegrand [Fintype (BlockMap cl)] {a b : ℝ}
    (hab : uIcc a b ⊆ I) :
    Tendsto (fun ε => ∫ t in a..b, ∫ x, cutoffIntegrand hp hT cl β W t ε x) (𝓝[>] 0)
      (𝓝 (∫ t in a..b, ∑ f ∈ Finset.univ.filter (BlockMap.Nontrivial (cl := cl)),
        ∫ q, f.faceDensity hp hT W (γ f) t q)) := by
  obtain ⟨C, hC, -, -, hCle, -⟩ := exists_bound_cutoffIntegrand hp hT hW hWc hdiam hbdd
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C.toReal)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (continuous_integral_cutoffIntegrand hp hT hW hWc hWU hcont hε).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Eventually.of_forall fun t ht => ?_
    refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hC ?_)
    simpa only [ofReal_norm] using hCle ε hε t (hab (uIoc_subset_uIcc ht))
  · exact Eventually.of_forall fun t ht => tendsto_integral_cutoffIntegrand hp hT hU hW hWc hWU
      hdiam hcont hbdd hlim (hab (uIoc_subset_uIcc ht))

end Manifold3.KKT

end
