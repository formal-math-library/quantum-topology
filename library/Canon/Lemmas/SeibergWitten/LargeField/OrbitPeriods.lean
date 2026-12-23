/-
The energy of solutions with a large perturbation bounds the periods of their closed orbits.
-/
import Canon.Lemmas.Manifold.CurveVolume
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Calculus
import Canon.Lemmas.SeibergWitten.LargeField.ClosedOrbits
import Canon.Lemmas.SeibergWitten.LargeField.EnergyDensity
import Canon.Lemmas.SeibergWitten.LargeField.InjectiveArcs
import Canon.Lemmas.SeibergWitten.LargeField.LongArcs
import Canon.Lemmas.SeibergWitten.LargeField.NearVacuum
import Canon.Lemmas.SeibergWitten.LargeField.SolutionArcs
import Canon.Lemmas.SeibergWitten.LargeField.WeakCurvature

/-!
# The energy bounds the periods

Let `α` be the main part of the spinor of solutions with larger and larger perturbations along the
Reeb field `v` of a contact form `l`. The limits of points with `|α|² ≤ 1 / 2` are carried along by
the flow of `v`, and every arc of such limits has at least the energy `4π` times its length. So
these limits lie on closed orbits whose periods are bounded by the energy.

## Main results

* `SeibergWitten.LargeField.exists_period_le`: **the energy bounds the periods.**
* `SeibergWitten.LargeField.exists_forall_notMem_le`: solutions of bounded energy are near vacua off
  the closed orbits of bounded period.
-/

open Set Filter Topology Manifold MeasureTheory Module FurtherProofs.MonopoleKnot MonopoleFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The energy bounds the periods.** -/
theorem exists_period_le
    (hdiv : ∀ y, ∑ i, (frameDeriv e i (fun y => v y i) y + frameDivergence he i y * v y i) = 0)
    {l W : Y → Fin 3 → ℝ} (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hlv : ∀ y, l y ⬝ᵥ v y = 1)
    (hWc : Continuous W) (hW : ∀ U : Set Y, IsOpen U → ∀ x, IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y)
    {E : ℝ} {ι : Type*} {F : Ultrafilter ι} {r : ι → ℝ} (hr : Tendsto r F atTop)
    {x : ι → MonopoleFloer.Field Y} (hx : ∀ i, IsPath he u v b (r i) fun _ => x i)
    (hE : ∀ i, ∫ y, l y ⬝ᵥ (W y - starCurvature he u (x i).1 y) ∂frameVolume e ≤ 4 * Real.pi * E)
    {γ : ℝ → Y} (hγ : IsMIntegralCurve γ fun y => ∑ k, v y k • e k y)
    (h0 : γ 0 ∈ limitSet F fun i => {y | 1 / 2 ≤ 1 - ‖alphaPath he u v (fun _ => x i) 0 y‖ ^ 2}) :
    ∃ τ ∈ Ioc 0 E, γ τ = γ 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  -- the flow
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, ∑ k, v x k • e k x⟩ : TangentBundle (𝓡 3) Y) :=
    .sum_section fun k _ => ((contMDiff_pi_space.1 hv) k).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn he k)
  obtain ⟨Θ, hΘs, hΘ0, hΘ, hΘa, -, -, hΘu⟩ := exists_contMDiff_flow hX isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hx (mem_univ x)).elim
  have hΘc := hΘs.continuous
  have hγΘ (t : ℝ) : γ t = Θ t (γ 0) := hΘu γ (-(|t| + 1)) (|t| + 1)
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ (hγ.isMIntegralCurveOn _) t
      (abs_lt.1 (lt_add_one _))
  by_contra! hne
  set h : ι → Y → ℝ := fun i y => 1 - ‖alphaPath he u v (fun _ => x i) 0 y‖ ^ 2
  set Z := limitSet F fun i => {y | 1 / 2 ≤ h i y}
  -- the flow maps the limits to each other
  have hh (i : ι) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (h i) := contMDiff_const.sub
    ((isSmoothFunctionFamily_norm_sq
      (isSmoothFunctionFamily_alphaPath hdir hv (hx i).smooth)).contMDiff 0)
  have hZ : ∀ q ∈ Z, ∀ t, 0 ≤ t → Θ t q ∈ Z := by
    obtain ⟨κ, hκ, hd⟩ := exists_abs_frameDeriv_le hdir hn hv hv1 hb
    obtain ⟨K, hK, hdec⟩ := exists_forall_one_sub_le hdir hn hv hv1 hb
    refine fun q hq t ht => flow_mem_limitSet hΘc hΘ0 hΘ hΘa hκ hh ?_
      (fun O hO K' hK' hK'c c hc => ?_) hq ht
    · filter_upwards [hr.eventually_ge_atTop κ] with i hi y using (hd _ hi _ (hx i) y).2
    · obtain ⟨R, hR⟩ := hdec O K' hO hK'c.isClosed hK'
      filter_upwards [hr.eventually_ge_atTop R, hr.eventually_ge_atTop (K / c),
        hr.eventually_gt_atTop 0] with i h1 h2 h0 h3 y hy
      obtain ⟨B, hB, -⟩ := exists_slice_le hdir (hx i)
      refine (hR _ h1 _ B (hx i) (fun _ => hB) (fun _ y hy => ?_) 0 y hy).trans
        ((div_le_comm₀ hc h0).1 h2)
      have h4 : 1 - ‖alphaPath he u v (fun _ => x i) 0 y‖ ^ 2 ≤ 1 / 2 := h3 y hy
      change 1 / 2 ≤ ‖alphaPath he u v (fun _ => x i) 0 y‖ ^ 2
      linarith
  -- the energy near short arcs
  set m : ι → Y → ℝ≥0∞ := fun i y => ENNReal.ofReal (r i * h i y)
  have harc {c : ℝ} (hc : c < 4 * Real.pi) : ∃ T > 0, ∀ τ ∈ Ioc 0 T, ∀ q ∈ Z, ∀ U : Set Y,
      IsOpen U → (∀ s ∈ Icc 0 τ, Θ s q ∈ U) → ∀ᶠ i in F,
        ENNReal.ofReal (c * τ) ≤ ∫⁻ y in U, m i y ∂frameVolume e := by
    obtain ⟨T, hT, h1⟩ := exists_le_arc_energy hdir hn hv hv1 hb hΘc hΘ0 hΘ hc
    refine ⟨T, hT, fun τ hτ q hq U hU hqU => ?_⟩
    obtain ⟨O, hO, R, hR⟩ := h1 τ hτ q U hU hqU
    filter_upwards [hq O hO, hr.eventually_ge_atTop R] with i ⟨w, hw, hw'⟩ hi
    have h2 : 1 / 2 ≤ 1 - ‖alphaPath he u v (fun _ => x i) 0 w‖ ^ 2 := hw'
    exact hR _ hi _ (hx i) w hw (by linarith)
  -- the densities
  set D : ι → Y → ℝ := fun i y => l y ⬝ᵥ (W y - starCurvature he u (x i).1 y)
  set M : ι → Y → ℝ := fun i y => max 0 (r i * h i y)
  have hD (i : ι) : Continuous (D i) := by
    have h1 (k : Fin 3) : Continuous fun y => starCurvature he u (x i).1 y k :=
      (contMDiff_starCurvature_family (he := he) hdir (hx i).smooth k).continuous.comp
        (Continuous.prodMk_right (0 : ℝ))
    exact continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hl.continuous).mul
      (((continuous_apply k).comp hWc).sub (h1 k))
  have hM (i : ι) : Continuous (M i) :=
    continuous_const.max (continuous_const.mul (hh i).continuous)
  have hmM (i : ι) (S : Set Y) : ∫⁻ y in S, m i y ∂frameVolume e =
      ENNReal.ofReal (∫ y in S, M i y ∂frameVolume e) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_frameVolume he (hM i)).integrableOn
      (.of_forall fun y => le_max_left _ _)]
    refine lintegral_congr fun y => ?_
    simp only [m, M, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
  -- the limits are a null set
  have hZ0 : frameVolume e Z = 0 := by
    obtain ⟨C, hC, h1⟩ := exists_le_dotProduct_curvature hdir hn hv hv1 hb hl.continuous hlv hWc
      (δ := 1 / 2) (by norm_num) (by norm_num)
    obtain ⟨T, hT, h2⟩ := harc (c := 1) (by linarith [Real.pi_gt_three])
    obtain ⟨P, hP⟩ := exists_finset_arcs (F := (F : Filter ι)) hΘc hΘa h2 hΘ0 hT one_pos
      (M := ENNReal.ofReal (2 * (4 * Real.pi * E + C * (frameVolume e).real univ)))
      ENNReal.ofReal_ne_top (by
        filter_upwards [hr.eventually_ge_atTop C] with i hi
        rw [← setLIntegral_univ, hmM, setIntegral_univ]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 := (integral_mono (((integrable_frameVolume he (hM i)).const_mul (1 - 1 / 2)).sub
          (integrable_const C)) (integrable_frameVolume he (hD i)) (h1 _ hi _ (hx i))).trans (hE i)
        simp only [Pi.sub_apply] at h3
        rw [integral_sub ((integrable_frameVolume he (hM i)).const_mul _) (integrable_const C),
          integral_const_mul, integral_const, smul_eq_mul] at h3
        linarith)
    refine measure_mono_null hP ((measure_biUnion_null_iff P.countable_toSet).2 fun p _ => ?_)
    exact frameVolume_image_Icc_eq_zero (by simp) e (fun t => (hΘ p t).mdifferentiableAt) _ _
  -- a long arc
  obtain ⟨T, hET, hT, hinj⟩ := exists_injOn_flow he hv.continuous hv1 hΘ0 hΘ hΘa (p := γ 0) (E := E)
    fun τ hτ h => hne τ hτ (by rw [hγΘ, h])
  -- the constants
  obtain ⟨η, hη, hη1, hηE⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      4 * Real.pi * E < (1 - η) * ((4 * Real.pi - η) * T) := by
    have h1 : ContinuousAt (fun η : ℝ => (1 - η) * ((4 * Real.pi - η) * T)) 0 := by fun_prop
    have h2 := (h1.eventually_const_lt (u := 4 * Real.pi * E) (by
      have := mul_lt_mul_of_pos_left hET (by positivity : 0 < 4 * Real.pi)
      simpa using this)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨η, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨η, h4.1, h4.2, h3⟩
  set G := (1 - η) * ((4 * Real.pi - η) * T) - 4 * Real.pi * E
  have hG : 0 < G := sub_pos.2 hηE
  obtain ⟨C, hC, hdens⟩ := exists_le_dotProduct_curvature hdir hn hv hv1 hb hl.continuous hlv hWc
    hη hη1
  -- neighbourhoods of the limits
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have : (frameVolume e).OuterRegular := by
    let := TopologicalSpace.metrizableSpaceMetric Y
    infer_instance
  obtain ⟨N, hZN, hN, hNv⟩ := Z.exists_isOpen_lt_of_lt (μ := frameVolume e)
    (ENNReal.ofReal (G / (4 * C))) (by rw [hZ0]; exact ENNReal.ofReal_pos.2 (by positivity))
  have hZc : IsClosed Z := isClosed_limitSet
  obtain ⟨O₂, hO₂, hZO₂, hO₂N⟩ := normal_exists_closure_subset hZc hN hZN
  obtain ⟨O₁, hO₁, hZO₁, hO₁O₂⟩ := normal_exists_closure_subset hZc hO₂ hZO₂
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    hN.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hO₂N)
  -- the energy off the limits
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => (1 - χ y) • l y :=
    (contMDiff_const.sub χ.contMDiff).smul hl
  obtain ⟨B, hB⟩ := exists_abs_integral_curvature_le hdir hn hv hv1 hb hdiv hW
    isClosed_closure.isOpen_compl hO₂.isClosed_compl (compl_subset_compl.2 hO₁O₂) hφ fun y hy => by
      have h1 : χ y = 1 := hχ1 (subset_closure (not_notMem.1 hy))
      rw [h1, sub_self, zero_smul]
  -- the energy near the long arc
  obtain ⟨T₁, hT₁, hT₁'⟩ := harc (c := 4 * Real.pi - η / 2) (by linarith)
  have hlong := eventually_le_of_injOn (F := (F : Filter ι)) hΘc hΘa hT₁' hZ hT₁
    (by linarith [Real.pi_gt_three]) h0 hT hinj hO₂ (fun s hs => hZO₂ (hZ _ h0 s hs.1))
    (c' := 4 * Real.pi - η) (by linarith)
  have hoff : ∀ᶠ i in F, Disjoint O₁ᶜ {y | 1 / 2 ≤ h i y} := eventually_disjoint
    hO₁.isClosed_compl.isCompact (disjoint_compl_left_iff_subset.2 hZO₁)
  have hBr : ∀ᶠ i in F, B / √(r i) < G / 4 :=
    ((Real.tendsto_sqrt_atTop.comp hr).const_div_atTop B).eventually_lt_const (by positivity)
  obtain ⟨i, h1, h2, h3, h4, h5⟩ := (hlong.and (hoff.and (hBr.and
    ((hr.eventually_ge_atTop B).and (hr.eventually_ge_atTop C))))).exists
  have h6 := hB (r i) h4 (x i) (hx i) fun y hy => by
    have h6 : h i y < 1 / 2 := not_le.1 (disjoint_left.1 h2 fun h => hy (subset_closure h))
    simp only [h] at h6
    linarith
  simp only [smul_dotProduct, smul_eq_mul] at h6
  have hχD : Continuous fun y => χ y * D i y := χ.contMDiff.continuous.mul (hD i)
  have hχD' : Continuous fun y => (1 - χ y) * D i y :=
    (continuous_const.sub χ.contMDiff.continuous).mul (hD i)
  have h7 : ∫ y, D i y ∂frameVolume e =
      (∫ y, (1 - χ y) * D i y ∂frameVolume e) + ∫ y, χ y * D i y ∂frameVolume e := by
    rw [← integral_add (integrable_frameVolume he hχD') (integrable_frameVolume he hχD)]
    exact integral_congr_ae (.of_forall fun y => by simp only; ring)
  have h8 : (1 - η) * (∫ y in O₂, M i y ∂frameVolume e) - C * (frameVolume e).real N ≤
      ∫ y, χ y * D i y ∂frameVolume e := by
    have i1 : Integrable (O₂.indicator (M i)) (frameVolume e) :=
      (integrable_frameVolume he (hM i)).indicator hO₂.measurableSet
    have i2 : Integrable (N.indicator fun _ => C) (frameVolume e) :=
      (integrable_const C).indicator hN.measurableSet
    have h9 := integral_mono ((i1.const_mul (1 - η)).sub i2) (integrable_frameVolume he hχD)
      fun y => by
        have h10 := hdens _ h5 _ (hx i) y
        change (1 - η) * M i y - C ≤ D i y at h10
        change (1 - η) * O₂.indicator (M i) y - N.indicator (fun _ => C) y ≤ χ y * D i y
        have h11 : 0 ≤ (1 - η) * M i y := mul_nonneg (by linarith) (le_max_left _ _)
        by_cases hyN : y ∈ N
        · rw [indicator_of_mem hyN]
          by_cases hyO : y ∈ O₂
          · have h12 : χ y = 1 := hχ1 (subset_closure hyO)
            rwa [indicator_of_mem hyO, h12, one_mul]
          · rw [indicator_of_notMem hyO]
            have h12 := hχI y
            have h13 := mul_le_mul_of_nonneg_left (show -C ≤ D i y by linarith) h12.1
            have h14 := mul_le_mul_of_nonneg_right h12.2 hC.le
            linarith
        · have h12 : χ y = 0 := hχ0 hyN
          rw [indicator_of_notMem hyN, indicator_of_notMem fun h => hyN (hO₂N (subset_closure h)),
            h12]
          simp
    simp only [Pi.sub_apply] at h9
    rwa [integral_sub (i1.const_mul _) i2, integral_const_mul, integral_indicator hO₂.measurableSet,
      integral_indicator hN.measurableSet, setIntegral_const, smul_eq_mul, mul_comm _ C] at h9
  have h9 : (4 * Real.pi - η) * T ≤ ∫ y in O₂, M i y ∂frameVolume e := by
    rw [hmM] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun y => le_max_left _ _)).1 h1
  have h10 : C * (frameVolume e).real N ≤ G / 4 := by
    have h11 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNv.le
    rw [ENNReal.toReal_ofReal (by positivity)] at h11
    calc _ ≤ C * (G / (4 * C)) := mul_le_mul_of_nonneg_left h11 hC.le
      _ = _ := by field_simp
  have h11 := mul_le_mul_of_nonneg_left h9 (sub_nonneg.2 hη1.le)
  have h12 := (abs_le.1 h6).1
  have h13 := hE i
  change ∫ y, D i y ∂frameVolume e ≤ _ at h13
  change _ ≤ ∫ y, (1 - χ y) * D i y ∂frameVolume e at h12
  simp only [G] at h3 h10 hG h12
  linarith

include hdir hn hv hv1 hb in
/-- **Solutions of bounded energy are near vacua** off the closed orbits whose periods are at most
the energy. -/
theorem exists_forall_notMem_le {l W : Y → Fin 3 → ℝ}
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hlv : ∀ y, l y ⬝ᵥ v y = 1)
    (hcurl : ∀ y k, frameCurl he (fun i y => l y i) k y = v y k)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y) (E : ℝ) :
    ∃ K : ℝ, ∀ U : Set Y, IsOpen U →
      (∀ γ : ℝ → Y, IsMIntegralCurve γ (fun y => ∑ k, v y k • e k y) → ∀ τ ∈ Ioc 0 E, γ τ = γ 0 →
        γ 0 ∈ U) → ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → ∀ x, IsPath he u v b r (fun _ => x) →
          ∫ y, l y ⬝ᵥ (W y - starCurvature he u x.1 y) ∂frameVolume e ≤ 4 * Real.pi * E →
            ∀ y ∉ U, 1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 ≤ K / r := by
  have hdiv (y : Y) :
      ∑ i, (frameDeriv e i (fun y => v y i) y + frameDivergence he i y * v y i) = 0 := by
    have h1 := FrameHodge.codifferential_frameCurl he hl y
    simpa only [FrameHodge.codifferential, hcurl, neg_eq_zero] using h1
  have hWc : Continuous W := by
    obtain ⟨W', hW', h1⟩ := exists_vacuumCurvature (he := he) hdir hn hv hv1 hdiv
    have h2 : W = W' := funext fun y => by
      obtain ⟨U, hU, hy, x, hx⟩ := exists_isVacuum (he := he) hdir hn hv hv1 hdiv y
      rw [← hW U hU x hx y hy, h1 U hU x hx y hy]
    exact h2 ▸ hW'.continuous
  obtain ⟨K, hK, hdec⟩ := exists_forall_one_sub_le hdir hn hv hv1 hb
  refine ⟨K, fun U hU hγ => ?_⟩
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  -- near a point off `U` the spinor has no zeros
  have key (y : Y) (hy : y ∈ Uᶜ) : ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ ∃ R : ℝ, ∀ r, R ≤ r → ∀ x,
      IsPath he u v b r (fun _ => x) →
        ∫ y, l y ⬝ᵥ (W y - starCurvature he u x.1 y) ∂frameVolume e ≤ 4 * Real.pi * E →
          ∀ w ∈ O, 1 / 2 ≤ ‖alphaPath he u v (fun _ => x) 0 w‖ ^ 2 := by
    obtain ⟨O, hO⟩ := (𝓝 y).exists_antitone_basis
    by_contra! hne
    choose r hr x hx hxE w hw hw' using fun n : ℕ => hne (interior (O n)) isOpen_interior
      (mem_interior_iff_mem_nhds.2 (hO.mem n)) n
    obtain ⟨γ, hγ0, hγy⟩ := exists_isMIntegralCurve_of_compactSpace (I := 𝓡 3)
      (v := fun x => ∑ k, v x k • e k x) (.sum_section fun k _ =>
        ((((contMDiff_pi_space.1 hv) k).of_le (by simp)).smul_section
          ((contMDiff_totalSpace_of_isLocalFrameOn he k).of_le (by simp)))) y
    have hF : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
    obtain ⟨τ, hτ, h⟩ := exists_period_le hdir hn hv hv1 hb hdiv hl hlv hWc hW
      (F := hyperfilter ℕ) ((tendsto_atTop_mono hr tendsto_natCast_atTop_atTop).mono_left hF) hx
      hxE hγy fun U' hU' => by
        have h1 := (hO.tendsto fun n => interior_subset (hw n)).eventually (hγ0 ▸ hU')
        exact (h1.filter_mono hF).mono fun n hn => ⟨w n, hn, by
          show 1 / 2 ≤ 1 - ‖alphaPath he u v (fun _ => x n) 0 (w n)‖ ^ 2
          linarith [hw' n]⟩
    exact hy (hγ0 ▸ hγ γ hγy τ hτ h)
  choose! O hOo hyO R hR using key
  obtain ⟨t, ht, htU⟩ := hU.isClosed_compl.isCompact.elim_nhds_subcover O
    fun y hy => (hOo y hy).mem_nhds (hyO y hy)
  obtain ⟨r₀, hr₀⟩ := hdec (⋃ y ∈ t, O y) Uᶜ (isOpen_biUnion fun y hy => hOo y (ht y hy))
    hU.isClosed_compl htU
  refine ⟨max r₀ (∑ y ∈ t, |R y|), fun r hr x hx hxE y hy => ?_⟩
  obtain ⟨B, hB, -⟩ := exists_slice_le hdir hx
  refine hr₀ r ((le_max_left _ _).trans hr) _ B hx (fun _ => hB) (fun _ w hw => ?_) 0 y hy
  obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 hw
  exact hR p (ht p hp) r ((le_abs_self _).trans ((Finset.single_le_sum (f := fun y => |R y|)
    (fun y _ => abs_nonneg _) hp).trans ((le_max_right _ _).trans hr))) x hx hxE w hwp

end SeibergWitten.LargeField
