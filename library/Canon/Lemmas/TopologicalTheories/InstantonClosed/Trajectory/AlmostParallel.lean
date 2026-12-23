/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.GlobalGauge
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartDeriv
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartNorm
import Mathlib.Algebra.Order.Chebyshev

/-!
# Smoothing of almost parallel functions

Let `L a` be continuous coefficients on a closed framed three-manifold.  A smooth function `u` of
length at most one whose derivatives `u_a` differ from `L a u` little in square mean is near, in
square mean, to a smooth function whose derivatives differ from `L a` of it little in the supremum:
mollified in charts the equation holds up to the oscillation of the coefficients, and the
mollifications have bounded derivatives and are near `u` in square mean, so near each other in the
supremum.  For a gauge transformation that carries one continuous connection almost to another in
square mean this gives one that does so in the supremum.

## Main results

* `FarTopology.InstantonClosed.exists_norm_le_of_integral_sq_le`: bounded derivatives and a small
  square mean give a small supremum.
* `FarTopology.InstantonClosed.exists_norm_deriv_sub_le_of_almostParallel`: the smoothing.
* `FarTopology.InstantonClosed.exists_gauge_of_almostParallel`: the case of gauge transformations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Metric Filter MeasureTheory Module

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- The derivative of a mollification of a function with compact support is the mollification of
the derivative. -/
theorem fderiv_mollify_eq_integral {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {r : ℝ}
    (hr : 0 < r) {U : E → F} (hU : ContDiff ℝ 1 U) (hs : HasCompactSupport U) (z v : E) :
    fderiv ℝ (DiracSystem.mollify μ r U) z v =
      ∫ t, DiracSystem.mollifier μ r t • fderiv ℝ U (z - t) v ∂μ := by
  set L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ with hL
  have hρ : LocallyIntegrable (DiracSystem.mollifier μ r : E → ℝ) μ :=
    (DiracSystem.contDiff_mollifier r).continuous.locallyIntegrable
  have hd := hs.hasFDerivAt_convolution_right L hρ hU z
  have hint : Integrable (fun t => L.precompR E (DiracSystem.mollifier μ r t)
      (fderiv ℝ U (z - t))) μ :=
    (DiracSystem.hasCompactSupport_mollifier hr).convolutionExists_left (L.precompR E)
      (DiracSystem.contDiff_mollifier r).continuous
      (hU.continuous_fderiv one_ne_zero).locallyIntegrable z
  unfold DiracSystem.mollify
  rw [← hL, hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hint]
  simp only [ContinuousLinearMap.precompR_apply, hL]
  rfl

/-- A bound by a sum whose terms have squares at most `Q`. -/
theorem le_mul_one_add_of_le_sum {X Q CV : ℝ} {c z : Fin 3 → ℝ} (hX : 0 ≤ X) (hCV : 0 ≤ CV)
    (hc : ∀ a, 0 ≤ c a) (hz : ∀ a, z a ^ 2 ≤ Q) (hQ : 0 ≤ Q) (h : X ≤ CV * ∑ a, (c a + z a)) :
    X ≤ 3 * CV * (1 + ∑ a, c a) * (1 + Q) ∧
      X ^ 2 ≤ (3 * CV * (1 + ∑ a, c a)) ^ 2 * (1 + Q) := by
  set K := 3 * CV * (1 + ∑ a, c a)
  have hc' : 0 ≤ ∑ a, c a := Finset.sum_nonneg fun a _ => hc a
  have hsq : 1 ≤ Real.sqrt (1 + Q) := Real.one_le_sqrt.2 (by linarith)
  have hb : X ≤ K * Real.sqrt (1 + Q) := by
    refine h.trans ?_
    rw [Finset.sum_add_distrib, show K * Real.sqrt (1 + Q) =
      CV * (3 * (1 + ∑ a, c a) * Real.sqrt (1 + Q)) by simp only [K]; ring]
    refine mul_le_mul_of_nonneg_left ?_ hCV
    have h3 : ∑ a, z a ≤ 3 * Real.sqrt (1 + Q) :=
      (Finset.sum_le_sum fun a _ =>
        Real.le_sqrt_of_sq_le (by linarith [hz a] : z a ^ 2 ≤ 1 + Q)).trans_eq (by simp)
    nlinarith [mul_le_mul_of_nonneg_left hsq hc']
  refine ⟨hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)), ?_⟩
  · nlinarith [Real.sq_sqrt (show 0 ≤ 1 + Q by linarith)]
  · calc X ^ 2 ≤ (K * Real.sqrt (1 + Q)) ^ 2 := pow_le_pow_left₀ hX hb 2
      _ = K ^ 2 * (1 + Q) := by rw [mul_pow, Real.sq_sqrt (by linarith)]

/-- An equation that holds at a point up to `Z` holds with nearby coefficients up to the
oscillation. -/
theorem norm_sub_le_of_oscillation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε K Q m : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) {Φ : E →L[ℝ] ℍ[ℝ]} {v v' : E}
    {A A' : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {p Z : ℍ[ℝ]} (hZ : ‖Z‖ ^ 2 ≤ Q) (hΦ : ‖Φ‖ ≤ K * (1 + Q))
    (hv : ‖v - v'‖ ≤ m) (hA : ‖A - A'‖ ≤ m) (hp : ‖p‖ ≤ 1) (hm₁ : m ≤ 1)
    (hm₂ : m ≤ ε / (8 * (K + 1))) (hZeq : Z = Φ v' - A' p) :
    ‖Φ v - A p‖ ≤ ε / 2 + (K + 8 / ε + 1) * Q := by
  have hQ : 0 ≤ Q := (sq_nonneg _).trans hZ
  rw [show Φ v - A p = Φ (v - v') + (Z - (A - A') p) by
    rw [hZeq, map_sub, sub_apply]; abel]
  have hZ' : ‖Z‖ ≤ ε / 8 + 8 / ε * Q := by
    have : 8 / ε * (ε / 8) = 1 := by field_simp
    have hc : (0 : ℝ) < 8 / ε := by positivity
    have h2 := mul_nonneg hc.le (sq_nonneg (‖Z‖ - ε / 8))
    rw [show 8 / ε * (‖Z‖ - ε / 8) ^ 2 = 8 / ε * ‖Z‖ ^ 2 -
      2 * (8 / ε * (ε / 8)) * ‖Z‖ + 8 / ε * (ε / 8) * (ε / 8) by ring, this] at h2
    linarith [mul_le_mul_of_nonneg_left hZ hc.le, norm_nonneg Z]
  have hmK : K * m ≤ ε / 8 := (mul_le_mul_of_nonneg_left hm₂ hK).trans <| by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hm8 : m ≤ ε / 8 :=
    hm₂.trans (div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith))
  have hfd : ‖Φ (v - v')‖ ≤ K * (1 + Q) * m :=
    (Φ.le_opNorm _).trans (mul_le_mul hΦ hv (norm_nonneg _) (by positivity))
  have hLd : ‖(A - A') p‖ ≤ m :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hp).trans hA)
  refine (norm_add_le _ _).trans ((add_le_add hfd (norm_sub_le _ _)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK hm₁) hQ]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- On a compact set in a chart a linear map is bounded by its values on the fields of the
frame. -/
theorem exists_opNorm_le_chartVectorField (x₀ : M) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsCompact S) (hST : S ⊆ (extChartAt (𝓡 3) x₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S, ∀ Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ],
      ‖Φ‖ ≤ C * ∑ j, ‖Φ (Manifold.chartVectorField (e.toFun j) x₀ y)‖ := by
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn
    ((Manifold.contDiffOn_inverse_frameCoordinateFrame (p := x₀)
      (L := ContinuousLinearEquiv.refl ℝ _) e.isFrame fun y hy => hST hy).continuousOn)
  refine ⟨|D|, abs_nonneg _, fun y hy Φ =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  conv_lhs =>
    rw [← (Manifold.isInvertible_frameCoordinateFrame (p := x₀)
      (L := ContinuousLinearEquiv.refl ℝ _) e.isFrame (hST hy)).self_apply_inverse v,
      Manifold.frameCoordinateFrame_apply, map_sum]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, norm_smul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ j).trans
    ((ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right ((hD y hy).trans (le_abs_self D)) (norm_nonneg v))))
    (norm_nonneg _)

/-- A function of a chart times a cut-off in its domain is smooth, and the product rule holds. -/
theorem contMDiff_smul_comp_extChartAt (x₀ : M) {χ : M → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ)
    (hχs : tsupport χ ⊆ (extChartAt (𝓡 3) x₀).source) {N : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]}
    (hN : ContDiff ℝ ∞ N) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => χ x • N (extChartAt (𝓡 3) x₀ x)) ∧
      ∀ a x, e.deriv a (fun z => χ z • N (extChartAt (𝓡 3) x₀ z)) x =
        Manifold.frameDeriv e.toFun a χ x • N (extChartAt (𝓡 3) x₀ x) +
          χ x • fderiv ℝ N (extChartAt (𝓡 3) x₀ x)
            (Manifold.chartVectorField (e.toFun a) x₀ (extChartAt (𝓡 3) x₀ x)) := by
  set φ := extChartAt (𝓡 3) x₀
  set F := fun x => χ x • N (φ x)
  have hsub : tsupport F ⊆ tsupport χ := tsupport_smul_subset_left χ fun x => N (φ x)
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ F := contMDiff_of_tsupport fun x hx => by
    have hx' := hχs (hsub hx)
    rw [extChartAt_source] at hx'
    exact hχ.contMDiffAt.smul (hN.contDiffAt.comp_contMDiffAt (contMDiffAt_extChartAt' hx'))
  refine ⟨hF, fun a x => ?_⟩
  by_cases hx : x ∈ φ.source
  swap
  · have h0 : x ∉ tsupport χ := fun h => hx (hχs h)
    rw [OrientedFrame.deriv,
      Manifold.frameDeriv_eq_zero_of_notMem_tsupport e.toFun a fun h => h0 (hsub h),
      Manifold.frameDeriv_eq_zero_of_notMem_tsupport e.toFun a h0,
      image_eq_zero_of_notMem_tsupport h0, zero_smul, zero_smul, add_zero]
  have hy := φ.map_source hx
  have hopen := isOpen_extChartAt_target (I := 𝓡 3) x₀
  have hχd : DifferentiableAt ℝ (fun z => χ (φ.symm z)) (φ x) :=
    ((contMDiffOn_iff_contDiffOn.1 (hχ.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (n := ∞) x₀))).differentiableOn (by simp)).differentiableAt
        (hopen.mem_nhds hy)
  have h1 := frameDeriv_eq_fderiv_chart (e := e) hF a x₀ hy
  have h2 := frameDeriv_eq_fderiv_chart (e := e) hχ a x₀ hy
  have hev : (fun z => F (φ.symm z)) =ᶠ[𝓝 (φ x)] fun z => χ (φ.symm z) • N z := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    show χ (φ.symm z) • N (φ (φ.symm z)) = _
    rw [φ.right_inv hz]
  rw [hev.fderiv_eq, fderiv_fun_smul hχd ((hN.differentiable (by simp)) _)] at h1
  have hl : (extChartAt (𝓡 3) x₀).symm (φ x) = x := φ.left_inv hx
  rw [hl] at h1 h2
  rw [OrientedFrame.deriv, h1, h2]
  simp [add_comm, φ]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [CompactSpace M] in
/-- On a compact set in a chart the integrals for the volume of the frame and for Lebesgue measure
bound each other. -/
theorem exists_setIntegral_chart_bounds (x₀ : M) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsCompact S) (hST : S ⊆ (extChartAt (𝓡 3) x₀).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : M → ℝ, ContinuousOn q ((extChartAt (𝓡 3) x₀).symm '' S) →
      (∀ y ∈ S, 0 ≤ q ((extChartAt (𝓡 3) x₀).symm y)) →
      (∫ y in S, q ((extChartAt (𝓡 3) x₀).symm y)
          ∂(finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar) ≤
        C * (∫ x in (extChartAt (𝓡 3) x₀).symm '' S, q x ∂Manifold.frameVolume e.toFun) ∧
      (∫ x in (extChartAt (𝓡 3) x₀).symm '' S, q x ∂Manifold.frameVolume e.toFun) ≤
        C * ∫ y in S, q ((extChartAt (𝓡 3) x₀).symm y)
          ∂(finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set φ := extChartAt (𝓡 3) x₀
  set μ := (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar
  set ρ := fun y => (Manifold.chartDensity e.toFun x₀ y).toReal
  have hρc : ContinuousOn ρ S :=
    (Manifold.contDiffOn_toReal_chartDensity e.isFrame x₀).continuousOn.mono hST
  obtain ⟨m, hm, hmρ⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ S, m ≤ ρ y :=
    hS.exists_forall_le' hρc fun y hy => Manifold.toReal_chartDensity_pos e.isFrame x₀ (hST hy)
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn hρc
  refine ⟨max m⁻¹ (|R| + 1), lt_max_of_lt_right (by positivity), fun q hq hq0 => ?_⟩
  set K := φ.symm '' S
  have hK : IsCompact K :=
    hS.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hST)
  have hKs : K ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact φ.map_target (hST hy)
  have h := (Manifold.SobolevEmbedding.integral_eq_integral_chart e.isFrame x₀
    ((hq.integrableOn_compact hK).integrable_indicator hK.measurableSet)
    fun x hx => indicator_of_notMem (fun h => hx (by simpa [φ] using hKs h)) q).2
  rw [integral_indicator hK.measurableSet, setIntegral_congr_fun
    (g := S.indicator fun y => ρ y * q (φ.symm y))
    (Manifold.measurableSet_extChartAt_target (𝓡 3) x₀) (fun y hy => by
      by_cases hyS : y ∈ S
      · rw [indicator_of_mem hyS, indicator_of_mem (show (extChartAt (𝓡 3) x₀).symm y ∈ K from
          mem_image_of_mem _ hyS), smul_eq_mul]
      · rw [indicator_of_notMem hyS, indicator_of_notMem, smul_zero]
        rintro ⟨z, hz, hzy⟩
        exact hyS (φ.symm.injOn (hST hz) hy hzy ▸ hz)),
    setIntegral_indicator hS.measurableSet, inter_eq_right.2 hST] at h
  have hqc : ContinuousOn (fun y => q (φ.symm y)) S :=
    hq.comp ((continuousOn_extChartAt_symm x₀).mono hST) (mapsTo_image _ _)
  have hqi := hqc.integrableOn_compact (μ := μ) hS
  have hρi := (hρc.mul hqc).integrableOn_compact (μ := μ) hS
  have h0 : 0 ≤ ∫ y in S, q (φ.symm y) ∂μ := setIntegral_nonneg hS.measurableSet hq0
  have h1 : m * ∫ y in S, q (φ.symm y) ∂μ ≤ ∫ x in K, q x ∂Manifold.frameVolume e.toFun := by
    rw [h, ← integral_const_mul]
    exact setIntegral_mono_on (hqi.const_mul m) hρi hS.measurableSet fun y hy =>
      mul_le_mul_of_nonneg_right (hmρ y hy) (hq0 y hy)
  constructor
  · refine ((le_div_iff₀' hm).2 h1).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) ((mul_nonneg hm.le h0).trans h1)
  · rw [h, ← integral_const_mul]
    exact setIntegral_mono_on hρi (hqi.const_mul _) hS.measurableSet fun y hy =>
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hR y hy).trans
        (((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one)).trans (le_max_right _ _))))
          (hq0 y hy)

omit [T2Space M] in
/-- **A small square mean and bounded derivatives give a small supremum.** -/
theorem exists_norm_le_of_integral_sq_le (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ η > 0, ∀ f : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      (∀ j x, ‖e.deriv j f x‖ ≤ C) →
      ∫ x, ‖f x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ η → ∀ x, ‖f x‖ ≤ a := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  set μ := Manifold.frameVolume e.toFun
  choose W hW hWg using fun p : M =>
    exists_nhds_dist_lt (e := e) isOpen_univ (mem_univ p) C (show (0 : ℝ) < a / 4 by positivity)
  choose O hOW hOo hOp using fun p => mem_nhds_iff.1 (hW p)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover O fun p => (hOo p).mem_nhds (hOp p)
  have hpos : ∀ p, 0 < μ.real (O p) := fun p =>
    ENNReal.toReal_pos ((hOo p).measure_pos _ ⟨p, hOp p⟩).ne' (measure_ne_top _ _)
  obtain ⟨v, hv, hvt⟩ : ∃ v > 0, ∀ p ∈ t, v ≤ μ.real (O p) := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨p, -, hp⟩ := t.exists_min_image (fun p => μ.real (O p)) hne
      exact ⟨_, hpos p, hp⟩
  refine ⟨(a / 4) ^ 2 * v, by positivity, fun f hf hfC hint x => not_lt.1 fun hx => ?_⟩
  obtain ⟨p, hp, hxp⟩ : ∃ p ∈ t, x ∈ O p := by
    have hx' : x ∈ (⊤ : Set M) := trivial
    rw [← ht] at hx'
    simpa using hx'
  have hd : ∀ z ∈ O p, dist (f p) (f z) < a / 4 := fun z hz =>
    hWg p f hf.contMDiffOn (fun j z _ => hfC j z) z (hOW p hz)
  have hlow : ∀ z ∈ O p, (a / 2) ^ 2 ≤ ‖f z‖ ^ 2 := fun z hz => by
    have h1 := dist_triangle_left (f z) (f x) (f p)
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (f x) (f z)
    rw [norm_sub_rev] at h2
    exact pow_le_pow_left₀ (by positivity) (by linarith [hd z hz, hd x hxp]) 2
  have hi : Integrable (fun z => ‖f z‖ ^ 2) μ :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : (a / 2) ^ 2 * μ.real (O p) ≤ ∫ z, ‖f z‖ ^ 2 ∂μ :=
    (setIntegral_ge_of_const_le_real (hOo p).measurableSet (measure_ne_top _ _) hlow
      hi.integrableOn).trans
        (setIntegral_le_integral hi (Eventually.of_forall fun z => sq_nonneg _))
  nlinarith [hvt p hp, mul_pos (sq_pos_of_pos ha) hv]

variable {L : Fin 3 → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hL : ∀ a, Continuous (L a))

include hL

set_option backward.isDefEq.respectTransparency false in
/-- **The smoothing in one chart.** -/
theorem exists_chartSmoothing (x₀ : M) :
    ∃ R > 0, closedBall (extChartAt (𝓡 3) x₀ x₀) R ⊆ (extChartAt (𝓡 3) x₀).target ∧
      ∀ ε > 0, ∃ η > 0, ∀ u : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → (∀ x, ‖u x‖ ≤ 1) →
        (∫ x, ∑ a, ‖e.deriv a u x - L a x (u x)‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ η) →
        ∃ N : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ], ContDiff ℝ ∞ N ∧ (∀ z, ‖N z‖ ≤ 1) ∧
          (∀ a, ∀ z ∈ closedBall (extChartAt (𝓡 3) x₀ x₀) R,
            ‖fderiv ℝ N z (Manifold.chartVectorField (e.toFun a) x₀ z) -
              L a ((extChartAt (𝓡 3) x₀).symm z) (N z)‖ ≤ ε) ∧
          ∫ x in (extChartAt (𝓡 3) x₀).symm '' closedBall (extChartAt (𝓡 3) x₀ x₀) R,
            ‖N (extChartAt (𝓡 3) x₀ x) - u x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ ε := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set φ := extChartAt (𝓡 3) x₀
  set z₀ := φ x₀
  set μ := (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar
  set V := fun a => Manifold.chartVectorField (e.toFun a) x₀
  have hT := isOpen_extChartAt_target (I := 𝓡 3) x₀
  obtain ⟨s, hs, hsT⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hT.mem_nhds (mem_extChartAt_target (I := 𝓡 3) x₀))
  obtain ⟨R, hR, h3T⟩ : ∃ R > 0, closedBall z₀ (3 * R) ⊆ φ.target :=
    ⟨s / 3, by positivity, by rwa [mul_div_cancel₀ s (by norm_num : (3 : ℝ) ≠ 0)]⟩
  have h2T : closedBall z₀ (2 * R) ⊆ φ.target :=
    (closedBall_subset_closedBall (by linarith)).trans h3T
  have h1T : closedBall z₀ R ⊆ φ.target :=
    (closedBall_subset_closedBall (by linarith)).trans h3T
  refine ⟨R, hR, h1T, ?_⟩
  -- the constants
  set b : ContDiffBump z₀ := ⟨2 * R, 3 * R, by linarith, by linarith⟩
  have hbs : tsupport b ⊆ φ.target := by rw [b.tsupport_eq]; exact h3T
  have hVc : ∀ a, ContinuousOn (V a) φ.target := fun a =>
    (Manifold.contDiffOn_chartVectorField
      (Manifold.contMDiff_totalSpace_of_isLocalFrameOn e.isFrame a) x₀).continuousOn
  obtain ⟨CV, hCV0, hCV⟩ := exists_opNorm_le_chartVectorField e x₀ (isCompact_closedBall z₀ (3 * R))
    h3T
  choose Cb hCb using fun a => (isCompact_closedBall z₀ (3 * R)).exists_bound_of_continuousOn
    (((b.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)).continuousOn.clm_apply
      ((hVc a).mono h3T))
  choose CL hCL using fun a => isCompact_univ.exists_bound_of_continuousOn
    (f := L a) (E := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (hL a).continuousOn
  obtain ⟨C₁, hC₁, hC₁'⟩ :=
    exists_setIntegral_chart_bounds e x₀ (isCompact_closedBall z₀ R) h1T
  obtain ⟨C₃, hC₃, hC₃'⟩ :=
    exists_setIntegral_chart_bounds e x₀ (isCompact_closedBall z₀ (3 * R)) h3T
  -- a bound of the derivative of the cut off reading
  set K : ℝ := 3 * CV * (1 + ∑ a, (|Cb a| + |CL a|))
  have hSig : 0 ≤ ∑ a, (|Cb a| + |CL a|) := Finset.sum_nonneg fun a _ => by positivity
  have hK : 0 ≤ K := by positivity
  intro ε hε
  set om := min 1 (ε / (8 * (K + 1)))
  have hom : 0 < om := lt_min one_pos (by positivity)
  obtain ⟨r₀, hr₀, hr₀u⟩ : ∃ r₀ > 0, ∀ a, ∀ y ∈ closedBall z₀ (2 * R),
      ∀ w ∈ closedBall z₀ (2 * R), dist y w < r₀ →
        ‖V a y - V a w‖ ≤ om ∧ ‖L a (φ.symm y) - L a (φ.symm w)‖ ≤ om := by
    choose d hd hdu using fun a => Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall z₀ (2 * R)).uniformContinuousOn_of_continuous
        ((hVc a).mono h2T)) om hom
    choose d' hd' hdu' using fun a =>
      (Metric.uniformContinuousOn_iff (α := EuclideanSpace ℝ (Fin 3)) (β := ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (f := fun y => L a (φ.symm y)) (s := closedBall z₀ (2 * R))).1
          ((isCompact_closedBall z₀ (2 * R)).uniformContinuousOn_of_continuous
            ((hL a).comp_continuousOn ((continuousOn_extChartAt_symm x₀).mono h2T))) om hom
    refine ⟨min (min (min (d 0) (d 1)) (d 2)) (min (min (d' 0) (d' 1)) (d' 2)),
      lt_min (lt_min (lt_min (hd 0) (hd 1)) (hd 2)) (lt_min (lt_min (hd' 0) (hd' 1)) (hd' 2)),
      fun a y hy w hw h => ?_⟩
    simp only [lt_min_iff] at h
    have h1 : dist y w < d a ∧ dist y w < d' a := by fin_cases a <;> tauto
    exact ⟨(dist_eq_norm (V a y) _).symm.trans_le (hdu a y hy w hw h1.1).le,
      (dist_eq_norm (L a (φ.symm y)) _).symm.trans_le (hdu' a y hy w hw h1.2).le⟩
  set P : ℝ := K ^ 2 * (μ.real (closedBall z₀ (3 * R)) + C₃) + 1
  have hP : 0 < P := by positivity
  set r := min (min R r₀) (min 1 (ε / (C₁ * P)))
  have hr : 0 < r := lt_min (lt_min hR hr₀) (lt_min one_pos (by positivity))
  obtain ⟨Bρ, hBρ⟩ := (DiracSystem.hasCompactSupport_mollifier (μ := μ) hr).exists_bound_of_continuous
    (DiracSystem.contDiff_mollifier r).continuous
  set D : ℝ := (K + 8 / ε + 1) * |Bρ| * C₃
  refine ⟨min 1 (ε / (2 * (D + 1))), lt_min one_pos (by positivity), fun u hu hu1 hint => ?_⟩
  set U := fun z => b z • u (φ.symm z)
  have huc : ContDiffOn ℝ ∞ (fun z => u (φ.symm z)) φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) x₀))
  have hU : ContDiff ℝ ∞ U := DiracSystem.contDiff_smul_of_contDiffOn hT b.contDiff hbs huc
  have hUs : HasCompactSupport U := b.hasCompactSupport.smul_right
  have hU1 : ∀ z, ‖U z‖ ≤ 1 := fun z => by
    rw [norm_smul, Real.norm_of_nonneg b.nonneg]
    exact mul_le_one₀ b.le_one (norm_nonneg _) (hu1 _)
  set N := DiracSystem.mollify μ r U
  set ρ := (DiracSystem.mollifier μ r : EuclideanSpace ℝ (Fin 3) → ℝ)
  have hρ0 : ∀ t, 0 ≤ ρ t := fun t => DiracSystem.mollifier_nonneg hr t
  have hρc : Continuous ρ := (DiracSystem.contDiff_mollifier r).continuous
  have hρi : Integrable ρ μ :=
    hρc.integrable_of_hasCompactSupport (DiracSystem.hasCompactSupport_mollifier hr)
  have hρF : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {g : EuclideanSpace ℝ (Fin 3) → G}, Continuous g → Integrable (fun t => ρ t • g t) μ :=
    fun hg => (hρc.smul hg).integrable_of_hasCompactSupport
      (DiracSystem.hasCompactSupport_mollifier hr).smul_right
  -- the defect read in the chart
  set q := fun x => ∑ a, ‖e.deriv a u x - L a x (u x)‖ ^ 2
  set Z := fun a y => e.deriv a u (φ.symm y) - L a (φ.symm y) (u (φ.symm y))
  have hq0 : ∀ x, 0 ≤ q x := fun x => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hqc : Continuous q := continuous_finsetSum _ fun a _ =>
    (((e.contMDiff_deriv a hu).continuous.sub ((hL a).clm_apply hu.continuous)).norm.pow 2)
  have hZq : ∀ a y, ‖Z a y‖ ^ 2 ≤ q (φ.symm y) := fun a y =>
    Finset.single_le_sum (f := fun a => ‖e.deriv a u (φ.symm y) - L a _ (u (φ.symm y))‖ ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ a)
  have hqi : ∫ y in closedBall z₀ (3 * R), q (φ.symm y) ∂μ ≤ C₃ * min 1 (ε / (2 * (D + 1))) :=
    (hC₃' q hqc.continuousOn fun y _ => hq0 _).1.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral (hqc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall hq0)).trans hint) hC₃.le)
  have hsplit : ∀ a y, e.deriv a u (φ.symm y) = L a (φ.symm y) (u (φ.symm y)) + Z a y :=
    fun a y => (add_sub_cancel _ _).symm
  have hUV : ∀ a, ∀ y ∈ φ.target, fderiv ℝ U y (V a y) =
      fderiv ℝ b y (V a y) • u (φ.symm y) + b y • e.deriv a u (φ.symm y) := fun a y hy => by
    rw [fderiv_fun_smul ((b.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) y)
        ((huc.differentiableOn (by simp)).differentiableAt (hT.mem_nhds hy)),
      OrientedFrame.deriv, frameDeriv_eq_fderiv_chart (e := e) hu a x₀ hy]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, V, φ]
    exact add_comm _ _
  have hdU : ∀ y ∈ closedBall z₀ (3 * R),
      ‖fderiv ℝ U y‖ ≤ CV * ∑ a, (|Cb a| + |CL a| + ‖Z a y‖) := fun y hy => by
    refine (hCV y hy _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hCV0)
    change ‖fderiv ℝ U y (V a y)‖ ≤ _
    rw [hUV a y (h3T hy), add_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hu1 _)).trans
        ((hCb a y hy).trans (le_abs_self _))
    · rw [norm_smul, Real.norm_of_nonneg b.nonneg, hsplit]
      refine (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans
        ((norm_add_le _ _).trans (add_le_add ?_ le_rfl))
      exact ((L a _).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hu1 _)).trans
        ((hCL a _ trivial).trans (le_abs_self _)))
  have hdUq : ∀ y ∈ closedBall z₀ (3 * R), ‖fderiv ℝ U y‖ ≤ K * (1 + q (φ.symm y)) ∧
      ‖fderiv ℝ U y‖ ^ 2 ≤ K ^ 2 * (1 + q (φ.symm y)) := fun y hy =>
    le_mul_one_add_of_le_sum (norm_nonneg (E := EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]) _) hCV0 (fun a => by positivity) (fun a => hZq a y)
      (hq0 _) (hdU y hy)
  have hU2 : ∀ y ∈ ball z₀ (2 * R), U y = u (φ.symm y) ∧
      ∀ a, fderiv ℝ U y (V a y) = e.deriv a u (φ.symm y) := fun y hy => by
    have hb1 := b.eventuallyEq_one_of_mem_ball hy
    refine ⟨by simp [U, b.one_of_mem_closedBall (ball_subset_closedBall hy)], fun a => ?_⟩
    rw [hUV a y (h2T (ball_subset_closedBall hy)), hb1.fderiv_eq,
      b.one_of_mem_closedBall (ball_subset_closedBall hy)]
    simp
  refine ⟨N, DiracSystem.contDiff_mollify hr hU.continuous.locallyIntegrable, fun z => ?_,
    fun a z hz => ?_, ?_⟩
  · refine (norm_integral_le_integral_norm _).trans
      (le_trans (integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hρi
        (Eventually.of_forall fun t => ?_)) (DiracSystem.integral_mollifier hr).le)
    simp only [ContinuousLinearMap.lsmul_apply, norm_smul,
      Real.norm_of_nonneg (DiracSystem.mollifier_nonneg (μ := μ) hr t)]
    exact mul_le_of_le_one_right (hρ0 t) (hU1 _)
  · -- the equation up to the oscillation
    have hUd : Continuous fun t => fderiv ℝ U (z - t) (V a z) :=
      ((hU.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const
    have hUL : Continuous fun t => L a (φ.symm z) (U (z - t)) :=
      (L a _).continuous.comp (hU.continuous.comp (continuous_const.sub continuous_id))
    have hUt : Continuous fun t => U (z - t) :=
      hU.continuous.comp (continuous_const.sub continuous_id)
    have hsub : fderiv ℝ N z (V a z) - L a (φ.symm z) (N z) =
        ∫ t, ρ t • (fderiv ℝ U (z - t) (V a z) - L a (φ.symm z) (U (z - t))) ∂μ := by
      rw [fderiv_mollify_eq_integral hr (hU.of_le (by simp)) hUs,
        show N z = ∫ t, ρ t • U (z - t) ∂μ from DiracSystem.mollify_apply r U z,
        ← (L a (φ.symm z)).integral_comp_comm (hρF hUt)]
      simp only [map_smul]
      rw [← integral_sub (hρF hUd) (hρF hUL)]
      simp only [smul_sub, ρ]
    set Q := (closedBall z₀ (3 * R)).indicator fun w => q (φ.symm w)
    have hQi : Integrable Q μ := (integrable_indicator_iff measurableSet_closedBall).2
      (((hqc.comp_continuousOn (continuousOn_extChartAt_symm x₀)).mono h3T).integrableOn_compact
        (isCompact_closedBall _ _))
    have hbd : ∀ t, ‖ρ t • (fderiv ℝ U (z - t) (V a z) - L a (φ.symm z) (U (z - t)))‖ ≤
        ρ t * (ε / 2) + (K + 8 / ε + 1) * |Bρ| * Q (z - t) := fun t => by
      have hQ0 : 0 ≤ Q (z - t) := indicator_nonneg (fun w _ => hq0 _) _
      rcases le_or_gt r ‖t‖ with ht | ht
      · simp only [ρ, DiracSystem.mollifier_eq_zero hr ht, zero_smul, norm_zero, zero_mul, zero_add]
        positivity
      set w := z - t with hw
      have hzw : dist z w = ‖t‖ := by rw [dist_eq_norm, hw, sub_sub_cancel]
      have hr' := le_min_iff.1 (le_refl r)
      have hwb : w ∈ ball z₀ (2 * R) := mem_ball.2 <| by
        have := dist_triangle w z z₀
        rw [dist_comm w z, hzw] at this
        linarith [mem_closedBall.1 hz, (le_min_iff.1 hr'.1).1]
      have hwd := hdUq w (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hwb))
      obtain ⟨hV, hLw⟩ := hr₀u a z (closedBall_subset_closedBall (by linarith) hz) w
        (ball_subset_closedBall hwb) (hzw ▸ ht.trans_le (le_min_iff.1 hr'.1).2)
      obtain ⟨hUw, hUdw⟩ := hU2 w hwb
      rw [norm_smul, Real.norm_of_nonneg (hρ0 t),
        show Q w = q (φ.symm w) from indicator_of_mem
          (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hwb)) _]
      set Q' := q (φ.symm w)
      have hQ' : 0 ≤ Q' := hq0 _
      have hg : ‖fderiv ℝ U w (V a z) - L a (φ.symm z) (U w)‖ ≤
          ε / 2 + (K + 8 / ε + 1) * Q' :=
        norm_sub_le_of_oscillation hε hK (hZq a w) hwd.1 hV hLw (hU1 w)
          (min_le_left _ _) (min_le_right _ _)
          (show Z a w = fderiv ℝ U w (V a w) - L a (φ.symm w) (U w) by rw [hUdw, hUw])
      refine (mul_le_mul_of_nonneg_left hg (hρ0 t)).trans ?_
      rw [mul_add]
      refine add_le_add le_rfl ?_
      rw [mul_comm (ρ t), mul_right_comm _ |Bρ|]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hBρ t).trans (le_abs_self _)))
        (by positivity)
    change ‖fderiv ℝ N z (V a z) - _‖ ≤ ε
    rw [hsub]
    have hi1 : Integrable (fun t => ρ t * (ε / 2)) μ := hρi.mul_const _
    have hi2 : Integrable (fun t => (K + 8 / ε + 1) * |Bρ| * Q (z - t)) μ :=
      (hQi.comp_sub_left z).const_mul _
    refine (norm_integral_le_of_norm_le (hi1.add hi2) (Eventually.of_forall hbd)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hi1 hi2, integral_mul_const, DiracSystem.integral_mollifier hr, one_mul,
      integral_const_mul, integral_sub_left_eq_self Q μ z,
      integral_indicator measurableSet_closedBall]
    have h2 := (mul_le_mul_of_nonneg_left hqi
      (show 0 ≤ (K + 8 / ε + 1) * |Bρ| by positivity)).trans_eq
        (show _ = D * min 1 (ε / (2 * (D + 1))) by simp only [D]; ring)
    have h3 : D * min 1 (ε / (2 * (D + 1))) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans <| by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
    linarith
  · -- the square mean distance
    set S := closedBall z₀ R
    have hNc : ContinuousOn (fun x => ‖N (φ x) - u x‖ ^ 2) (φ.symm '' S) := by
      refine (((DiracSystem.contDiff_mollify hr hU.continuous.locallyIntegrable).continuous.comp_continuousOn
        ((continuousOn_extChartAt x₀).mono ?_)).sub hu.continuous.continuousOn).norm.pow 2
      rintro _ ⟨y, hy, rfl⟩
      exact φ.map_target (h1T hy)
    refine ((hC₁' _ hNc fun y _ => sq_nonneg _).2).trans ?_
    rw [setIntegral_congr_fun measurableSet_closedBall
      (g := fun y => ‖N y - U y‖ ^ 2) fun y hy => by
        show ‖N (φ (φ.symm y)) - u (φ.symm y)‖ ^ 2 = ‖N y - U y‖ ^ 2
        rw [φ.right_inv (h1T hy), (hU2 y (closedBall_subset_ball (by linarith) hy)).1]]
    have hL2 := DiracSystem.integral_norm_sq_mollify_sub_le (μ := μ) hr (hU.of_le (by simp)) hUs
    have hint2 : Integrable (fun y => ‖N y - U y‖ ^ 2) μ := by
      have hm : MemLp U 2 μ := hU.continuous.memLp_of_hasCompactSupport hUs
      exact (memLp_two_iff_integrable_sq_norm ((DiracSystem.memLp_mollify hr hm).1.1.sub hm.1)).1
        ((DiracSystem.memLp_mollify hr hm).1.sub hm)
    have hdU2 : ∫ y, ‖fderiv ℝ U y‖ ^ 2 ∂μ ≤ P := by
      have hi : IntegrableOn (fun y => q (φ.symm y)) (closedBall z₀ (3 * R)) μ :=
        ((hqc.comp_continuousOn (continuousOn_extChartAt_symm x₀)).mono h3T).integrableOn_compact
          (isCompact_closedBall _ _)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall z₀ (3 * R))
        fun y hy => by
          rw [fderiv_of_notMem_tsupport ℝ fun h => hy ((tsupport_smul_subset_left _ _).trans
            b.tsupport_eq.le h)]
          rw [ContinuousLinearMap.opNorm_zero, zero_pow two_ne_zero]]
      have hc : IntegrableOn (fun _ => (1 : ℝ)) (closedBall z₀ (3 * R)) μ :=
        integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
      refine (setIntegral_mono_on (((hU.continuous_fderiv (by simp)).norm.pow 2).continuousOn
        |>.integrableOn_compact (isCompact_closedBall _ _))
        ((hc.add hi).const_mul _)
          measurableSet_closedBall fun y hy => (hdUq y hy).2).trans ?_
      simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add hc hi, setIntegral_const, smul_eq_mul, mul_one]
      refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hqi.trans
        (mul_le_of_le_one_right hC₃.le (min_le_left _ _)))) (sq_nonneg K)).trans ?_
      simp only [P]
      linarith
    have hr2 : r ^ 2 ≤ ε / (C₁ * P) := by
      have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hr3 : r ≤ ε / (C₁ * P) := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith
    refine (mul_le_mul_of_nonneg_left (((setIntegral_le_integral hint2
      (Eventually.of_forall fun y => sq_nonneg _)).trans hL2).trans
        (mul_le_mul hr2 hdU2 (integral_nonneg fun y => sq_nonneg _) (by positivity))) hC₁.le).trans ?_
    exact le_of_eq (by field_simp)

set_option backward.isDefEq.respectTransparency false in
/-- **The smoothing.**  A function that is almost parallel in square mean is near in square mean
to one that is almost parallel in the supremum. -/
theorem exists_norm_deriv_sub_le_of_almostParallel {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ u : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → (∀ x, ‖u x‖ ≤ 1) →
      (∫ x, ∑ a, ‖e.deriv a u x - L a x (u x)‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ η) →
      ∃ w : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ (∀ x, ‖w x‖ ≤ 1) ∧
        (∀ a x, ‖e.deriv a w x - L a x (w x)‖ ≤ ε) ∧
        ∫ x, ‖w x - u x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ ε := by
  classical
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set μ := Manifold.frameVolume e.toFun
  choose R hR hRT hsm using fun p : M => exists_chartSmoothing e hL p
  set K := fun p : M => (extChartAt (𝓡 3) p).symm '' closedBall (extChartAt (𝓡 3) p p) (R p)
  have hKc : ∀ p, IsCompact (K p) := fun p => (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono (hRT p))
  have hKs : ∀ p, K p ⊆ (extChartAt (𝓡 3) p).source := by
    rintro p _ ⟨y, hy, rfl⟩
    exact (extChartAt (𝓡 3) p).map_target (hRT p hy)
  set O := fun p : M => (extChartAt (𝓡 3) p).source ∩
    extChartAt (𝓡 3) p ⁻¹' ball (extChartAt (𝓡 3) p p) (R p)
  have hOo : ∀ p, IsOpen (O p) := fun p =>
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  have hOK : ∀ p, O p ⊆ K p := fun p x hx =>
    ⟨_, ball_subset_closedBall hx.2, (extChartAt (𝓡 3) p).left_inv hx.1⟩
  have hmem : ∀ p, ∀ x ∈ K p, extChartAt (𝓡 3) p x ∈ closedBall (extChartAt (𝓡 3) p p) (R p) ∧
      (extChartAt (𝓡 3) p).symm (extChartAt (𝓡 3) p x) = x := by
    rintro p _ ⟨y, hy, rfl⟩
    rw [(extChartAt (𝓡 3) p).right_inv (hRT p hy)]
    exact ⟨hy, rfl⟩
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover O fun p =>
    (hOo p).mem_nhds ⟨mem_extChartAt_source p, mem_ball_self (hR p)⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 3) isClosed_univ
    (fun p : t => O p) (fun p => hOo p) fun x _ => by
      have hx : x ∈ (⊤ : Set M) := trivial
      rw [← ht] at hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩
  -- cut-offs equal to one on the supports
  have hθ : ∀ p : t, ∃ θ : C^∞⟮𝓡 3, M; 𝓘(ℝ), ℝ⟯, (∀ x ∈ tsupport (χ p), θ x = 1) ∧
      tsupport θ ⊆ K p ∧ ∀ x, θ x ∈ Icc 0 1 := fun p => by
    obtain ⟨θ, hθ1, hθ0, hθI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
      (n := (⊤ : ℕ∞)) (t := K p) (isClosed_tsupport (χ p))
      ((hχ p).trans (interior_maximal (hOK p) (hOo p)))
    exact ⟨θ, fun x hx => hθ1.self_of_nhdsSet x hx, closure_minimal
      (fun x hx => by_contra fun h => hx (hθ0 x h)) (hKc p).isClosed, hθI⟩
  choose θ hθ1 hθK hθI using hθ
  choose Cθ hCθ using fun p : t => isCompact_univ.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun a _ =>
      (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun a) (θ p).contMDiff).continuous.norm
        ).continuousOn
  choose Cχ hCχ using fun p : t => isCompact_univ.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun a _ =>
      (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun a) (χ p).contMDiff).continuous.norm
        ).continuousOn
  choose CL hCL using fun a => isCompact_univ.exists_bound_of_continuousOn
    (f := L a) (E := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (hL a).continuousOn
  have hdle : ∀ (f : Fin 3 → ℝ) (a : Fin 3), ‖f a‖ ≤ ‖∑ b, ‖f b‖‖ := fun f a => by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun b _ => norm_nonneg (f b))]
    exact Finset.single_le_sum (fun b _ => norm_nonneg (f b)) (Finset.mem_univ a)
  set CP : ℝ := ∑ p, |Cθ p| + ∑ a, |CL a| + 1
  set a₀ : ℝ := ε / (2 * (∑ p, |Cχ p| + 1))
  have hSχ : 0 ≤ ∑ p : t, |Cχ p| := Finset.sum_nonneg fun p _ => abs_nonneg _
  have ha₀ : 0 < a₀ := by positivity
  obtain ⟨η₁, hη₁, hsup⟩ := exists_norm_le_of_integral_sq_le e (4 * CP) ha₀
  set n : ℝ := (Fintype.card t : ℝ)
  set δ := min (min (ε / 2) 1) (min (η₁ / 4) (ε / (n ^ 2 + 1)))
  have hδ : 0 < δ := lt_min (lt_min (by positivity) one_pos) (lt_min (by positivity) (by positivity))
  choose η hη hloc using fun p : t => hsm p δ hδ
  have hSη : ∀ p, 1 / η p ≤ ∑ q, 1 / η q := fun p =>
    Finset.single_le_sum (fun q _ => (one_div_pos.2 (hη q)).le) (Finset.mem_univ p)
  have hSη0 : 0 ≤ ∑ q : t, 1 / η q := Finset.sum_nonneg fun q _ => (one_div_pos.2 (hη q)).le
  refine ⟨(∑ q, 1 / η q + 1)⁻¹, by positivity, fun u hu hu1 hint => ?_⟩
  choose N hN hN1 hNd hNu using fun p => hloc p u hu hu1 (hint.trans (by
    rw [inv_le_comm₀ (by positivity) (hη p), ← one_div]
    linarith [hSη p]))
  set Q := fun (p : t) x => χ p x • N p (extChartAt (𝓡 3) (p : M) x)
  set Pθ := fun (p : t) x => θ p x • N p (extChartAt (𝓡 3) (p : M) x)
  have hQ := fun p : t => contMDiff_smul_comp_extChartAt e (p : M) (χ p).contMDiff
    (((hχ p).trans (hOK p)).trans (hKs p)) (hN p)
  have hPθ := fun p : t => contMDiff_smul_comp_extChartAt e (p : M) (θ p).contMDiff
    ((hθK p).trans (hKs p)) (hN p)
  have hDN : ∀ (p : t) a, ∀ x ∈ K p, ‖fderiv ℝ (N p) (extChartAt (𝓡 3) (p : M) x)
      (Manifold.chartVectorField (e.toFun a) (p : M) (extChartAt (𝓡 3) (p : M) x)) -
        L a x (N p (extChartAt (𝓡 3) (p : M) x))‖ ≤ δ := fun p a x hx => by
    have h := hNd p a _ (hmem p x hx).1
    rwa [(hmem p x hx).2] at h
  -- the cut off pieces have bounded derivatives
  have hPd : ∀ (p : t) a x, ‖e.deriv a (Pθ p) x‖ ≤ CP := fun p a x => by
    rw [(hPθ p).2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hθI p x).1]
    have h1 : ‖Manifold.frameDeriv e.toFun a (θ p) x‖ ≤ ∑ q, |Cθ q| :=
      ((hdle (fun b => Manifold.frameDeriv e.toFun b (θ p) x) a).trans (hCθ p x trivial)).trans
        ((le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (Cθ q))
          (Finset.mem_univ p)))
    have h2 : θ p x * ‖fderiv ℝ (N p) (extChartAt (𝓡 3) (p : M) x)
        (Manifold.chartVectorField (e.toFun a) (p : M) (extChartAt (𝓡 3) (p : M) x))‖ ≤
          ∑ b, |CL b| + 1 := by
      rcases eq_or_ne (θ p x) 0 with h | h
      · rw [h, zero_mul]; positivity
      refine (mul_le_of_le_one_left (norm_nonneg _) (hθI p x).2).trans ?_
      refine (norm_le_norm_add_norm_sub' _
        (L a x (N p (extChartAt (𝓡 3) (p : M) x)))).trans (add_le_add ?_ ?_)
      · exact ((L a x).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hN1 p _)).trans
          ((hCL a x trivial).trans ((le_abs_self _).trans
            (Finset.single_le_sum (fun b _ => abs_nonneg (CL b)) (Finset.mem_univ a)))))
      · exact (hDN p a x (hθK p (subset_tsupport _ h))).trans
          ((min_le_left _ _).trans (min_le_right _ _))
    calc _ ≤ (∑ q, |Cθ q|) * 1 + (∑ b, |CL b| + 1) := add_le_add
          (mul_le_mul h1 (hN1 p _) (norm_nonneg _) (Finset.sum_nonneg fun q _ => abs_nonneg _)) h2
      _ = CP := by simp only [CP]; ring
  -- so they agree on the overlaps
  have hover : ∀ p q : t, ∀ x ∈ tsupport (χ p), x ∈ tsupport (χ q) →
      ‖N p (extChartAt (𝓡 3) (p : M) x) - N q (extChartAt (𝓡 3) (q : M) x)‖ ≤ a₀ := by
    intro p q x hxp hxq
    set H := fun z => θ q z • Pθ p z + -(θ p z • Pθ q z)
    have hHs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ H :=
      ((θ q).contMDiff.smul (hPθ p).1).add ((θ p).contMDiff.smul (hPθ q).1).neg
    have hterm : ∀ (i k : t) a z, ‖e.deriv a (fun y => θ i y • Pθ k y) z‖ ≤ 2 * CP := by
      intro i k a z
      have h := Manifold.frameDeriv_fun_bilin e.toFun a
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        ((θ i).contMDiff.mdifferentiableAt (x := z) (by simp))
        ((hPθ k).1.mdifferentiableAt (x := z) (by simp))
      simp only [ContinuousLinearMap.lsmul_apply] at h
      rw [OrientedFrame.deriv, h, two_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_)
        · rw [norm_smul, Real.norm_of_nonneg (hθI k z).1]
          exact mul_le_one₀ (hθI k z).2 (norm_nonneg _) (hN1 k _)
        · refine ((hdle (fun b => Manifold.frameDeriv e.toFun b (θ i) z) a).trans
            (hCθ i z trivial)).trans ((le_abs_self _).trans ?_)
          have hC0 : 0 ≤ ∑ b, |CL b| := Finset.sum_nonneg fun b _ => abs_nonneg _
          linarith [Finset.single_le_sum (fun q _ => abs_nonneg (Cθ q)) (Finset.mem_univ i)]
      · rw [norm_smul, Real.norm_of_nonneg (hθI i z).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hθI i z).2).trans (hPd k a z)
    have hHd : ∀ a z, ‖e.deriv a H z‖ ≤ 4 * CP := fun a z => by
      rw [show e.deriv a H z = e.deriv a (fun y => θ q y • Pθ p y) z +
          -e.deriv a (fun y => θ p y • Pθ q y) z by
        have hA : ∀ i k : t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => θ i y • Pθ k y := fun i k =>
          (θ i).contMDiff.smul (hPθ k).1
        rw [e.deriv_fun_add a ((hA q p).mdifferentiableAt (by simp))
          ((hA p q).neg.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ])
            (fun y => -(θ p y • Pθ q y)) z)]
        congr 1
        exact Manifold.frameDeriv_clm_apply e.toFun a (-ContinuousLinearMap.id ℝ ℍ[ℝ])
          (((θ p).contMDiff.smul (hPθ q).1).mdifferentiableAt (by simp))]
      exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [hterm q p a z, hterm p q a z])
    have hHint : ∫ z, ‖H z‖ ^ 2 ∂μ ≤ η₁ := by
      have hbound : ∀ z, ‖H z‖ ^ 2 ≤
          2 * (K p).indicator (fun y => ‖N p (extChartAt (𝓡 3) (p : M) y) - u y‖ ^ 2) z +
          2 * (K q).indicator (fun y => ‖N q (extChartAt (𝓡 3) (q : M) y) - u y‖ ^ 2) z := by
        intro z
        rcases eq_or_ne (θ q z * θ p z) 0 with h | h
        · have hz : H z = 0 := by simp [H, Pθ, smul_smul, h, mul_comm (θ p z)]
          rw [hz, norm_zero, zero_pow two_ne_zero]
          exact add_nonneg (mul_nonneg zero_le_two (indicator_nonneg (fun y _ => sq_nonneg _) z))
            (mul_nonneg zero_le_two (indicator_nonneg (fun y _ => sq_nonneg _) z))
        rw [indicator_of_mem (hθK p (subset_tsupport _ (right_ne_zero_of_mul h))),
          indicator_of_mem (hθK q (subset_tsupport _ (left_ne_zero_of_mul h)))]
        rw [show H z = (θ q z * θ p z) • ((N p (extChartAt (𝓡 3) (p : M) z) - u z) -
            (N q (extChartAt (𝓡 3) (q : M) z) - u z)) by
          simp only [H, Pθ, smul_smul, mul_comm (θ p z)]
          module, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (hθI q z).1 (hθI p z).1), mul_pow]
        refine (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (mul_nonneg (hθI q z).1
          (hθI p z).1) (mul_le_one₀ (hθI q z).2 (hθI p z).1 (hθI p z).2))).trans ?_
        nlinarith [norm_sub_le (N p (extChartAt (𝓡 3) (p : M) z) - u z)
          (N q (extChartAt (𝓡 3) (q : M) z) - u z),
          norm_nonneg ((N p (extChartAt (𝓡 3) (p : M) z) - u z) -
            (N q (extChartAt (𝓡 3) (q : M) z) - u z)),
          sq_nonneg (‖N p (extChartAt (𝓡 3) (p : M) z) - u z‖ -
            ‖N q (extChartAt (𝓡 3) (q : M) z) - u z‖)]
      have hi : ∀ k : t, Integrable
          ((K k).indicator fun y => ‖N k (extChartAt (𝓡 3) (k : M) y) - u y‖ ^ 2) μ := fun k =>
        (integrable_indicator_iff (hKc k).measurableSet).2
          (((((hN k).continuous.comp_continuousOn ((continuousOn_extChartAt _).mono (hKs k))).sub
            hu.continuous.continuousOn).norm.pow 2).integrableOn_compact (hKc k))
      refine (integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
        (((hi p).const_mul 2).add ((hi q).const_mul 2)) (Eventually.of_forall hbound)).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add ((hi p).const_mul 2) ((hi q).const_mul 2), integral_const_mul,
        integral_const_mul, integral_indicator (hKc p).measurableSet,
        integral_indicator (hKc q).measurableSet]
      linarith [hNu p, hNu q, (min_le_right _ _).trans (min_le_left _ _) |>.trans_eq' (rfl : δ = δ)]
    have := hsup H hHs hHd hHint x
    simpa [H, Pθ, hθ1 p x hxp, hθ1 q x hxq, ← sub_eq_add_neg] using this
  -- the sum
  set w := fun x => ∑ p, Q p x
  have hsum : ∀ x, ∑ p, χ p x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one (mem_univ x)
  have hws : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w := contMDiff_finsetSum fun p _ => (hQ p).1
  refine ⟨w, hws, fun x => ?_, fun a x => ?_, ?_⟩
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans_eq (hsum x))
    rw [norm_smul, Real.norm_of_nonneg (χ.nonneg p x)]
    exact mul_le_of_le_one_right (χ.nonneg p x) (hN1 p _)
  · obtain ⟨j, hj⟩ := χ.exists_pos_of_mem (mem_univ x)
    have hjx : x ∈ tsupport (χ j) := subset_tsupport _ hj.ne'
    have hd0 : ∑ p, Manifold.frameDeriv e.toFun a (χ p) x = 0 := by
      rw [← Manifold.frameDeriv_finsetSum e.toFun a Finset.univ fun p _ =>
        (χ p).contMDiff.mdifferentiableAt (by simp), funext hsum]
      exact Manifold.frameDeriv_fun_const e.toFun a (1 : ℝ) x
    set n' := fun p : t => N p (extChartAt (𝓡 3) (p : M) x)
    set D := fun p : t => fderiv ℝ (N p) (extChartAt (𝓡 3) (p : M) x)
      (Manifold.chartVectorField (e.toFun a) (p : M) (extChartAt (𝓡 3) (p : M) x))
    have hw : e.deriv a w x - L a x (w x) =
        ∑ p, Manifold.frameDeriv e.toFun a (χ p) x • (n' p - n' j) +
          ∑ p, χ p x • (D p - L a x (n' p)) := by
      rw [OrientedFrame.deriv, Manifold.frameDeriv_finsetSum e.toFun a Finset.univ fun p _ =>
        (hQ p).1.mdifferentiableAt (by simp)]
      simp only [w, Q, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hd0, zero_smul, sub_zero]
      rw [Finset.sum_congr rfl fun p _ => show Manifold.frameDeriv e.toFun a (fun y => χ p y •
          N p (extChartAt (𝓡 3) (p : M) y)) x = _ from (hQ p).2 a x, Finset.sum_add_distrib]
      abel
    rw [hw]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∑ p, Manifold.frameDeriv e.toFun a (χ p) x • (n' p - n' j)‖ ≤
        (∑ p, |Cχ p|) * a₀ := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_smul]
      by_cases hx : x ∈ tsupport (χ p)
      · exact mul_le_mul (((hdle (fun b => Manifold.frameDeriv e.toFun b (χ p) x) a).trans
          (hCχ p x trivial)).trans (le_abs_self _)) (hover p j x hx hjx) (norm_nonneg _)
            (abs_nonneg _)
      · rw [Manifold.frameDeriv_eq_zero_of_notMem_tsupport e.toFun a hx, norm_zero, zero_mul]
        exact mul_nonneg (abs_nonneg _) ha₀.le
    have h2 : ‖∑ p, χ p x • (D p - L a x (n' p))‖ ≤ δ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ =>
        show _ ≤ χ p x * δ from ?_).trans_eq (by rw [← Finset.sum_mul, hsum, one_mul]))
      rw [norm_smul, Real.norm_of_nonneg (χ.nonneg p x)]
      rcases eq_or_ne (χ p x) 0 with h | h
      · simp [h]
      · exact mul_le_mul_of_nonneg_left
          (hDN p a x (hOK p (hχ p (subset_tsupport _ h)))) (χ.nonneg p x)
    have h3 : (∑ p, |Cχ p|) * a₀ ≤ ε / 2 := by
      simp only [a₀]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith [(min_le_left _ _).trans (min_le_left _ _) |>.trans_eq' (rfl : δ = δ)]
  · have hi : ∀ p : t, Integrable
        ((K p).indicator fun y => ‖N p (extChartAt (𝓡 3) (p : M) y) - u y‖ ^ 2) μ := fun p =>
      (integrable_indicator_iff (hKc p).measurableSet).2
        (((((hN p).continuous.comp_continuousOn ((continuousOn_extChartAt _).mono (hKs p))).sub
          hu.continuous.continuousOn).norm.pow 2).integrableOn_compact (hKc p))
    have hbound : ∀ x, ‖w x - u x‖ ^ 2 ≤ n *
        ∑ p : t, (K p).indicator (fun y => ‖N p (extChartAt (𝓡 3) (p : M) y) - u y‖ ^ 2) x := by
      intro x
      have hsub : w x - u x = ∑ p, χ p x • (N p (extChartAt (𝓡 3) (p : M) x) - u x) := by
        simp only [w, Q, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
      rw [hsub]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        ((sq_sum_le_card_mul_sum_sq).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun p _ => ?_) (Nat.cast_nonneg _)))
      rcases eq_or_ne (χ p x) 0 with h | h
      · rw [h, zero_smul, norm_zero, zero_pow two_ne_zero]
        exact indicator_nonneg (fun y _ => sq_nonneg _) x
      rw [indicator_of_mem (hOK p (hχ p (subset_tsupport _ h))), norm_smul,
        Real.norm_of_nonneg (χ.nonneg p x), mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (χ.nonneg p x) (χ.le_one p x))
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
      ((integrable_finsetSum _ fun p _ => hi p).const_mul n)
      (Eventually.of_forall hbound)).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun p _ => hi p]
    simp only [integral_indicator (hKc _).measurableSet]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hNu p)
      (Nat.cast_nonneg _)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← sq]
    have h := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _) : δ ≤ ε / (n ^ 2 + 1)) (sq_nonneg n)
    refine h.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

omit hL

/-- **A gauge transformation that is almost parallel in square mean gives one almost parallel in
the supremum.**  Here `β` and `β'` are continuous connection forms. -/
theorem exists_gauge_of_almostParallel {β β' : Form M} (hβ : ∀ a, Continuous (β a))
    (hβ' : ∀ a, Continuous (β' a)) (hre : ∀ a x, (β a x).re = 0)
    (hre' : ∀ a x, (β' a x).re = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ ψ ∈ gaugeGroup M,
      (∫ x, ∑ a, ‖e.deriv a ψ x + β a x * ψ x - ψ x * β' a x‖ ^ 2
        ∂Manifold.frameVolume e.toFun ≤ η) →
      ∃ f ∈ gaugeGroup M, ∀ a x, ‖e.deriv a f x + β a x * f x - f x * β' a x‖ ≤ ε := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set Lc : Fin 3 → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun a x =>
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (β' a x) - ContinuousLinearMap.mul ℝ ℍ[ℝ] (β a x)
  have hLc : ∀ a, Continuous (Lc a) := fun a =>
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp (hβ' a)).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp (hβ a))
  have hdef : ∀ (f : M → ℍ[ℝ]) a x, e.deriv a f x + β a x * f x - f x * β' a x =
      e.deriv a f x - Lc a x (f x) := fun f a x => by
    simp [Lc, sub_sub_eq_add_sub]
  -- the length is nearly one
  obtain ⟨η₁, hη₁, hsup⟩ := exists_norm_le_of_integral_sq_le e 2 (show (0 : ℝ) < 3 / 4 by norm_num)
  set δ := min (min (ε / 4) 1) (η₁ / 4)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) one_pos) (by positivity)
  obtain ⟨η, hη, hsm⟩ := exists_norm_deriv_sub_le_of_almostParallel e hLc hδ
  refine ⟨η, hη, fun ψ hψ hint => ?_⟩
  simp only [hdef] at hint ⊢
  obtain ⟨w, hw, hw1, hwd, hwψ⟩ := hsm ψ hψ.1 (fun x => (hψ.2 x).le) hint
  have hort : ∀ a x, ⟪w x, Lc a x (w x)⟫ = 0 := fun a x => by
    simp [Lc, inner_sub_right, inner_imaginary_mul (hre a x), Quaternion.inner_def, hre' a x]
    ring
  -- the function `|w|² - 1`
  set g : M → ℍ[ℝ] := fun x => (⟪w x, w x⟫ + -1) • (1 : ℍ[ℝ])
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g :=
    ((Manifold.contMDiff_bilin (innerSL ℝ) hw hw).add contMDiff_const).smul contMDiff_const
  have hgd : ∀ a x, ‖e.deriv a g x‖ ≤ 2 := fun a x => by
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) w x := hw.mdifferentiableAt (by simp)
    have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => ⟪w y, w y⟫ + -1 :=
      (Manifold.contMDiff_bilin (innerSL ℝ) hw hw).add contMDiff_const
    have h1 : Manifold.frameDeriv e.toFun a (fun y => ⟪w y, w y⟫ + -1) x =
        ⟪e.deriv a w x, w x⟫ + ⟪w x, e.deriv a w x⟫ := by
      have hbl : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => ⟪w y, w y⟫ :=
        Manifold.contMDiff_bilin (innerSL ℝ) hw hw
      rw [Manifold.frameDeriv_fun_add e.toFun a (hbl.mdifferentiableAt (by simp))
        mdifferentiableAt_const, Manifold.frameDeriv_fun_const, add_zero]
      exact Manifold.frameDeriv_fun_bilin e.toFun a (innerSL ℝ (E := ℍ[ℝ])) hd hd
    have h := Manifold.frameDeriv_clm_apply e.toFun a
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ])) (hs.mdifferentiableAt (x := x) (by simp))
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at h
    rw [OrientedFrame.deriv, h, norm_smul, norm_one, mul_one, h1,
      real_inner_comm (w x), ← two_mul, norm_mul, Real.norm_two,
      show ⟪w x, e.deriv a w x⟫ = ⟪w x, e.deriv a w x - Lc a x (w x)⟫ by
        rw [inner_sub_right, hort, sub_zero]]
    refine mul_le_of_le_one_right zero_le_two ((norm_inner_le_norm _ _).trans
      (mul_le_one₀ (hw1 x) (norm_nonneg _) ((hwd a x).trans ?_)))
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hgint : ∫ x, ‖g x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ η₁ := by
    have hb : ∀ x, ‖g x‖ ^ 2 ≤ 4 * ‖w x - ψ x‖ ^ 2 := fun x => by
      rw [norm_smul, norm_one, mul_one, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
        show ‖w x‖ ^ 2 + -1 = (‖w x‖ - 1) * (‖w x‖ + 1) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ ‖w x‖ + 1 by positivity),
        show 4 * ‖w x - ψ x‖ ^ 2 = (2 * ‖w x - ψ x‖) ^ 2 by ring]
      have h1 := abs_norm_sub_norm_le (w x) (ψ x)
      rw [hψ.2 x] at h1
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      nlinarith [hw1 x, abs_nonneg (‖w x‖ - 1)]
    have hi : Integrable (fun x => ‖w x - ψ x‖ ^ 2) (Manifold.frameVolume e.toFun) :=
      ((hw.continuous.sub hψ.1.continuous).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
      (hi.const_mul 4) (Eventually.of_forall hb)).trans ?_
    rw [integral_const_mul]
    linarith [hwψ.trans (min_le_right _ _)]
  have hlen : ∀ x, 1 / 2 ≤ ‖w x‖ := fun x => by
    have h := hsup g hgs hgd hgint x
    rw [norm_smul, norm_one, mul_one, real_inner_self_eq_norm_sq, Real.norm_eq_abs] at h
    nlinarith [(abs_le.1 h).1, norm_nonneg (w x)]
  -- normalisation
  set N := fun x => ‖w x‖
  have hN0 : ∀ x, 0 < N x := fun x => lt_of_lt_of_le (by norm_num) (hlen x)
  have hNs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ N := fun x =>
    (contDiffAt_norm ℝ (norm_pos_iff.1 (hN0 x))).comp_contMDiffAt (hw x)
  set f := fun x => (N x)⁻¹ • w x
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f := fun x =>
    ((contDiffAt_inv ℝ (hN0 x).ne').comp_contMDiffAt (hNs x)).smul (hw x)
  refine ⟨f, ⟨hfs, fun x => ?_⟩, fun a x => ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (hN0 x).le, inv_mul_cancel₀ (hN0 x).ne']
  set Z := e.deriv a w x - Lc a x (w x)
  set n' := Manifold.frameDeriv e.toFun a N x
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) w x := hw.mdifferentiableAt (by simp)
  have hNd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) N x := hNs.mdifferentiableAt (by simp)
  have h1 : n' * N x + N x * n' = ⟪e.deriv a w x, w x⟫ + ⟪w x, e.deriv a w x⟫ := by
    have hl := Manifold.frameDeriv_fun_bilin e.toFun a (ContinuousLinearMap.mul ℝ ℝ) hNd hNd
    have hr := Manifold.frameDeriv_fun_bilin e.toFun a (innerSL ℝ (E := ℍ[ℝ])) hd hd
    rw [show (fun y => ContinuousLinearMap.mul ℝ ℝ (N y) (N y)) =
      fun y => innerSL ℝ (w y) (w y) from
        funext fun y => (real_inner_self_eq_norm_mul_norm (w y)).symm] at hl
    exact hl.symm.trans hr
  have h2 : |n'| ≤ δ := by
    rw [real_inner_comm (w x)] at h1
    have h : N x * n' = ⟪w x, Z⟫ := by
      rw [inner_sub_right, hort, sub_zero]
      linarith
    refine le_of_mul_le_mul_left ?_ (hN0 x)
    rw [← abs_of_pos (hN0 x), ← abs_mul, h, abs_of_pos (hN0 x)]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hwd a x) (hN0 x).le)
  have h3 : N x • (e.deriv a f x - Lc a x (f x)) = Z - n' • f x := by
    have h := Manifold.frameDeriv_fun_bilin e.toFun a
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]) hNd
      (hfs.mdifferentiableAt (x := x) (by simp))
    rw [show (fun y => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (N y) (f y)) =
      w from funext fun y => smul_inv_smul₀ (hN0 y).ne' (w y)] at h
    simp only [ContinuousLinearMap.lsmul_apply] at h
    simp only [Z, OrientedFrame.deriv, h, smul_sub, ← map_smul,
      show N x • f x = w x from smul_inv_smul₀ (hN0 x).ne' (w x)]
    abel
  have hf1 : ‖f x‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hN0 x).le, inv_mul_cancel₀ (hN0 x).ne']
  have h4 : N x * ‖e.deriv a f x - Lc a x (f x)‖ ≤ δ + δ := by
    rw [← abs_of_pos (hN0 x), ← Real.norm_eq_abs, ← norm_smul, h3]
    refine (norm_sub_le _ _).trans (add_le_add (hwd a x) ?_)
    rw [norm_smul, hf1, mul_one]
    exact h2
  nlinarith [norm_nonneg (e.deriv a f x - Lc a x (f x)), hlen x,
    (min_le_left _ _).trans (min_le_left _ _) |>.trans_eq' (rfl : δ = δ)]

end FarTopology.InstantonClosed

end
