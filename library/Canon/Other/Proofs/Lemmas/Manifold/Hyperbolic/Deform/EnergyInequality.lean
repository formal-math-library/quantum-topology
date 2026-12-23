import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameCutoff
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TripleTransport

/-!
# The Matsushima–Murakami inequality on a fundamental domain

A pointwise inequality `N + div X ≤ e` between invariant functions, for an invariant vector field
`X`, integrates to `∫ N ≤ ∫ e` over a fundamental domain when `N` and `X` live on the orbit of a
compact set: against a cut-off whose translates sum to one there, the divergence unfolds to the
derivative of a constant.

## Main results

* `Canon.EquivariantForm.setLIntegral_le_of_divergence`
* `Canon.EquivariantForm.lintegral_norm_sq_le_dOne`
* `Canon.EquivariantForm.lintegral_norm_sq_le_dTwo`
-/

noncomputable section

open Set Topology MeasureTheory Filter InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Canon.EquivariantForm

open UpperHalfSpace3

/-- The derivative of a composition with an isometry in the frame. -/
theorem frameDeriv_comp_chartMap (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {h : Space → ℝ}
    {v : Space} (hv : v ∈ upperHalf) (hh : DifferentiableAt ℝ h (chartMap γ v)) (a : Fin 3) :
    frameDeriv a (fun w => h (chartMap γ w)) v =
      ∑ b, rotationMatrix γ v b a * frameDeriv b h (chartMap γ v) := by
  have hfv : chartMap γ v 2 ≠ 0 := ne_of_gt (mapsTo_chartMap γ hv)
  have hd : DifferentiableAt ℝ (chartMap γ) v :=
    ((contDiffOn_chartMap γ).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hv)
  simp only [frameDeriv, rotationMatrix, Matrix.of_apply, frameRotation, smul_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [show (fun w => h (chartMap γ w)) = h ∘ chartMap γ from rfl, fderiv_comp v hh hd,
    ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr
    (fderiv ℝ (chartMap γ) v (EuclideanSpace.single a 1))]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply]
  exact Finset.sum_congr rfl fun b _ => by field_simp

/-- A cut-off unfolds the divergence of a field into minus its derivative along the field. -/
theorem integral_mul_frameDivergence {θ : Space → ℝ} (hθ : IsTest θ) {X : Space → Fin 3 → ℝ}
    (hX : ∀ a, ContDiffOn ℝ 1 (fun v => X v a) upperHalf) :
    ∫ v, θ v * frameDivergence X v ∂halfMeasure =
      -∫ v, ∑ a, X v a * frameDeriv a θ v ∂halfMeasure := by
  have hθc := hθ.contDiff.continuous
  have h2 : Continuous fun v : Space => v 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hdθ : ∀ a, Continuous (frameDeriv a θ) := fun a =>
    h2.smul ((hθ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdX : ∀ a, ContinuousOn (frameDeriv a fun v => X v a) upperHalf := fun a =>
    h2.continuousOn.smul (((hX a).continuousOn_fderiv_of_isOpen isOpen_upperHalf le_rfl).clm_apply
      continuousOn_const)
  have hint : ∀ f g : Space → ℝ, ContinuousOn f upperHalf → Continuous g →
      tsupport g ⊆ tsupport θ → Integrable (fun v => f v * g v) halfMeasure := by
    intro f g hf hg hsub
    have hs : tsupport (fun v => f v * g v) ⊆ tsupport θ :=
      (closure_mono (Function.support_mul_subset_right _ _)).trans hsub
    exact integrable_halfMeasure (hf.mul hg.continuousOn) (hs.trans hθ.tsupport_subset)
      (hθ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs)
  have hdsub : ∀ a, tsupport (frameDeriv a θ) ⊆ tsupport θ := fun a =>
    closure_minimal (fun v hv => by
      by_contra h
      refine hv ?_
      simp [frameDeriv,
        image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_fderiv_subset ℝ h')])
      (isClosed_tsupport _)
  have hparts : ∀ a, ∫ v, frameDeriv a (fun w => X w a) v * θ v ∂halfMeasure =
      -(∫ v, X v a * frameDeriv a θ v ∂halfMeasure) +
        (if a = 2 then (2 : ℝ) else 0) * ∫ v, X v a * θ v ∂halfMeasure := fun a => by
    have h := integral_frameDeriv_bilinear (ContinuousLinearMap.mul ℝ ℝ) (hX a) hθ a
    simp only [ContinuousLinearMap.mul_apply', smul_eq_mul, mul_add, mul_neg] at h
    have i1 : Integrable (fun v => -(X v a * frameDeriv a θ v)) halfMeasure :=
      (hint _ _ (hX a).continuousOn (hdθ a) (hdsub a)).neg
    have i2 : Integrable (fun v => X v a * ((if a = 2 then (2 : ℝ) else 0) * θ v)) halfMeasure := by
      simpa [mul_left_comm] using
        (hint _ _ (hX a).continuousOn hθc le_rfl).const_mul (if a = 2 then (2 : ℝ) else 0)
    rw [h, integral_add i1 i2, integral_neg, ← integral_const_mul]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun v => by ring))
  have hX2 : Integrable (fun v => X v 2 * θ v) halfMeasure :=
    hint _ _ (hX 2).continuousOn hθc le_rfl
  have hD : ∀ a, Integrable (fun v => frameDeriv a (fun w => X w a) v * θ v) halfMeasure :=
    fun a => hint _ _ (hdX a) hθc le_rfl
  have hE : ∀ v, θ v * frameDivergence X v =
      ∑ a, frameDeriv a (fun w => X w a) v * θ v - 2 * (X v 2 * θ v) := fun v => by
    simp only [frameDivergence, mul_sub, Finset.mul_sum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun a _ => mul_comm _ _) (by ring)
  simp only [hE]
  rw [integral_sub (integrable_finsetSum _ fun a _ => hD a) (hX2.const_mul 2),
    integral_finsetSum _ fun a _ => hD a, integral_finsetSum _ fun a _ =>
      hint _ _ (hX a).continuousOn (hdθ a) (hdsub a), integral_const_mul]
  simp only [hparts, Fin.sum_univ_three, Fin.isValue, show ¬((0 : Fin 3) = 2) by decide,
    show ¬((1 : Fin 3) = 2) by decide, if_false, if_true]
  ring

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]

variable (Γ) in
/-- A test function whose translates sum to at most one, and to one near the orbit of a compact
set. -/
theorem exists_test_sum_eq_one {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf) :
    ∃ θ χ : Space → ℝ, IsTest θ ∧ (∀ v, 0 ≤ θ v) ∧
      (∀ v ∈ upperHalf, ∑ᶠ γ : Γ, θ (chartMap γ.1 v) = χ v) ∧
      (∀ v ∈ upperHalf, 0 ≤ χ v ∧ χ v ≤ 1) ∧
      ∀ v ∈ upperHalf, (∃ γ : Γ, chartMap γ.1 v ∈ K) → ∀ᶠ w in 𝓝 v, χ w = 1 := by
  have hKc : IsCompact (toEuclidean ⁻¹' K) := isInducing_toEuclidean.isCompact_iff.2 (by
    rwa [image_preimage_eq_inter_range, inter_eq_left.2 (range_toEuclidean ▸ hKu)])
  obtain ⟨r, hr⟩ := hKc.isBounded.subset_closedBall (default : UpperHalfSpace3)
  set s : ℝ := max r 0 + 1
  have hs : (0 : ℝ) ≤ s := by positivity
  set b : Space → ℝ := distBump default s with hb
  set D : Set Space := UpperHalfSpace3.toEuclidean '' Metric.closedBall default s
  have hD : IsCompact D := (isCompact_closedBall _ _).image continuous_toEuclidean
  have hDu : D ⊆ upperHalf := image_subset_iff.2 fun p _ => p.height_pos
  have hb0 : ∀ v ∉ D, b v = 0 := fun v hv =>
    image_eq_zero_of_notMem_tsupport fun h => hv (tsupport_distBump_subset _ hs h)
  have hbs : ContDiff ℝ ∞ b := contDiff_distBump _ hs
  have hpos : ∀ v ∈ K, 0 < b v := fun v hv => by
    obtain ⟨p, rfl⟩ := exists_toEuclidean_eq (hKu hv)
    refine distBump_pos hs (lt_of_le_of_lt (Metric.mem_closedBall.1 (hr hv)) ?_)
    exact lt_of_le_of_lt (le_max_left r 0) (lt_add_one _)
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ v ∈ K, ε ≤ b v := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hne hbs.continuous.continuousOn
      exact ⟨b v₀, hpos v₀ hv₀, fun v hv => hmin hv⟩
  set B : Space → ℝ := periodise (fun (_ : Γ) (_ : Space) => ContinuousLinearMap.id ℝ ℝ) b
  have hB : ∀ v ∈ upperHalf, B v = ∑ᶠ γ : Γ, b (chartMap γ.1 v) := fun v hv => if_pos hv
  have hBi : ∀ (γ : Γ), ∀ v ∈ upperHalf, B (chartMap γ.1 v) = B v :=
    isTransport_id.isInvariantField_periodise hD hDu hb0
  set φ : ℝ → ℝ := fun x => Real.smoothTransition ((x - ε / 4) / (ε / 4)) with hφ
  have hφd : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hφ0 : ∀ x ≤ ε / 4, φ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (by positivity))
  have hf : ContDiff ℝ ∞ fun x => φ x / x := contDiff_iff_contDiffAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)] with y hy
      simp [hφ0 y (le_of_lt hy)]
    · exact hφd.contDiffAt.div contDiffAt_id hx
  set θ : Space → ℝ := fun v => φ (B v) / B v * b v
  have hts : tsupport θ ⊆ D :=
    closure_minimal (fun v hv => by_contra fun h => hv (by simp [θ, hb0 v h])) hD.isClosed
  have hBd : ContDiffOn ℝ ∞ B upperHalf :=
    isTransport_id.contDiffOn_periodise hD hDu hb0 hbs.contDiffOn
  have hBn : ∀ v ∈ upperHalf, 0 ≤ B v := fun v hv => by
    rw [hB v hv]
    exact finsum_nonneg fun γ => distBump_nonneg _ _ _
  refine ⟨θ, fun v => φ (B v), ⟨contDiff_of_tsupport_subset_upperHalf
    ((hf.comp_contDiffOn hBd).mul hbs.contDiffOn) (hts.trans hDu),
      hD.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hDu⟩, fun v => ?_,
    fun v hv => ?_,
    fun v _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun v hv ⟨γ, hγ⟩ => ?_⟩
  · by_cases hv : v ∈ upperHalf
    · exact mul_nonneg (div_nonneg (Real.smoothTransition.nonneg _) (hBn v hv))
        (distBump_nonneg _ _ _)
    · simp [θ, B, periodise, hv]
  · calc ∑ᶠ γ : Γ, θ (chartMap γ.1 v) = ∑ᶠ γ : Γ, φ (B v) / B v * b (chartMap γ.1 v) :=
          finsum_congr fun γ => by simp only [θ, hBi γ v hv]
      _ = φ (B v) / B v * B v := by rw [hB v hv, mul_finsum]
      _ = φ (B v) := div_mul_cancel_of_imp fun hz => hφ0 _ (by rw [hz]; positivity)
  · have hev : ∀ᶠ w in 𝓝 v, w ∈ upperHalf ∧ ε / 2 < b (chartMap γ.1 w) := by
      refine Filter.Eventually.and (isOpen_upperHalf.mem_nhds hv) ?_
      have hc : ContinuousAt (fun w => b (chartMap γ.1 w)) v := hbs.continuous.continuousAt.comp
        ((contDiffOn_chartMap γ.1).continuousOn.continuousAt (isOpen_upperHalf.mem_nhds hv))
      exact hc.eventually_const_lt (by linarith [hle _ hγ])
    filter_upwards [hev] with w hw
    have h : ε / 2 ≤ B w := by
      rw [hB w hw.1]
      refine hw.2.le.trans (single_le_finsum γ ((finite_chartMap_mem (Γ := Γ)
        (isCompact_singleton (x := w)) (singleton_subset_iff.2 hw.1) hD hDu).subset
          fun δ hδ => ⟨w, rfl, by_contra fun h => hδ (hb0 _ h)⟩) fun δ => ?_)
      exact distBump_nonneg _ _ _
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- An invariant pointwise inequality with a divergence integrates over a fundamental domain. -/
theorem setLIntegral_le_of_divergence {Ω : Set UpperHalfSpace3}
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {K : Set Space} (hK : IsCompact K)
    (hKu : K ⊆ upperHalf) {N e : Space → ℝ} {X : Space → Fin 3 → ℝ}
    (hNc : ContinuousOn N upperHalf) (hec : ContinuousOn e upperHalf)
    (hX : ∀ a, ContDiffOn ℝ 1 (fun v => X v a) upperHalf)
    (hN0 : ∀ v ∈ upperHalf, 0 ≤ N v) (he0 : ∀ v ∈ upperHalf, 0 ≤ e v)
    (hNi : ∀ γ : Γ, ∀ v ∈ upperHalf, N (chartMap γ.1 v) = N v)
    (hei : ∀ γ : Γ, ∀ v ∈ upperHalf, e (chartMap γ.1 v) = e v)
    (hXi : ∀ γ : Γ, ∀ v ∈ upperHalf, ∀ a,
      X (chartMap γ.1 v) a = ∑ c, rotationMatrix γ.1 v a c * X v c)
    (hsupp : ∀ v ∈ upperHalf, (∀ γ : Γ, chartMap γ.1 v ∉ K) → N v = 0 ∧ ∀ a, X v a = 0)
    (hle : ∀ v ∈ upperHalf, N v + frameDivergence X v ≤ e v) :
    ∫⁻ p in Ω, ENNReal.ofReal (N p.toEuclidean) ∂hyperbolicMeasure ≤
      ∫⁻ p in Ω, ENNReal.ofReal (e p.toEuclidean) ∂hyperbolicMeasure := by
  obtain ⟨θ, χ, hθ, hθ0, hsum, hχ, hone⟩ := exists_test_sum_eq_one Γ hK hKu
  have hθc := hθ.contDiff.continuous
  have hint : ∀ f : Space → ℝ, ContinuousOn f upperHalf →
      Integrable (fun v => θ v * f v) halfMeasure := fun f hf => by
    have hs : tsupport (fun v => θ v * f v) ⊆ tsupport θ :=
      closure_mono (Function.support_mul_subset_left _ _)
    exact integrable_halfMeasure (hθc.continuousOn.mul hf) (hs.trans hθ.tsupport_subset)
      (hθ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs)
  have hfin : ∀ v ∈ upperHalf, {γ : Γ | chartMap γ.1 v ∈ tsupport θ}.Finite := fun v hv =>
    (finite_chartMap_mem (Γ := Γ) (isCompact_singleton (x := v)) (singleton_subset_iff.2 hv)
      hθ.hasCompactSupport hθ.tsupport_subset).subset fun γ hγ => ⟨v, rfl, hγ⟩
  have hunfold : ∀ f : Space → ℝ, ContinuousOn f upperHalf → (∀ v ∈ upperHalf, 0 ≤ f v) →
      (∀ γ : Γ, ∀ v ∈ upperHalf, f (chartMap γ.1 v) = f v) →
      ENNReal.ofReal (∫ v, θ v * f v ∂halfMeasure) =
        ∫⁻ p in Ω, ENNReal.ofReal (χ p.toEuclidean * f p.toEuclidean) ∂hyperbolicMeasure := by
    intro f hfc hf0 hfi
    have hnn : ∀ v, 0 ≤ θ v * f v := fun v => by
      by_cases hv : v ∈ upperHalf
      · exact mul_nonneg (hθ0 v) (hf0 v hv)
      · simp [image_eq_zero_of_notMem_tsupport fun h => hv (hθ.tsupport_subset h)]
    rw [ofReal_integral_eq_lintegral_ofReal (hint f hfc) (ae_of_all _ hnn),
      lintegral_eq_setLIntegral_tsum hΩ (hint f hfc).1.aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun p => ?_
    have hp := toEuclidean_mem_upperHalf p
    have hout : ∀ γ ∉ (hfin _ hp).toFinset, θ (chartMap γ.1 p.toEuclidean) = 0 := fun γ hγ =>
      image_eq_zero_of_notMem_tsupport fun h => hγ ((hfin _ hp).mem_toFinset.2 h)
    rw [tsum_eq_sum (s := (hfin _ hp).toFinset) fun γ hγ => by simp [hout γ hγ],
      ← ENNReal.ofReal_sum_of_nonneg fun γ _ => hnn _, ← hsum _ hp,
      finsum_eq_sum_of_support_subset _ (s := (hfin _ hp).toFinset) fun γ hγ =>
        Finset.mem_coe.2 (by_contra fun h => hγ (hout γ h)), Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun γ _ => by rw [hfi γ _ hp])
  have hXd : ∀ a, ContinuousOn (frameDeriv a fun v => X v a) upperHalf := fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.smul
      (((hX a).continuousOn_fderiv_of_isOpen isOpen_upperHalf le_rfl).clm_apply continuousOn_const)
  have hdiv : ContinuousOn (frameDivergence X) upperHalf :=
    (continuousOn_finsetSum _ fun a _ => hXd a).sub
      (continuousOn_const.mul (hX 2).continuousOn)
  have hzero : ∫ v, θ v * frameDivergence X v ∂halfMeasure = 0 := by
    have hθd : ∀ a, Continuous (frameDeriv a θ) := fun a =>
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.smul
        ((hθ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hsub : ∀ v ∉ tsupport θ, ∀ a, frameDeriv a θ v = 0 := fun v hv a => by
      simp [frameDeriv,
        image_eq_zero_of_notMem_tsupport fun h' => hv (tsupport_fderiv_subset ℝ h')]
    have hs : tsupport (fun v => ∑ a, X v a * frameDeriv a θ v) ⊆ tsupport θ :=
      closure_minimal (fun v hv => by_contra fun h => hv (by simp [hsub v h]))
        (isClosed_tsupport _)
    have hG : Integrable (fun v => ∑ a, X v a * frameDeriv a θ v) halfMeasure :=
      integrable_halfMeasure
        (continuousOn_finsetSum _ fun a _ => (hX a).continuousOn.mul (hθd a).continuousOn)
        (hs.trans hθ.tsupport_subset)
        (hθ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs)
    rw [integral_mul_frameDivergence hθ hX, neg_eq_zero, integral_eq_setIntegral_tsum hΩ hG]
    refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
    obtain ⟨v, hv, rfl⟩ : ∃ v ∈ upperHalf, p.toEuclidean = v :=
      ⟨_, toEuclidean_mem_upperHalf p, rfl⟩
    set s := (hfin _ hv).toFinset
    show ∑' γ : Γ, ∑ a, X (chartMap γ.1 p.toEuclidean) a *
      frameDeriv a θ (chartMap γ.1 p.toEuclidean) = 0
    rw [tsum_eq_sum (s := s) fun γ hγ => Finset.sum_eq_zero fun a _ => by
      rw [hsub _ (fun h => hγ ((hfin _ hv).mem_toFinset.2 h)), mul_zero]]
    by_cases hK' : ∃ γ : Γ, chartMap γ.1 p.toEuclidean ∈ K
    swap
    · push Not at hK'
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun a _ => ?_
      simp [hXi γ _ hv, (hsupp _ hv hK').2]
    have hd : ∀ γ : Γ, DifferentiableAt ℝ (fun w => θ (chartMap γ.1 w)) p.toEuclidean := fun γ =>
      (hθ.contDiff.differentiable (by simp) _).comp _
        (((contDiffOn_chartMap γ.1).differentiableOn (by simp)).differentiableAt
          (isOpen_upperHalf.mem_nhds hv))
    obtain ⟨C, hC, hCv, hCu⟩ : ∃ C : Set Space, IsCompact C ∧ C ∈ 𝓝 p.toEuclidean ∧
        C ⊆ upperHalf := by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_upperHalf _ hv
      exact ⟨Metric.closedBall _ (r / 2), isCompact_closedBall _ _,
        Metric.closedBall_mem_nhds _ (half_pos hr),
        (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball⟩
    set t := (finite_chartMap_mem (Γ := Γ) hC hCu hθ.hasCompactSupport
      hθ.tsupport_subset).toFinset with ht
    have hev : (fun w => ∑ γ ∈ t, θ (chartMap γ.1 w)) =ᶠ[𝓝 p.toEuclidean] fun _ => 1 := by
      filter_upwards [hone _ hv hK', hCv] with w hw hwC
      rw [← hw, ← hsum w (hCu hwC), finsum_eq_sum_of_support_subset]
      exact fun γ hγ => (Set.Finite.mem_toFinset _).2
        ⟨w, hwC, by_contra fun h => hγ (image_eq_zero_of_notMem_tsupport h)⟩
    have hkey : ∀ γ : Γ, ∑ a, X (chartMap γ.1 p.toEuclidean) a *
        frameDeriv a θ (chartMap γ.1 p.toEuclidean) =
        ∑ c, X p.toEuclidean c * frameDeriv c (fun w => θ (chartMap γ.1 w)) p.toEuclidean :=
      fun γ => by
        simp only [hXi γ _ hv, frameDeriv_comp_chartMap γ.1 hv
          (hθ.contDiff.differentiable (by simp) _), Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_subset (s₂ := t) (fun γ hγ => (Set.Finite.mem_toFinset _).2
      ⟨_, mem_of_mem_nhds hCv, (hfin _ hv).mem_toFinset.1 hγ⟩) fun γ _ hγ =>
        Finset.sum_eq_zero fun a _ => by
          rw [hsub _ (fun h => hγ ((hfin _ hv).mem_toFinset.2 h)), mul_zero]]
    simp only [hkey]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    simp only [frameDeriv]
    rw [← Finset.smul_sum, ← sum_apply, ← fderiv_fun_sum fun γ _ => hd γ,
      hev.fderiv_eq]
    simp
  calc ∫⁻ p in Ω, ENNReal.ofReal (N p.toEuclidean) ∂hyperbolicMeasure
      = ∫⁻ p in Ω, ENNReal.ofReal (χ p.toEuclidean * N p.toEuclidean) ∂hyperbolicMeasure :=
        lintegral_congr fun p => by
          by_cases h : ∃ γ : Γ, chartMap γ.1 p.toEuclidean ∈ K
          · rw [(hone _ (toEuclidean_mem_upperHalf p) h).self_of_nhds, one_mul]
          · push Not at h
            simp [(hsupp _ (toEuclidean_mem_upperHalf p) h).1]
    _ = ENNReal.ofReal (∫ v, θ v * N v ∂halfMeasure) := (hunfold N hNc hN0 hNi).symm
    _ ≤ ENNReal.ofReal (∫ v, θ v * e v ∂halfMeasure) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := integral_mono ((hint N hNc).add (hint _ hdiv)) (hint e hec) fun v => ?_
        · simp only [Pi.add_apply] at h
          rw [integral_add (hint N hNc) (hint _ hdiv), hzero, add_zero] at h
          exact h
        · simp only [Pi.add_apply, ← mul_add]
          by_cases hv : v ∈ upperHalf
          · exact mul_le_mul_of_nonneg_left (hle v hv) (hθ0 v)
          · simp [image_eq_zero_of_notMem_tsupport fun h => hv (hθ.tsupport_subset h)]
    _ = ∫⁻ p in Ω, ENNReal.ofReal (χ p.toEuclidean * e p.toEuclidean) ∂hyperbolicMeasure :=
        hunfold e hec he0 hei
    _ ≤ ∫⁻ p in Ω, ENNReal.ofReal (e p.toEuclidean) ∂hyperbolicMeasure :=
        lintegral_mono fun p => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
          (he0 _ (toEuclidean_mem_upperHalf p)) (hχ _ (toEuclidean_mem_upperHalf p)).2)

omit [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] in
/-- The image of a continuously differentiable field under a frame operator is continuous. -/
theorem continuousOn_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : FrameOperator E F) {f : Space → E} (hf : ContDiffOn ℝ 1 f upperHalf) :
    ContinuousOn (T.apply f) upperHalf := by
  refine (continuousOn_finsetSum _ fun a _ => (T.lead a).continuous.comp_continuousOn
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.smul
      ((hf.continuousOn_fderiv_of_isOpen isOpen_upperHalf le_rfl).clm_apply
        continuousOn_const))).add (T.zeroth.continuous.comp_continuousOn hf.continuousOn)

omit [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] in
/-- The flux of a continuously differentiable field is continuously differentiable. -/
theorem contDiffOn_flux {f : Space → Triple} (hf : ContDiffOn ℝ 1 f upperHalf) (a : Fin 3) :
    ContDiffOn ℝ 1 (fun v => flux (f v) a) upperHalf := by
  have hc : ∀ b, ContDiffOn ℝ 1 (fun v => f v b) upperHalf := fun b =>
    (component b).contDiff.comp_contDiffOn hf
  refine ContDiffOn.sum fun b _ => ContDiffOn.sub ?_ (contDiffOn_const.mul ?_)
  · exact (hc b).inner ℝ ((symShift a).contDiff.comp_contDiffOn (hc b))
  · exact (hc b).inner ℝ ((symShift b).contDiff.comp_contDiffOn (hc a))

/-- An energy inequality for one transport and two operators. -/
theorem lintegral_norm_sq_le {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (S : FrameOperator Triple F) (T : FrameOperator Triple G) (σ : ℝ) {Ω : Set UpperHalfSpace3}
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {s : Γ → Space → ℝ}
    (hs : ∀ γ, ∀ v ∈ upperHalf, s γ v * s γ v = 1) {Φ : Space → Triple}
    (hΦ : IsInvariantField (fun γ v => s γ v • oneTransport γ.1 v) Φ)
    (hΦd : ContDiffOn ℝ 1 Φ upperHalf) {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf)
    (hsupp : ∀ v ∈ upperHalf, Φ v ≠ 0 → ∃ γ : Γ, chartMap γ.1 v ∈ K)
    (hS : ∀ γ : Γ, ∀ v ∈ upperHalf, ‖S.apply Φ (chartMap γ.1 v)‖ = ‖S.apply Φ v‖)
    (hT : ∀ γ : Γ, ∀ v ∈ upperHalf, ‖T.apply Φ (chartMap γ.1 v)‖ = ‖T.apply Φ v‖)
    (hle : ∀ v ∈ upperHalf, ‖Φ v‖ ^ 2 + σ * frameDivergence (fun w => flux (Φ w)) v ≤
      ‖S.apply Φ v‖ ^ 2 + ‖T.apply Φ v‖ ^ 2) :
    ∫⁻ p in Ω, ‖Φ p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure ≤
      (∫⁻ p in Ω, ‖S.apply Φ p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure) +
        ∫⁻ p in Ω, ‖T.apply Φ p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure := by
  have hΦn : ∀ γ : Γ, ∀ v ∈ upperHalf, ‖Φ (chartMap γ.1 v)‖ = ‖Φ v‖ := fun γ v hv => by
    rw [hΦ γ v hv, smul_apply, norm_smul, norm_oneTransport γ.1 hv]
    rcases mul_self_eq_one_iff.1 (hs γ v hv) with h | h <;> simp [h]
  have hSc := continuousOn_apply S hΦd
  have hTc := continuousOn_apply T hΦd
  have hX : ∀ a, ContDiffOn ℝ 1 (fun v => σ * flux (Φ v) a) upperHalf := fun a =>
    contDiffOn_const.mul (contDiffOn_flux hΦd a)
  have key := setLIntegral_le_of_divergence hΩ hK hKu (N := fun v => ‖Φ v‖ ^ 2)
    (e := fun v => ‖S.apply Φ v‖ ^ 2 + ‖T.apply Φ v‖ ^ 2) (X := fun v a => σ * flux (Φ v) a)
    (hΦd.continuousOn.norm.pow 2) ((hSc.norm.pow 2).add (hTc.norm.pow 2)) hX
    (fun _ _ => sq_nonneg _) (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun γ v hv => by simp only [hΦn γ v hv])
    (fun γ v hv => by simp only [hS γ v hv, hT γ v hv])
    (fun γ v hv a => by
      rw [hΦ γ v hv, smul_apply, flux_smul_oneTransport γ.1 hv (hs γ v hv), Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring)
    (fun v hv h => by
      have h0 : Φ v = 0 := by_contra fun h0 => let ⟨γ, hγ⟩ := hsupp v hv h0; h γ hγ
      simp [h0, flux])
    (fun v hv => by
      refine le_of_eq_of_le ?_ (hle v hv)
      have hd : ∀ a, DifferentiableAt ℝ (fun w => flux (Φ w) a) v := fun a =>
        ((contDiffOn_flux hΦd a).differentiableOn (by simp)).differentiableAt
          (isOpen_upperHalf.mem_nhds hv)
      simp only [frameDivergence, frameDeriv, fderiv_const_mul (hd _), smul_apply, smul_eq_mul,
        mul_sub, Finset.mul_sum]
      exact congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun a _ => by ring) (by ring)))
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine key.trans_eq ?_
  have hm : Measurable fun p : UpperHalfSpace3 =>
      ENNReal.ofReal (‖S.apply Φ p.toEuclidean‖ ^ 2) :=
    ((hSc.norm.pow 2).comp_continuous continuous_toEuclidean
      toEuclidean_mem_upperHalf).measurable.ennreal_ofReal
  rw [← lintegral_add_left hm]
  exact lintegral_congr fun p => ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)

/-- **Matsushima–Murakami inequality** on a fundamental domain, degree one. -/
theorem lintegral_norm_sq_le_dOne {Ω : Set UpperHalfSpace3}
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {Φ : Space → Triple}
    (hΦ : IsInvariantField (fun γ : Γ => oneTransport γ.1) Φ)
    (hΦd : ContDiffOn ℝ 1 Φ upperHalf) {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf)
    (hsupp : ∀ v ∈ upperHalf, Φ v ≠ 0 → ∃ γ : Γ, chartMap γ.1 v ∈ K)
    (hd : ∀ γ : Γ, ∀ v ∈ upperHalf, ‖dOne.apply Φ (chartMap γ.1 v)‖ = ‖dOne.apply Φ v‖)
    (hd' : ∀ γ : Γ, ∀ v ∈ upperHalf,
      ‖dZero.formalAdjoint.apply Φ (chartMap γ.1 v)‖ = ‖dZero.formalAdjoint.apply Φ v‖) :
    ∫⁻ p in Ω, ‖Φ p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure ≤
      (∫⁻ p in Ω, ‖dOne.apply Φ p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure) +
        ∫⁻ p in Ω, ‖dZero.formalAdjoint.apply Φ p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure :=
  lintegral_norm_sq_le dOne dZero.formalAdjoint 1 hΩ (s := fun _ _ => 1) (fun _ _ _ => one_mul _)
    (fun γ v hv => by simp only [one_smul]; exact hΦ γ v hv) hΦd hK hKu hsupp hd hd'
    fun v hv => by
      rw [one_mul]
      exact norm_sq_add_divergence_flux_le
        ((hΦd.differentiableOn (by simp)).differentiableAt (isOpen_upperHalf.mem_nhds hv))

/-- **Matsushima–Murakami inequality** on a fundamental domain, degree two. -/
theorem lintegral_norm_sq_le_dTwo {Ω : Set UpperHalfSpace3}
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {Φ : Space → Triple}
    (hΦ : IsInvariantField (fun γ : Γ => twoTransport γ.1) Φ)
    (hΦd : ContDiffOn ℝ 1 Φ upperHalf) {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf)
    (hsupp : ∀ v ∈ upperHalf, Φ v ≠ 0 → ∃ γ : Γ, chartMap γ.1 v ∈ K)
    (hd : ∀ γ : Γ, ∀ v ∈ upperHalf, ‖dTwo.apply Φ (chartMap γ.1 v)‖ = ‖dTwo.apply Φ v‖)
    (hd' : ∀ γ : Γ, ∀ v ∈ upperHalf,
      ‖dOne.formalAdjoint.apply Φ (chartMap γ.1 v)‖ = ‖dOne.formalAdjoint.apply Φ v‖) :
    ∫⁻ p in Ω, ‖Φ p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure ≤
      (∫⁻ p in Ω, ‖dTwo.apply Φ p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure) +
        ∫⁻ p in Ω, ‖dOne.formalAdjoint.apply Φ p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure :=
  lintegral_norm_sq_le dTwo dOne.formalAdjoint (-1) hΩ
    (s := fun γ v => (rotationMatrix γ.1 v).det)
    (fun γ v hv => det_rotationMatrix_mul_self γ.1 hv) hΦ hΦd hK hKu hsupp hd hd'
    fun v hv => by
      rw [neg_one_mul, ← sub_eq_add_neg]
      exact norm_sq_sub_divergence_flux_le
        ((hΦd.differentiableOn (by simp)).differentiableAt (isOpen_upperHalf.mem_nhds hv))

end Canon.EquivariantForm

end
