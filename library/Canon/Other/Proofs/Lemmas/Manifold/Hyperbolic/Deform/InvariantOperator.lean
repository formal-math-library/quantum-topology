import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameL2
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Operators that commute with a group of isometries

An operator in the frame that commutes with the pullbacks of smooth fields commutes with
periodisation, and so does its formal adjoint, by duality. Multiplication by a function changes
an image, also a weak one, by a term of order zero in the derivative of the function.

## Main results

* `Canon.IsInvariantOperator.formalAdjoint`
* `Canon.IsInvariantOperator.apply_periodise`
* `Canon.FrameOperator.IsWeakImage.smul`
-/

noncomputable section

open Set Topology MeasureTheory InnerProductSpace Filter
open scoped ContDiff RealInnerProductSpace

namespace Canon

open UpperHalfSpace3 EquivariantForm

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace FrameOperator

variable (T : FrameOperator E F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The value at a point depends on the field near it. -/
theorem apply_congr {f g : Space → E} {v : Space} (h : f =ᶠ[𝓝 v] g) :
    T.apply f v = T.apply g v := by
  simp [apply, frameDeriv, h.fderiv_eq, h.eq_of_nhds]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The operator is additive. -/
theorem apply_sum {ι : Type*} (s : Finset ι) {f : ι → Space → E} {v : Space}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) v) :
    T.apply (fun w => ∑ i ∈ s, f i w) v = ∑ i ∈ s, T.apply (f i) v := by
  simp only [apply, frameDeriv, fderiv_fun_sum hf, sum_apply, Finset.smul_sum,
    map_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The image of a product with a function. -/
theorem apply_smul {χ : Space → ℝ} {f : Space → E} {v : Space} (hχ : DifferentiableAt ℝ χ v)
    (hf : DifferentiableAt ℝ f v) :
    T.apply (fun w => χ w • f w) v =
      χ v • T.apply f v + ∑ j, frameDeriv j χ v • T.lead j (f v) := by
  simp [apply, frameDeriv, fderiv_fun_smul hχ hf, smul_add, Finset.sum_add_distrib, map_add,
    map_smul, Finset.smul_sum, smul_smul, mul_comm (v 2)]
  abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The operator is linear. -/
theorem apply_add_smul {f g : Space → E} {v : Space} (hf : DifferentiableAt ℝ f v)
    (hg : DifferentiableAt ℝ g v) (c : ℝ) :
    T.apply (fun w => f w + c • g w) v = T.apply f v + c • T.apply g v := by
  simp [apply, frameDeriv, fderiv_fun_add hf (hg.fun_const_smul c), fderiv_fun_const_smul hg c,
    smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm c]
  abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The image of a smooth field is smooth. -/
theorem contDiffOn_apply {f : Space → E} (hf : ContDiffOn ℝ ∞ f upperHalf) :
    ContDiffOn ℝ ∞ (T.apply f) upperHalf :=
  (ContDiffOn.sum fun j _ => (T.lead j).contDiff.comp_contDiffOn
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn.smul
      ((hf.fderiv_of_isOpen isOpen_upperHalf (by simp)).clm_apply contDiffOn_const))).add
    (T.zeroth.contDiff.comp_contDiffOn hf)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The image of a test field is a test field with no larger support. -/
theorem isTest_apply {f : Space → E} (hf : IsTest f) :
    IsTest (T.apply f) ∧ tsupport (T.apply f) ⊆ tsupport f := by
  have hs : tsupport (T.apply f) ⊆ tsupport f := closure_minimal (fun v hv => by
    by_contra h
    refine hv ?_
    simp [apply, frameDeriv, image_eq_zero_of_notMem_tsupport h,
      image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_fderiv_subset ℝ h')])
    (isClosed_tsupport _)
  exact ⟨⟨contDiff_of_tsupport_subset_upperHalf (T.contDiffOn_apply hf.contDiff.contDiffOn)
    (hs.trans hf.tsupport_subset), hf.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hf.tsupport_subset⟩, hs⟩

end FrameOperator

omit [FiniteDimensional ℝ E] in
/-- Pairings change variables along a pullback. -/
theorem IsTransport.integral_inner_pullField {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {R : Γ → Space → E →L[ℝ] E} (hR : IsTransport R) (γ : Γ) (f g : Space → E) :
    ∫ v, ⟪pullField R γ f v, g v⟫ ∂halfMeasure =
      ∫ v, ⟪f v, pullField R γ⁻¹ g v⟫ ∂halfMeasure := by
  rw [← measurePreserving_toEuclidean.integral_comp measurableEmbedding_toEuclidean,
    ← measurePreserving_toEuclidean.integral_comp measurableEmbedding_toEuclidean,
    ← (measurePreserving_isometryEquiv γ.1).integral_comp γ.1.toHomeomorph.measurableEmbedding
      (fun p => ⟪f p.toEuclidean, pullField R γ⁻¹ g p.toEuclidean⟫)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hv := toEuclidean_mem_upperHalf p
  simp only [pullField, chartMap_toEuclidean, inv_inv, Subgroup.coe_inv,
    IsometryEquiv.inv_apply_self]
  rw [← hR.inner_map γ hv]
  congr 1
  rw [← chartMap_toEuclidean]
  have h := hR.map_mul γ γ⁻¹ _ (mapsTo_chartMap γ.1 hv) (f (chartMap γ.1 p.toEuclidean))
  rw [mul_inv_cancel, hR.map_one _ (mapsTo_chartMap γ.1 hv), ← chartMap_mul, ← Subgroup.coe_mul,
    inv_mul_cancel, Subgroup.coe_one, chartMap_one hv] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
/-- A pullback of a test field, cut off outside the half-space, is a test field. -/
theorem IsTransport.isTest_pullField {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {R : Γ → Space → E →L[ℝ] E} (hR : IsTransport R) (γ : Γ) {ξ : Space → E} (hξ : IsTest ξ) :
    IsTest (upperHalf.indicator (pullField R γ ξ)) := by
  have hK : IsCompact (chartMap (γ⁻¹).1 '' tsupport ξ) := hξ.hasCompactSupport.image_of_continuousOn
    ((contDiffOn_chartMap _).continuousOn.mono hξ.tsupport_subset)
  have hKu : chartMap (γ⁻¹).1 '' tsupport ξ ⊆ upperHalf :=
    (image_mono hξ.tsupport_subset).trans (mapsTo_chartMap _).image_subset
  have hs : tsupport (upperHalf.indicator (pullField R γ ξ)) ⊆ chartMap (γ⁻¹).1 '' tsupport ξ :=
    closure_minimal (fun v hv => by
      by_contra h
      refine hv ?_
      by_cases hu : v ∈ upperHalf
      · rw [indicator_of_mem hu, pullField, image_eq_zero_of_notMem_tsupport fun h' => h
          ⟨_, h', by rw [← chartMap_mul, Subgroup.coe_inv, inv_mul_cancel, chartMap_one hu]⟩,
          map_zero]
      · rw [indicator_of_notMem hu]) hK.isClosed
  exact ⟨contDiff_of_tsupport_subset_upperHalf
    ((hR.contDiffOn_pullField le_rfl γ hξ.contDiff.contDiffOn).congr
      fun v hv => indicator_of_mem hv _) (hs.trans hKu),
    hK.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hKu⟩

/-- The operator commutes with pullbacks of smooth fields. -/
def IsInvariantOperator {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    (R : Γ → Space → E →L[ℝ] E) (R' : Γ → Space → F →L[ℝ] F) (T : FrameOperator E F) : Prop :=
  ∀ (γ : Γ) (f : Space → E), ContDiffOn ℝ ∞ f upperHalf → ∀ v ∈ upperHalf,
    T.apply (pullField R γ f) v = pullField R' γ (T.apply f) v

namespace IsInvariantOperator

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {R : Γ → Space → E →L[ℝ] E}
  {R' : Γ → Space → F →L[ℝ] F} {T : FrameOperator E F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- An invariant operator commutes with periodisation of test fields. -/
theorem apply_periodise [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] (hR : IsTransport R)
    (h : IsInvariantOperator R R' T) {ξ : Space → E} (hξ : IsTest ξ) {v : Space}
    (hv : v ∈ upperHalf) :
    T.apply (periodise R ξ) v = periodise R' (T.apply ξ) v := by
  have h0 : ∀ w ∉ tsupport ξ, ξ w = 0 := fun w hw => image_eq_zero_of_notMem_tsupport hw
  have h1 : ∀ w ∉ tsupport ξ, T.apply ξ w = 0 := fun w hw =>
    image_eq_zero_of_notMem_tsupport fun h' => hw ((T.isTest_apply hξ).2 h')
  obtain ⟨C, hC, hCv, hCu⟩ : ∃ C : Set Space, IsCompact C ∧ C ∈ 𝓝 v ∧ C ⊆ upperHalf := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_upperHalf v hv
    exact ⟨Metric.closedBall v (r / 2), isCompact_closedBall _ _,
      Metric.closedBall_mem_nhds _ (half_pos hr),
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball⟩
  have hfin := finite_chartMap_mem (Γ := Γ) hC hCu hξ.hasCompactSupport hξ.tsupport_subset
  have hev : periodise R ξ =ᶠ[𝓝 v] fun w => ∑ γ ∈ hfin.toFinset, pullField R γ ξ w := by
    filter_upwards [hCv] with w hw
    exact IsTransport.periodise_eq_sum h0 (hCu hw) fun γ hγ => hfin.mem_toFinset.2 ⟨w, hw, hγ⟩
  rw [T.apply_congr hev, T.apply_sum _ fun γ _ => ((hR.contDiffOn_pullField le_rfl γ
      hξ.contDiff.contDiffOn).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hv),
    IsTransport.periodise_eq_sum h1 hv fun γ hγ =>
      hfin.mem_toFinset.2 ⟨v, mem_of_mem_nhds hCv, hγ⟩]
  exact Finset.sum_congr rfl fun γ _ => h γ ξ hξ.contDiff.contDiffOn v hv

/-- The formal adjoint of an invariant operator is invariant. -/
theorem formalAdjoint (hR : IsTransport R) (hR' : IsTransport R')
    (h : IsInvariantOperator R R' T) : IsInvariantOperator R' R T.formalAdjoint := by
  intro γ f hf v hv
  have hpf := hR'.contDiffOn_pullField le_rfl γ hf
  have hA := T.formalAdjoint.contDiffOn_apply hpf
  have hB := hR.contDiffOn_pullField le_rfl γ (T.formalAdjoint.contDiffOn_apply hf)
  refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure Space)) ?_ isOpen_upperHalf
    hA.continuousOn hB.continuousOn hv
  rw [EventuallyEq, ae_restrict_iff' isOpen_upperHalf.measurableSet]
  set d : Space → E := fun w =>
    T.formalAdjoint.apply (pullField R' γ f) w - pullField R γ (T.formalAdjoint.apply f) w
    with hd
  suffices ∀ᵐ w ∂(volume : Measure Space), w ∈ upperHalf → d w = 0 by
    filter_upwards [this] with w hw hwu
    exact sub_eq_zero.1 (hw hwu)
  have hdc : ContinuousOn (fun w => (w 2 ^ 3)⁻¹ • d w) upperHalf :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.pow 3).inv₀
      fun w hw => pow_ne_zero _ (ne_of_gt hw)).smul (hA.continuousOn.sub hB.continuousOn)
  have key : ∀ᵐ w ∂(volume : Measure Space), w ∈ upperHalf → (w 2 ^ 3)⁻¹ • d w = 0 := by
    refine isOpen_upperHalf.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hdc.locallyIntegrableOn isOpen_upperHalf.measurableSet) fun g hg hgc hgs =>
        ext_inner_right ℝ fun e => ?_
    have hge : IsTest fun w => g w • e := ⟨hg.smul contDiff_const, hgc.smul_right,
      (closure_mono (Function.support_smul_subset_left _ _)).trans hgs⟩
    have hpge := hR.isTest_pullField γ⁻¹ hge
    have hint : ∀ {a : Space → E}, ContinuousOn a upperHalf → ∀ {b : Space → E}, IsTest b →
        Integrable (fun w => ⟪a w, b w⟫) halfMeasure := fun {a} ha {b} hb =>
      integrable_halfMeasure (ha.inner hb.contDiff.continuous.continuousOn)
        ((closure_mono fun w (hw : ⟪a w, b w⟫ ≠ 0) (h0 : b w = 0) => hw (by simp [h0])).trans
          hb.tsupport_subset)
        (hb.hasCompactSupport.mono fun w (hw : ⟪a w, b w⟫ ≠ 0) (h0 : b w = 0) =>
          hw (by simp [h0]))
    have heq : ∫ w, ⟪d w, g w • e⟫ ∂halfMeasure = 0 := by
      simp only [hd, inner_sub_left]
      rw [integral_sub (hint hA.continuousOn hge) (hint hB.continuousOn hge), sub_eq_zero,
        T.formalAdjoint.integral_inner_apply (hpf.of_le (by simp)) hge,
        T.formalAdjoint_formalAdjoint, hR'.integral_inner_pullField,
        hR.integral_inner_pullField]
      have hcut : ∫ w, ⟪T.formalAdjoint.apply f w, pullField R γ⁻¹ (fun w => g w • e) w⟫
            ∂halfMeasure = ∫ w, ⟪T.formalAdjoint.apply f w,
              upperHalf.indicator (pullField R γ⁻¹ fun w => g w • e) w⟫ ∂halfMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_upperHalf] with w hw
        rw [indicator_of_mem hw]
      rw [hcut, T.formalAdjoint.integral_inner_apply (hf.of_le (by simp)) hpge,
        T.formalAdjoint_formalAdjoint]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_upperHalf] with w hw
      rw [T.apply_congr (Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hw)
        fun x hx => indicator_of_mem hx _), h γ⁻¹ _ hge.contDiff.contDiffOn w hw]
    rw [inner_zero_left, real_inner_comm, ← integral_inner, ← heq, integral_halfMeasure]
    · exact integral_congr_ae (ae_of_all _ fun w => by
        simp [real_inner_smul_right, real_inner_comm e]; ring)
    · exact fun w hw => by
        simp [image_eq_zero_of_notMem_tsupport fun h' => hw (hgs h')]
    · exact (continuous_of_tsupport_subset_upperHalf
        (hg.continuous.continuousOn.smul hdc)
        ((closure_mono (Function.support_smul_subset_left _ _)).trans hgs)
        ).integrable_of_hasCompactSupport hgc.smul_right
  filter_upwards [key] with w hw hwu
  simpa [(ne_of_gt hwu : w 2 ≠ 0)] using hw hwu

end IsInvariantOperator

/-- Multiplication by a smooth function changes a weak image by a term of order zero. -/
theorem FrameOperator.IsWeakImage.smul {T : FrameOperator E F} {f : Space → E} {g : Space → F}
    (h : T.IsWeakImage f g) {χ : Space → ℝ} (hχ : ContDiffOn ℝ ∞ χ upperHalf)
    (hf : ∀ K : Set Space, IsCompact K → K ⊆ upperHalf → IntegrableOn f K halfMeasure)
    (hg : ∀ K : Set Space, IsCompact K → K ⊆ upperHalf → IntegrableOn g K halfMeasure) :
    T.IsWeakImage (fun v => χ v • f v)
      fun v => χ v • g v + ∑ j, frameDeriv j χ v • T.lead j (f v) := by
  intro ξ hξ
  have hχd : ∀ j, ContinuousOn (frameDeriv j χ) upperHalf := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.smul
      ((hχ.continuousOn_fderiv_of_isOpen isOpen_upperHalf (by simp)).clm_apply continuousOn_const)
  have hχξ : IsTest fun v => χ v • ξ v :=
    ⟨contDiff_of_tsupport_subset_upperHalf (hχ.smul hξ.contDiff.contDiffOn)
      ((closure_mono (Function.support_smul_subset_right _ _)).trans hξ.tsupport_subset),
    hξ.hasCompactSupport.smul_left,
    (closure_mono (Function.support_smul_subset_right _ _)).trans hξ.tsupport_subset⟩
  have hint : ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {a : Space → G},
      (∀ K : Set Space, IsCompact K → K ⊆ upperHalf → IntegrableOn a K halfMeasure) →
      ∀ {b : Space → G}, ContinuousOn b upperHalf → (∀ v ∉ tsupport ξ, b v = 0) →
      Integrable (fun v => ⟪a v, b v⟫) halfMeasure := by
    intro G _ _ a ha b hb h0
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport ξ) ?_
      fun v hv => by simp [h0 v hv]
    obtain ⟨M, hM⟩ :=
      hξ.hasCompactSupport.exists_bound_of_continuousOn (hb.mono hξ.tsupport_subset)
    refine (((ha _ hξ.hasCompactSupport hξ.tsupport_subset).norm.const_mul M)).mono'
      ((ha _ hξ.hasCompactSupport hξ.tsupport_subset).1.inner
        ((hb.mono hξ.tsupport_subset).aestronglyMeasurable
          (isClosed_tsupport ξ).measurableSet)) ?_
    filter_upwards [ae_restrict_mem (isClosed_tsupport ξ).measurableSet] with v hv
    exact (norm_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr; exact hM v hv)
  have hξ0 : ∀ v ∉ tsupport ξ, ξ v = 0 := fun v hv => image_eq_zero_of_notMem_tsupport hv
  have hTξ0 : ∀ v ∉ tsupport ξ, T.formalAdjoint.apply ξ v = 0 := fun v hv =>
    image_eq_zero_of_notMem_tsupport fun h' => hv ((T.formalAdjoint.isTest_apply hξ).2 h')
  have hsum : ContinuousOn
      (fun v => ∑ j, frameDeriv j χ v • ContinuousLinearMap.adjoint (T.lead j) (ξ v)) upperHalf :=
    continuousOn_finsetSum _ fun j _ => (hχd j).smul
      ((ContinuousLinearMap.adjoint (T.lead j)).continuous.comp_continuousOn
        hξ.contDiff.continuous.continuousOn)
  have hl : ∀ v, ⟪χ v • g v + ∑ j, frameDeriv j χ v • T.lead j (f v), ξ v⟫ = ⟪g v, χ v • ξ v⟫ +
      ⟪f v, ∑ j, frameDeriv j χ v • ContinuousLinearMap.adjoint (T.lead j) (ξ v)⟫ := fun v => by
    simp [inner_add_left, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
  rw [funext hl, integral_add (hint hg (b := fun v => χ v • ξ v)
      (hχ.continuousOn.smul hξ.contDiff.continuous.continuousOn)
      fun v hv => by simp [hξ0 v hv])
    (hint hf hsum fun v hv => by simp [hξ0 v hv]), h _ hχξ, ← integral_add
      (hint hf (T.formalAdjoint.contDiffOn_apply hχξ.contDiff.contDiffOn).continuousOn
        fun v hv => image_eq_zero_of_notMem_tsupport fun h' => hv
          ((closure_mono (Function.support_smul_subset_right _ _))
            ((T.formalAdjoint.isTest_apply hχξ).2 h')))
      (hint hf hsum fun v hv => by simp [hξ0 v hv])]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_upperHalf] with v hv
  rw [T.formalAdjoint.apply_smul
    ((hχ.differentiableOn (by simp)).differentiableAt (isOpen_upperHalf.mem_nhds hv))
    (hξ.contDiff.differentiable (by simp) v)]
  simp [FrameOperator.formalAdjoint, inner_add_right, inner_sum, real_inner_smul_left,
    real_inner_smul_right, inner_neg_right]

end Canon

end
