/-
The change of the relative Pontryagin integral under a change of frame.
-/
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Integrand
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The change of the relative Pontryagin integral

For a connection adapted to a frame `τ` near the boundary, the connection changed along the collar
to the frame `τ g` has as integral of its Pontryagin form that of the first less `1 / 24π²` times
the integral over the boundary of `tr (a ∧ a ∧ a)`, `a = g⁻¹ dg`.

* `Manifold3.KKT.integral_pontryaginForm_changedConnection`: the formula.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

/-- The function of the half-line coordinate in the integrand integrates to `-1 / 24π²`. -/
theorem integral_stepDensity {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in (0 : ℝ)..δ, 1 / (4 * Real.pi ^ 2) *
      ((collarStep δ t ^ 2 - collarStep δ t) * deriv (collarStep δ) t) =
      -(1 / (24 * Real.pi ^ 2)) := by
  set k := collarStep δ
  have hd : ∀ t, HasDerivAt (fun s => 1 / (4 * Real.pi ^ 2) * (k s ^ 3 / 3 - k s ^ 2 / 2))
      (1 / (4 * Real.pi ^ 2) * ((k t ^ 2 - k t) * deriv k t)) t := fun t => by
    have hk : HasDerivAt k (deriv k t) t :=
      ((contDiff_collarStep δ).differentiable (by simp) t).hasDerivAt
    have h := ((((hk.pow 3).div_const 3).sub ((hk.pow 2).div_const 2))).const_mul
      (1 / (4 * Real.pi ^ 2))
    convert! h using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (((continuous_const.mul ((((contDiff_collarStep δ).continuous.pow 2).sub
      (contDiff_collarStep δ).continuous).mul
        ((contDiff_collarStep δ).continuous_deriv (by simp))))).intervalIntegrable _ _)]
  have h0 : k 0 = 0 := collarStep_eq_zero hδ (by linarith)
  have h1 : k δ = 1 := collarStep_eq_one hδ (by linarith)
  simp only [h0, h1]
  ring

/-- Integrals over an interval of the line, as a Euclidean space. -/
theorem setIntegral_line {δ : ℝ} (hδ : 0 ≤ δ) (f : ℝ → ℝ) :
    ∫ v in {v : EuclideanSpace ℝ (Fin 1) | 0 < v 0 ∧ v 0 < δ}, f (v 0) =
      ∫ t in (0 : ℝ)..δ, f t := by
  have hmp : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 1))
  have hme : MeasurableEmbedding (fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding
  rw [intervalIntegral.integral_of_le hδ, integral_Ioc_eq_integral_Ioo,
    ← hmp.setIntegral_preimage_emb hme]
  rfl

/-- The basis of the parameters gives Lebesgue measure on the product. -/
theorem addHaar_collarBasis :
    collarBasis.addHaar =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  rw [collarBasis, Basis.addHaar_reindex, Basis.prod_addHaar, lineBasis, spaceBasis,
    Basis.addHaar_reindex, Basis.addHaar_reindex, OrthonormalBasis.addHaar_eq_volume,
    OrthonormalBasis.addHaar_eq_volume]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  (W : BordismB.Bounding (𝓡 3) M o)
  {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {g : M → EndThree}
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.carrier => TangentSpace boundingCorners x)}

variable (τ g cov) in
/-- The change of the Pontryagin form. -/
def changeForm (δ : ℝ) (q : W.carrier) :
    TangentSpace boundingCorners q [⋀^Fin 4]→L[ℝ] ℝ :=
  pontryaginForm (changedConnection W (frameMul τ g) cov δ) q - pontryaginForm cov q

variable (τ g cov) in
/-- The part of the change over the chart at `c`. -/
def changePiece (δ : ℝ) (c : M) (q : W.carrier) :
    TangentSpace boundingCorners q [⋀^Fin 4]→L[ℝ] ℝ :=
  collarLift W (fun p => (chartPartition (𝓡 3) M).1 c p.2) q • changeForm W τ g cov δ q

variable {W}

section

variable (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
  (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i x => τ x (EuclideanSpace.single i 1)) univ)
  (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g) (hgb : ∀ x, Function.Bijective (g x))
  {δ : ℝ} (hδ : 0 < δ)
  (hpar : ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace boundingCorners x),
    (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ →
      s (W.collar p) =
        mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i)) →
    ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → cov s (W.collar p) = 0)

include hcov hτ hg hgb hδ hpar

omit [T2Space M] in
/-- The change is carried by the middle of the collar. -/
theorem changeForm_eq_zero {q : W.carrier}
    (hq : ∀ p : EuclideanHalfSpace 1 × M, δ / 3 < p.1.1 0 → p.1.1 0 < δ → W.collar p ≠ q) :
    changeForm W τ g cov δ q = 0 := by
  have hτ' := isLocalFrameOn_frameMul τ hτ hg hgb
  have hcov' := contMDiff_changedConnection W hτ' hδ hcov
  by_cases h : ∃ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ ∧ W.collar p = q
  · obtain ⟨p, hp, rfl⟩ := h
    have hp' : p.1.1 0 ≤ δ / 3 := not_lt.1 fun h => hq p h hp rfl
    rw [changeForm, pontryaginForm_eq_zero_of_parallel hcov hτ hpar hp, sub_zero]
    refine ContinuousAlternatingMap.ext fun v => ?_
    obtain ⟨u, hu⟩ : ∃ u : Fin 4 → BoundingModel, (fun i =>
        mfderiv boundingCorners boundingCorners W.collar p (u i)) = v := by
      choose u hu using fun i => (((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv
        (by simp)).surjective (v i))
      exact ⟨u, funext fun i => (DFunLike.congr_fun
        ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv_coe (by simp)) _).symm.trans
        (hu i)⟩
    rw [← hu, pontryaginForm_changedConnection_collar hcov hτ hg hgb hδ hpar hp,
      collarStep_eq_zero hδ hp']
    show _ = (0 : ℝ)
    ring
  · rw [changeForm, pontryaginForm_changedConnection_eq hcov hτ' hδ fun p hp he => h ⟨p, hp, he⟩,
      sub_self]

omit [T2Space M] hpar in
/-- The change is continuous in charts. -/
theorem continuousInCharts_changeForm :
    ContinuousInCharts boundingCorners (changeForm W τ g cov δ) :=
  fun c v => ((continuousInCharts_pontryaginForm
    (contMDiff_changedConnection W (isLocalFrameOn_frameMul τ hτ hg hgb) hδ hcov)) c v).sub
      (continuousInCharts_pontryaginForm hcov c v)

/-- Each part is continuous in charts. -/
theorem continuousInCharts_changePiece (c : M) :
    ContinuousInCharts boundingCorners (changePiece W τ g cov δ c) := by
  intro d v x hx
  have hD := continuousInCharts_changeForm hcov hτ hg hgb hδ d v x hx
  by_cases hx' : x ∈ range W.collar
  · obtain ⟨p, rfl⟩ := hx'
    exact (((contMDiffAt_collarLift W (f := fun p => (chartPartition (𝓡 3) M).1 c p.2)
      ((((chartPartition (𝓡 3) M).1 c).contMDiff.comp
        contMDiff_snd) p)).continuousAt).continuousWithinAt).mul hD
  · have hz : ∀ᶠ y in 𝓝 x, changeForm W τ g cov δ y = 0 := by
      filter_upwards [(isCompact_collar_le W δ).isClosed.isOpen_compl.mem_nhds
        (fun h => hx' (image_subset_range _ _ h))] with y hy
      exact changeForm_eq_zero hcov hτ hg hgb hδ hpar fun p _ hp he => hy ⟨p, hp.le, he⟩
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      ((hz.filter_mono nhdsWithin_le_nhds).mono fun y hy => ?_) ?_
    · show changePiece W τ g cov δ c y _ = 0
      rw [changePiece, hy, smul_zero]
      rfl
    · show changePiece W τ g cov δ c x _ = 0
      rw [changePiece, hz.self_of_nhds, smul_zero]
      rfl

/-- Only finitely many parts are nonzero, and they add up to the change. -/
theorem sum_changePiece (S : Finset M)
    (hS : ∀ c x, (chartPartition (𝓡 3) M).1 c x ≠ 0 → c ∈ S) (q : W.carrier) :
    ∑ c ∈ S, changePiece W τ g cov δ c q = changeForm W τ g cov δ q := by
  by_cases hq : q ∈ range W.collar
  · obtain ⟨p, rfl⟩ := hq
    simp only [changePiece, collarLift_collar, ← Finset.sum_smul]
    have h1 : ∑ c ∈ S, (chartPartition (𝓡 3) M).1 c p.2 = 1 := by
      rw [← (chartPartition (𝓡 3) M).1.sum_eq_one (mem_univ p.2)]
      exact (finsum_eq_sum_of_support_subset _ fun c hc => hS c p.2 hc).symm
    rw [h1, one_smul]
  · have hz : changeForm W τ g cov δ q = 0 :=
      changeForm_eq_zero hcov hτ hg hgb hδ hpar fun p _ _ he => hq ⟨p, he⟩
    simp [changePiece, hz]

variable [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]

/-- **The integral of one part.** -/
theorem integral_changePiece (c : M) :
    Manifold.integral boundingCorners W.orientation (changePiece W τ g cov δ c) =
      -(1 / (24 * Real.pi ^ 2)) * ∫ y in (extChartAt (𝓡 3) c).target,
        ((chartPartition (𝓡 3) M).1 c ((extChartAt (𝓡 3) c).symm y) *
          frameSign (o.toFun ((extChartAt (𝓡 3) c).symm y))
            (fun i => tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm y)
              ((extChartAt (𝓡 3) c).symm y) (spaceBasis i))) •
        cubeTraceForm g ((extChartAt (𝓡 3) c).symm y) (fun i => tangentCoordChange (𝓡 3) c
          ((extChartAt (𝓡 3) c).symm y) ((extChartAt (𝓡 3) c).symm y)
            (spaceBasis (Fin.cast finrank_euclideanSpace_fin.symm i))) := by
  obtain rfl : ‹MeasurableSpace BoundingModel› = Prod.instMeasurableSpace :=
    (BorelSpace.measurable_eq).trans BorelSpace.measurable_eq.symm
  have h4 : 4 = finrank ℝ BoundingModel := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  set U : Set BoundingModel :=
    {v : EuclideanSpace ℝ (Fin 1) | 0 < v 0 ∧ v 0 < δ} ×ˢ (extChartAt (𝓡 3) c).target
  have hUm : MeasurableSet U :=
    (((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)).measurableSet).prod
      (isOpen_extChartAt_target c).measurableSet
  have hinj : InjOn (collarParam W c) U := by
    intro z hz w hw h
    have h' := W.injective_collar h
    refine Prod.ext ?_ ((extChartAt (𝓡 3) c).symm.injOn hz.2 hw.2 (congrArg Prod.snd h'))
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    have := congrArg (fun t : EuclideanHalfSpace 1 => t.1 0) (congrArg Prod.fst h')
    simpa only [collarParam_time hz.1.1.le, collarParam_time hw.1.1.le] using this
  rw [integral_eq_setIntegral_of_null boundingCorners W.orientation
    (continuousInCharts_changePiece hcov hτ hg hgb hδ hpar c) h4 collarBasis hUm
    (fun z hz => (hasMFDerivAt_collarParam W hz.1.1 hz.2).1) hinj fun x => ?_]
  · rw [addHaar_collarBasis]
    set F : EuclideanSpace ℝ (Fin 1) → ℝ := fun v => 1 / (4 * Real.pi ^ 2) *
      ((collarStep δ (v 0) ^ 2 - collarStep δ (v 0)) * deriv (collarStep δ) (v 0))
    set G : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
      ((chartPartition (𝓡 3) M).1 c ((extChartAt (𝓡 3) c).symm y) *
        frameSign (o.toFun ((extChartAt (𝓡 3) c).symm y))
          (fun i => tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm y)
            ((extChartAt (𝓡 3) c).symm y) (spaceBasis i))) •
      cubeTraceForm g ((extChartAt (𝓡 3) c).symm y) (fun i => tangentCoordChange (𝓡 3) c
        ((extChartAt (𝓡 3) c).symm y) ((extChartAt (𝓡 3) c).symm y)
          (spaceBasis (Fin.cast finrank_euclideanSpace_fin.symm i)))
    rw [setIntegral_congr_fun hUm (g := fun z => F z.1 * G z.2) fun z hz => ?_]
    · rw [setIntegral_prod_mul, setIntegral_line hδ.le fun t => 1 / (4 * Real.pi ^ 2) *
        ((collarStep δ t ^ 2 - collarStep δ t) * deriv (collarStep δ) t),
        integral_stepDensity hδ]
    · obtain ⟨⟨ht, htδ⟩, hy⟩ := hz
      simp only [changePiece, changeForm, F, G]
      rw [frameSign_collarParam W ht hy]
      have hzero : pontryaginForm cov (collarParam W c z) = 0 :=
        pontryaginForm_eq_zero_of_parallel hcov hτ hpar (by
          show ((𝓡∂ 1).symm z.1).1 0 < δ
          rw [collarParam_time ht.le]
          exact htδ)
      rw [hzero, sub_zero, ContinuousAlternatingMap.smul_apply,
        integrand_collarParam W hcov hτ hg hgb hδ hpar ht htδ hy h4
          finrank_euclideanSpace_fin.symm]
      rw [show collarLift W (fun p => (chartPartition (𝓡 3) M).1 c p.2) (collarParam W c z) =
        (chartPartition (𝓡 3) M).1 c ((extChartAt (𝓡 3) c).symm z.2) from collarLift_collar W _ _]
      simp only [smul_eq_mul]
      ring
  · refine measure_mono_null (fun y hy => ?_) (measure_empty (μ := collarBasis.addHaar))
    obtain ⟨-, hne, hmiss⟩ := hy
    apply hne
    set q := (extChartAt boundingCorners x).symm y
    by_cases hq : ∀ p : EuclideanHalfSpace 1 × M, δ / 3 < p.1.1 0 → p.1.1 0 < δ → W.collar p ≠ q
    · rw [changePiece, changeForm_eq_zero hcov hτ hg hgb hδ hpar hq, smul_zero]
    push Not at hq
    obtain ⟨p, hp, hpδ, hpq⟩ := hq
    by_cases hc : p.2 ∈ (extChartAt (𝓡 3) c).source
    · refine absurd ⟨(p.1.1, extChartAt (𝓡 3) c p.2),
        ⟨⟨lt_trans (by linarith) hp, hpδ⟩, (extChartAt (𝓡 3) c).map_source hc⟩, ?_⟩ hmiss
      rw [← hpq]
      show W.collar ((𝓡∂ 1).symm p.1.1, (extChartAt (𝓡 3) c).symm (extChartAt (𝓡 3) c p.2)) = _
      rw [(extChartAt (𝓡 3) c).left_inv hc,
        show (𝓡∂ 1).symm p.1.1 = p.1 from (𝓡∂ 1).left_inv p.1]
    · have h0 : (chartPartition (𝓡 3) M).1 c p.2 = 0 := by
        by_contra h
        exact hc ((chartPartition_isSubordinate (𝓡 3)) c (subset_tsupport _ h))
      rw [changePiece, ← hpq, collarLift_collar, h0, zero_smul]

/-- **The change of the relative Pontryagin integral under a change of frame.** -/
theorem integral_pontryaginForm_changedConnection :
    Manifold.integral boundingCorners W.orientation
        (pontryaginForm (changedConnection W (frameMul τ g) cov δ)) =
      Manifold.integral boundingCorners W.orientation (pontryaginForm cov) -
        1 / (24 * Real.pi ^ 2) * Manifold.integral (𝓡 3) o (cubeTraceForm g) := by
  classical
  have h4 : 4 = finrank ℝ BoundingModel := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  set S := ((chartPartition (𝓡 3) M).1.locallyFinite.finite_nonempty_of_compact).toFinset
  have hS : ∀ c x, (chartPartition (𝓡 3) M).1 c x ≠ 0 → c ∈ S := fun c x h => by
    simp only [S, Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨x, h⟩
  have hsum : ∀ T : Finset M,
      ContinuousInCharts boundingCorners (fun q => ∑ c ∈ T, changePiece W τ g cov δ c q) ∧
      Manifold.integral boundingCorners W.orientation
          (fun q => ∑ c ∈ T, changePiece W τ g cov δ c q) =
        ∑ c ∈ T, Manifold.integral boundingCorners W.orientation (changePiece W τ g cov δ c) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨fun d v => continuousOn_const.congr fun x _ => rfl, ?_⟩
      simp only [Finset.sum_empty, Manifold.integral]
      rw [dif_pos h4]
      exact finsum_eq_zero_of_forall_eq_zero fun c =>
        setIntegral_eq_zero_of_forall_eq_zero fun y _ => smul_zero _
    | insert a T ha ih =>
      have ha' := continuousInCharts_changePiece hcov hτ hg hgb hδ hpar a
      simp only [Finset.sum_insert ha]
      exact ⟨ha'.add boundingCorners ih.1, by
        rw [integral_add_of_continuousInCharts boundingCorners W.orientation ha' ih.1 h4, ih.2]⟩
  have hsplit : pontryaginForm (changedConnection W (frameMul τ g) cov δ) =
      fun q => pontryaginForm cov q + ∑ c ∈ S, changePiece W τ g cov δ c q := by
    funext q
    rw [sum_changePiece hcov hτ hg hgb hδ hpar S hS q, changeForm, add_sub_cancel]
  rw [hsplit, integral_add_of_continuousInCharts boundingCorners W.orientation
    (continuousInCharts_pontryaginForm hcov) (hsum S).1 h4, (hsum S).2,
    Finset.sum_congr rfl fun c _ => integral_changePiece hcov hτ hg hgb hδ hpar c,
    ← Finset.mul_sum, neg_mul, ← sub_eq_add_neg]
  congr 2
  have h3 : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  have h := chartSum_basis (𝓡 3) o (cubeTraceForm g) h3 (finBasis ℝ _) spaceBasis
    (fun c => ⇑((chartPartition (𝓡 3) M).1 c)) id
  rw [Manifold.integral, dif_pos h3]
  refine Eq.trans ?_ h
  rw [chartSum, finsum_eq_sum_of_support_subset (s := S) _ ?_]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [spaceBasis, Basis.addHaar_reindex, OrthonormalBasis.addHaar_eq_volume]
    rfl
  · intro c hc
    by_contra hcS
    apply hc
    refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
    have : (chartPartition (𝓡 3) M).1 c ((extChartAt (𝓡 3) c).symm y) = 0 := by
      by_contra h'
      exact hcS (hS c _ h')
    simp only [id_eq, this, zero_mul, zero_smul]

end

end Manifold3.KKT

end
