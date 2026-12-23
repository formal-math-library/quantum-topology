/-
The splitting of the configurations into the slice and the exact one-forms.
-/
import Canon.Lemmas.Manifold.FrameHodge.ExactPart
import Canon.Lemmas.SeibergWitten.Invariance.Spaces
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.CompactResolvent
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.CubeLinearization.Basic
import Canon.Lemmas.SeibergWitten.FrameTransport.Symmetric
import Canon.Lemmas.SeibergWitten.Invariance.Spaces.Basic
import Canon.Lemmas.SeibergWitten.Invariance.Decomposition.Basic

/-!
# The slice and the exact forms

Up to the differential of a function of class `L²_2` every configuration lies in the slice, and
the closure of the slice in square mean is orthogonal to the differentials.  So a square
integrable pair which is orthogonal to the slice and to the differentials of smooth functions
vanishes.

## Main results

* `SeibergWitten.inner_sliceTarget_exact`: the orthogonality.
* `SeibergWitten.exists_slice_add_exact`: the splitting.
* `SeibergWitten.eq_zero_of_orthogonal_slice_exact`: the slice and the differentials span.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A co-closed one-form is orthogonal to the differentials of smooth functions. -/
theorem inner_sliceValue_smooth (he : IsLocalFrameOn I E ∞ e univ) (f : coclosedSlice he)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
    ⟪sliceValue he f, pairEmbedding (frameVolume e) (exactPair he (FrameHodge.smoothJet he hw))⟫
      = 0 := by
  have hcs : HasCompactSupport w := HasCompactSupport.of_compactSpace w
  let π : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have hd := fun i => ((f.1.2 i).clm_comp (π i)) w hw hcs
  simp only [π, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, smul_eq_mul] at hd
  have hwc := hw.continuous
  have hc : ∀ i, Continuous fun x => frameDivergence he i x * w x := fun i =>
    (continuous_frameDivergence he i).mul hwc
  have hdw : ∀ i, Continuous (frameDeriv e i w) := fun i => continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hw.of_le (by simp)) le_rfl
  have := isFiniteMeasure_frameVolume he
  have ha : ∀ i, Integrable (fun x => (f.1.1 x).1.2 i) (frameVolume e) := fun i =>
    (((π i).comp (ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ))
      (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)))).comp_memLp' (Lp.memLp f.1.1)).integrable one_le_two
  have hbound : ∀ {g : M → ℝ}, Continuous g → ∀ i,
      Integrable (fun x => g x * (f.1.1 x).1.2 i) (frameVolume e) := fun {g} hg i => by
    obtain ⟨C, hC⟩ := (HasCompactSupport.of_compactSpace g).exists_bound_of_continuous hg
    exact (ha i).bdd_mul hg.aestronglyMeasurable (ae_of_all _ hC)
  have key : ∀ i, ∫ x, frameDeriv e i w x * (f.1.1 x).1.2 i ∂frameVolume e =
      -∫ x, w x * (((f.1.1 x).2 i).2 i + frameDivergence he i x * (f.1.1 x).1.2 i)
        ∂frameVolume e := by
    intro i
    obtain ⟨h1, -, h3⟩ := hd i
    simp only [add_mul, mul_add] at h3 ⊢
    rw [integral_add (hbound (hdw i) i) (hbound (hc i) i)] at h3
    have e2 : (fun x => w x * (frameDivergence he i x * (f.1.1 x).1.2 i)) =
        fun x => frameDivergence he i x * w x * (f.1.1 x).1.2 i := funext fun x => by ring
    rw [integral_add h1 (e2 ▸ hbound (hc i) i), e2]
    linarith
  rw [sliceValue, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inner_pairEmbedding]
  have hval : ∀ᵐ x ∂frameVolume e,
      ⟪tripleEquiv (pairToTriple (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) f.1 x)),
        tripleEquiv (pairToTriple (exactPair he (FrameHodge.smoothJet he hw) x))⟫ =
      ∑ i, frameDeriv e i w x * (f.1.1 x).1.2 i := by
    filter_upwards [coeFn_jetValue he f.1, coeFn_exactPair he (FrameHodge.smoothJet he hw),
      FrameHodge.coeFn_smoothJet he hw] with x h1 h2 h3
    rw [h1, h2, h3]
    simp [inner_tripleEquiv_eq_add, dotProduct, mul_comm]
  refine (integral_congr_ae hval).trans ?_
  rw [integral_finsetSum _ fun i _ => hbound (hdw i) i, Finset.sum_congr rfl fun i _ => key i,
    Finset.sum_neg_distrib, neg_eq_zero]
  have hi : ∀ i, Integrable (fun x => w x *
      (((f.1.1 x).2 i).2 i + frameDivergence he i x * (f.1.1 x).1.2 i)) (frameVolume e) := fun i =>
    ((hd i).1.add (hbound (hc i) i)).congr (ae_of_all _ fun x => by
      simp only [Pi.add_apply]
      ring)
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [mem_coclosedSlice.1 f.2] with x hx
  rw [← Finset.mul_sum, hx, mul_zero, Pi.zero_apply]

/-- **The closure of the slice is orthogonal to the differentials.** -/
theorem inner_sliceTarget_exact (he : IsLocalFrameOn I E ∞ e univ) (y : sliceTarget he)
    (v : ↥(frameSobolevJets ℝ he)) :
    ⟪(y : Lp TripleSpace 2 (frameVolume e)), pairEmbedding (frameVolume e) (exactPair he v)⟫
      = 0 := by
  set T := (pairEmbedding (frameVolume e)).comp (exactPair he)
  obtain ⟨w, hw, hlim⟩ := FrameHodge.exists_seq_smoothJet_tendsto he v
  have h : ∀ g : ↥(frameSobolevJets ℝ he),
      (∀ f, ⟪sliceValue he f, T g⟫ = 0) → ⟪(y : Lp TripleSpace 2 (frameVolume e)), T g⟫ = 0 := by
    intro g hg
    refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const) y.2
    rintro _ ⟨f, rfl⟩
    exact hg f
  refine h v fun f => tendsto_nhds_unique
    ((((innerSL ℝ (sliceValue he f)).comp T).continuous.tendsto v).comp hlim)
    (tendsto_const_nhds.congr fun n => (inner_sliceValue_smooth he f (hw n)).symm)

/-- **The splitting**: a configuration is a configuration of the slice plus a differential. -/
theorem exists_slice_add_exact (he : IsLocalFrameOn I E ∞ e univ) (b : Configuration he) :
    ∃ (s : coclosedSlice he) (v : ↥(frameSobolevJets ℝ he)),
      jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) b = jetValue he _ s.1 + exactPair he v := by
  obtain ⟨P, hP⟩ := exists_jetComp he (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  obtain ⟨N, hN⟩ := exists_jetComp he (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ))
  obtain ⟨f, df, hf, hdf, hdiv⟩ := FrameHodge.exists_exactPart he (P b)
  have hmem : MemLp (fun x => (f x, (df.1 x).1)) 2 (frameVolume e) :=
    (((ContinuousLinearMap.inl ℝ ℝ (Fin 3 → ℝ)).comp_memLp' hf.1).add
      (((ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
        (Fin 3 → Fin 3 → ℝ))).comp_memLp' (Lp.memLp df.1))).ae_eq (ae_of_all _ fun x => by simp)
  set v := sobolevJetOf he (fun x => (f x, (df.1 x).1)) hmem fun i => hdf i
  have hv : ∀ᵐ x ∂frameVolume e, v.1 x = (f x, (df.1 x).1) := sobolevJetOf_ae he _ _ _
  refine ⟨⟨b - N df, mem_coclosedSlice.2 ?_⟩, v, ?_⟩
  · filter_upwards [Lp.coeFn_sub b.1 (N df).1, hN df, hP b, hdiv] with x h1 h2 h3 h4
    rw [show (b - N df).1 x = b.1 x - (N df).1 x from h1, h2]
    rw [h3] at h4
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_snd'] at h4 ⊢
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h4 ⊢
    linarith
  · refine Lp.ext ?_
    show ⇑(jetValue he _ b) =ᵐ[_]
      ⇑(jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) (b - N df) + exactPair he v)
    filter_upwards [coeFn_jetValue he b, Lp.coeFn_add (jetValue he _ (b - N df)) (exactPair he v),
      coeFn_jetValue he (b - N df), coeFn_exactPair he v, hv, Lp.coeFn_sub b.1 (N df).1, hN df]
      with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, Pi.add_apply, h3, h4, h5, show (b - N df).1 x = b.1 x - (N df).1 x from h6, h7]
    ext <;> simp

/-- A square integrable pair orthogonal to the slice and to the differentials of smooth functions
vanishes. -/
theorem eq_zero_of_orthogonal_slice_exact (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hs : ∀ f, ⟪pairEmbedding (frameVolume e) Y, sliceValue he f⟫ = 0)
    (hd : ∀ (w : M → ℝ) (hw : ContMDiff I 𝓘(ℝ) ∞ w), ⟪pairEmbedding (frameVolume e) Y,
      pairEmbedding (frameVolume e) (exactPair he (FrameHodge.smoothJet he hw))⟫ = 0) :
    Y = 0 := by
  have hd' : ∀ v, ⟪pairEmbedding (frameVolume e) Y,
      pairEmbedding (frameVolume e) (exactPair he v)⟫ = 0 := fun v => by
    obtain ⟨w, hw, hlim⟩ := FrameHodge.exists_seq_smoothJet_tendsto he v
    exact tendsto_nhds_unique ((((innerSL ℝ (pairEmbedding (frameVolume e) Y)).comp
      ((pairEmbedding (frameVolume e)).comp (exactPair he))).continuous.tendsto v).comp hlim)
      (tendsto_const_nhds.congr fun n => (hd _ (hw n)).symm)
  have hb : ∀ b : Configuration he, ⟪pairEmbedding (frameVolume e) Y,
      pairEmbedding (frameVolume e) (jetValue he _ b)⟫ = 0 := fun b => by
    obtain ⟨s, v, h⟩ := exists_slice_add_exact he b
    rw [h, map_add, inner_add_right, hd', add_zero]
    exact hs s
  have h0 : pairEmbedding (frameVolume e) Y = 0 := by
    refine (compactResolvent_linearizationL hE he hu 0).eq_zero_of_forall_inner_incl fun b => ?_
    obtain ⟨P, hP⟩ := exists_jetComp he tripleToPair
    refine Eq.trans ?_ (hb (P b))
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLp
        ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) Y,
      ContinuousLinearMap.coeFn_compLp
        ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple)
        (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) (P b)), coeFn_tripleIncl he b,
      coeFn_jetValue he (P b), hP b] with x h1 h2 h3 h4 h5
    refine (congrArg₂ (fun p q : TripleSpace => ⟪p, q⟫) h1 h3).trans
      ((?_ : _ = _).trans (congrArg₂ (fun p q : TripleSpace => ⟪p, q⟫) h1 h2).symm)
    rw [h4, h5]
    simp [inner_tripleEquiv_eq_add, pairToTriple_apply]
  refine Lp.ext ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) Y,
    Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e),
    Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2 h3
  have h4 : tripleEquiv (pairToTriple (Y x)) = 0 :=
    h1.symm.trans ((congrArg (fun F : Lp TripleSpace 2 (frameVolume e) => F x) h0).trans h3)
  rw [map_eq_zero_iff _ tripleEquiv.injective] at h4
  simp only [pairToTriple_apply, Prod.ext_iff] at h4
  rw [h2]
  exact Prod.ext h4.1 h4.2.1

end SeibergWitten
