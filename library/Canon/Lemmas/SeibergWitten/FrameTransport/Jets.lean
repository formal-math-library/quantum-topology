/-
Configurations of two frames are the same space up to a bounded linear bijection.
-/
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.SeibergWitten.FrameTransport.Pointwise

/-!
# Configurations in two frames

On a closed manifold the configuration spaces of two frames are isomorphic as Banach spaces: the
spinor is kept and the one-form is read in the other frame.  The weak derivatives are those of
`SeibergWitten.transportJet`.

## Main results

* `SeibergWitten.exists_transportLp`: coefficients between `L²` spaces of comparable measures.
* `SeibergWitten.exists_configurationTransport`: the isomorphism.
-/

open MeasureTheory Set Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace SeibergWitten

/-- A continuous field of linear maps between square integrable functions of two measures, the
second bounded by a multiple of the first. -/
theorem exists_transportLp {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] {ν ν' : Measure M} {C : ℝ≥0} (hν : ν' ≤ C • ν)
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : M → V →L[ℝ] W} (hA : Continuous A) :
    ∃ T : Lp V 2 ν →L[ℝ] Lp W 2 ν', ∀ f, ⇑(T f) =ᵐ[ν'] fun x => A x (f x) := by
  obtain ⟨T, hT⟩ := exists_coefficientLp (ν := ν) hA
  have hac : ν' ≪ ν := (Measure.absolutelyContinuous_of_le hν).trans
    (Measure.absolutelyContinuous_of_le_smul le_rfl)
  have hν' : ν' ≤ (C : ℝ≥0∞) • ν := hν
  have hm : ∀ g : Lp W 2 ν, MemLp g 2 ν' := fun g =>
    (Lp.memLp g).of_measure_le_smul ENNReal.coe_ne_top hν'
  let R : Lp W 2 ν →ₗ[ℝ] Lp W 2 ν' :=
    { toFun := fun g => (hm g).toLp
      map_add' := fun g h => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (hac.ae_eq (Lp.coeFn_add g h))
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (hac.ae_eq (Lp.coeFn_smul c g)) }
  have hb : ∀ g, ‖R g‖ ≤ ((C : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * ‖g‖ := fun g => by
    show ‖(hm g).toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ?_ (Lp.eLpNorm_ne_top _))
      ((eLpNorm_mono_measure _ hν').trans (le_of_eq ?_))
    · exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top
    · rw [eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul]
  refine ⟨(R.mkContinuous _ hb).comp T, fun f => ?_⟩
  exact ((hm (T f)).coeFn_toLp).trans (hac.ae_eq (hT f))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The jet in another frame as a field of linear maps. -/
theorem exists_continuous_transportJet (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) :
    ∃ A : M → ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) →L[ℝ]
        (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)),
      Continuous A ∧ ∀ x J, A x J = transportJet he e' x J := by
  have hlin : ∀ x, IsLinearMap ℝ (transportJet he e' x) := fun x =>
    { map_add := fun J K => by
        refine Prod.ext (Prod.ext rfl (funext fun m => ?_))
          (funext fun i => Prod.ext ?_ (funext fun j => ?_))
        · simp [transportJet, mul_add, Finset.sum_add_distrib]
        · simp [transportJet, smul_add, Finset.sum_add_distrib]
        · simp [transportJet, mul_add, Finset.sum_add_distrib]
          abel
      map_smul := fun c J => by
        refine Prod.ext (Prod.ext rfl (funext fun m => ?_))
          (funext fun i => Prod.ext ?_ (funext fun j => ?_))
        · simp [transportJet, Finset.mul_sum, mul_left_comm]
        · simp [transportJet, Finset.smul_sum, smul_comm c]
        · simp only [transportJet, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, mul_add]
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun k _ => by ring }
  refine ⟨fun x => LinearMap.toContinuousLinearMap (IsLinearMap.mk' _ (hlin x)),
    continuous_toContinuousLinearMap fun J => ?_, fun x J => rfl⟩
  have hA : ∀ i j, Continuous fun x => frameMatrix he e' x i j := fun i j =>
    (contMDiff_frameMatrix he he' i j).continuous
  have hdA : ∀ i j l, Continuous (frameDeriv e' i fun y => frameMatrix he e' y j l) :=
    fun i j l => continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he' i).continuous
      (contMDiff_frameMatrix he he' j l) (m := ∞) (by exact_mod_cast le_top)
  show Continuous fun x => transportJet he e' x J
  simp only [transportJet]
  fun_prop

/-- The spinor of a configuration in another frame. -/
theorem isWeakFrameDeriv_transportSpinor (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (c : Configuration he) (i : Fin 3) :
    IsWeakFrameDeriv he' i (fun x => (c.1 x).1.1)
      fun x => ∑ k, frameMatrix he e' x i k • ((c.1 x).2 k).1 :=
  IsWeakFrameDeriv.of_frames he he' (g := fun k x => ((c.1 x).2 k).1)
    (fun k => (c.2 k).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))) i

omit [T2Space M] [CompactSpace M] in
/-- A component of the one-form of a configuration is locally integrable. -/
theorem locallyIntegrable_configurationForm {he : IsLocalFrameOn I E ∞ e univ}
    (c : Configuration he) (l : Fin 3) :
    LocallyIntegrable (fun x => (c.1 x).1.2 l) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h : MemLp (fun x => (c.1 x).1) 2 (frameVolume e) := (Lp.memLp c.1).fst
  exact MemLp.locallyIntegrable (memLp_pi_iff.1 h.snd l) one_le_two

omit [T2Space M] [CompactSpace M] in
/-- A weak derivative of a component of the one-form of a configuration. -/
theorem isWeakFrameDeriv_configurationForm {he : IsLocalFrameOn I E ∞ e univ}
    (c : Configuration he) (k l : Fin 3) :
    IsWeakFrameDeriv he k (fun x => (c.1 x).1.2 l) (fun x => ((c.1 x).2 k).2 l) :=
  (c.2 k).clm_comp ((ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)))

/-- The one-form of a configuration in another frame. -/
theorem isWeakFrameDeriv_transportForm (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (c : Configuration he) (i : Fin 3) :
    IsWeakFrameDeriv he' i (fun x m => ∑ n, frameMatrix he e' x m n * (c.1 x).1.2 n)
      fun x j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * (c.1 x).1.2 l
        + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * ((c.1 x).2 k).2 l) :=
  isWeakFrameDeriv_pi fun j => isWeakFrameDeriv_sum_frameMatrix_mul he he'
    (a := fun l x => (c.1 x).1.2 l) (da := fun k l x => ((c.1 x).2 k).2 l)
    (locallyIntegrable_configurationForm c) (isWeakFrameDeriv_configurationForm c) i j

/-- The transported jet of a configuration is a jet of class `L²_1` of the other frame. -/
theorem mem_frameSobolevJets_transportJet (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (c : Configuration he)
    {F : Lp ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2 (frameVolume e')}
    (hF : ∀ᵐ x ∂frameVolume e', F x = transportJet he e' x (c.1 x)) :
    F ∈ frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ)) he' := fun i => by
  refine ((isWeakFrameDeriv_transportSpinor he he' c i).prodMk
    (isWeakFrameDeriv_transportForm he he' c i)).congr ?_ ?_
  all_goals
    filter_upwards [hF] with x hx
    rw [hx]
    rfl

/-- The forward map of configurations. -/
theorem exists_configurationTransport_forward (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) :
    ∃ T : Configuration he →L[ℝ] Configuration he',
      ∀ c, ∀ᵐ x ∂frameVolume e', (T c).1 x = transportJet he e' x (c.1 x) := by
  obtain ⟨A, hA, hAe⟩ := exists_continuous_transportJet he he'
  obtain ⟨R, hR⟩ : ∃ R, ∀ x, frameRatio he e' x ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_range (contMDiff_frameRatio he he').continuous).bddAbove
    exact ⟨R, fun x => hR ⟨x, rfl⟩⟩
  have hν : frameVolume e' ≤ R.toNNReal • frameVolume e := by
    rw [frameVolume_eq_withDensity_frameRatio he he']
    refine (withDensity_mono (g := fun _ => (R.toNNReal : ℝ≥0∞))
      (ae_of_all _ fun x => ?_)).trans (le_of_eq ?_)
    · exact ENNReal.ofReal_le_ofReal (hR x)
    · rw [withDensity_const]
      rfl
  obtain ⟨T, hT⟩ := exists_transportLp hν hA
  have hmem : ∀ c : Configuration he, T c.1 ∈ frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ)) he' :=
    fun c => mem_frameSobolevJets_transportJet he he' c (by
      filter_upwards [hT c.1] with x hx
      exact hx.trans (hAe x _))
  exact ⟨(T.comp (frameSobolevJets _ he).subtypeL).codRestrict _ hmem, fun c => by
    filter_upwards [hT c.1] with x hx
    exact hx.trans (hAe x _)⟩

/-- A configuration is determined by its spinor and its one-form. -/
theorem configuration_ext_fst {he : IsLocalFrameOn I E ∞ e univ} {c d : Configuration he}
    (h : ∀ᵐ x ∂frameVolume e, (c.1 x).1 = (d.1 x).1) : c = d := by
  refine Subtype.ext (Lp.ext ?_)
  have hd : ∀ i, (fun x => (c.1 x).2 i) =ᵐ[frameVolume e] fun x => (d.1 x).2 i := fun i =>
    (c.2 i).ae_eq ((d.2 i).congr (h.mono fun x hx => hx.symm) (ae_eq_refl _))
  filter_upwards [h, ae_all_iff.2 hd] with x h1 h2
  exact Prod.ext h1 (funext h2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The matrices of two frames in each other are inverse. -/
theorem frameMatrix_mul_frameMatrix (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M) (m l : Fin 3) :
    ∑ n, frameMatrix he' e x m n * frameMatrix he e' x n l = if m = l then 1 else 0 := by
  have h1 : ∑ n, frameMatrix he' e x m n • e' n x = e m x := sum_frameMatrix_smul he' e m x
  have h2 := congrArg (he.coeff l x) h1
  simp only [map_sum, map_smul, smul_eq_mul] at h2
  refine h2.trans ?_
  have hb : he.toBasisAt (mem_univ x) m = e m x := he.toBasisAt_coe (mem_univ x) m
  rw [IsLocalFrameOn.coeff, dif_pos (mem_univ x)]
  show (he.toBasisAt (mem_univ x)).repr (e m x) l = _
  rw [← hb, Module.Basis.repr_self, Finsupp.single_apply]

/-- **Configurations of two frames.**  The spinor is kept and the one-form is read in the other
frame; this is a bounded linear bijection. -/
theorem exists_configurationTransport (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) :
    ∃ T : Configuration he ≃L[ℝ] Configuration he',
      ∀ c, ∀ᵐ x ∂frameVolume e', (T c).1 x = transportJet he e' x (c.1 x) := by
  obtain ⟨T, hT⟩ := exists_configurationTransport_forward he he'
  obtain ⟨S, hS⟩ := exists_configurationTransport_forward he' he
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hac' := frameVolume_absolutelyContinuous_of_frames he' he
  have hST : ∀ c, S (T c) = c := fun c => configuration_ext_fst (by
    filter_upwards [hS (T c), hac' (hT c)] with x h1 h2
    rw [h1, show (T c).1 x = transportJet he e' x (c.1 x) from h2]
    refine Prod.ext rfl (funext fun m => ?_)
    simp only [transportJet, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, frameMatrix_mul_frameMatrix he he']
    simp)
  have hTS : ∀ c, T (S c) = c := fun c => configuration_ext_fst (by
    filter_upwards [hT (S c), hac (hS c)] with x h1 h2
    rw [h1, show (S c).1 x = transportJet he' e x (c.1 x) from h2]
    refine Prod.ext rfl (funext fun m => ?_)
    simp only [transportJet, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, frameMatrix_mul_frameMatrix he' he]
    simp)
  exact ⟨ContinuousLinearEquiv.equivOfInverse T S hST hTS, hT⟩

end SeibergWitten
