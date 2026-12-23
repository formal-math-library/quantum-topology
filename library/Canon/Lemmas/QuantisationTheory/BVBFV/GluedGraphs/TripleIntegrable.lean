/-
The product of two pieces and seam points is integrable.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.SeamMaps

/-!
# The product of two pieces along the seam is integrable

The weighted product of regular factors of two pieces and of the frames at seam points is
integrable over the boxes of charts.  For a seam of positive dimension almost all its coordinates
are those of distinct points in both pieces, where an integrable function dominates it.

## Main definitions

* `QuantisationTheory.BVBFV.jointSwap`: the common coordinates of both pieces, reordered.

## Main results

* `QuantisationTheory.BVBFV.ae_mem_seamSeparated`
* `QuantisationTheory.BVBFV.integrableOn_tripleValue`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k K m : ℕ}

/-- On a seam of positive dimension almost all coordinates of distinct points of the seam and of
distinct points of a piece are those of distinct points together, the bulk points off the
boundary. -/
theorem ae_mem_seamSeparated {P : PolarisedManifold n} {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S]
    (hn : 1 ≤ n) {σ : S → P.N} (hσ : Continuous σ) (hσi : Injective σ) (c : Fin K → P.M)
    (e : Fin k → S) (e' : Fin m → P.N) :
    ∀ᵐ z ∂((volume : Measure (PowerVector n k)).prod
        (volume : Measure (ConfigurationVector n K m))),
      z.1 ∈ powerTarget e → z.2 ∈ configurationTarget (n := n) c e' →
        z ∈ seamSeparated σ c e e' := by
  have := sigmaFinite_volume_configuration (n := n) (K := K) (m := m)
  have hsep : MeasurableSet (seamSeparated (K := K) (m := m) σ c e e') :=
    measurableSet_seamSeparated hσ c e e'
  have hmeas : MeasurableSet {z : PowerVector n k × ConfigurationVector n K m |
      z.1 ∈ powerTarget e → z.2 ∈ configurationTarget (n := n) c e' →
        z ∈ seamSeparated σ c e e'} := by
    have h : {z : PowerVector n k × ConfigurationVector n K m | z.1 ∈ powerTarget e →
        z.2 ∈ configurationTarget (n := n) c e' → z ∈ seamSeparated σ c e e'} =
        (powerTarget e ×ˢ configurationTarget (n := n) c e')ᶜ ∪ seamSeparated σ c e e' := by
      ext z
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_prod]
      tauto
    rw [h]
    exact ((measurableSet_powerTarget.prod measurableSet_target).compl).union hsep
  refine (Measure.ae_prod_iff_ae_ae hmeas).2 (Eventually.of_forall fun v => ?_)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hne : ∀ b r, ∀ᵐ u : ConfigurationVector n K m,
      u.2 b ≠ extChartAt (𝓡 n) (e' b) (σ ((extChartAt (𝓡 n) (e r)).symm (v r))) := fun b r => by
    have hq : Measure.QuasiMeasurePreserving (fun u : ConfigurationVector n K m => u.2 b)
        volume volume := by
      have := sigmaFinite_volume_tuple K (n + 1)
      have := sigmaFinite_volume_tuple m n
      exact (Measure.quasiMeasurePreserving_eval
          (fun _ : Fin m => (volume : Measure (EuclideanSpace ℝ (Fin n)))) b).comp
        Measure.quasiMeasurePreserving_snd
    exact hq.ae (Measure.ae_ne volume _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null
      fun w : Fin K => volume_height_eq_zero (n := n) (m := m) w),
    eventually_all.2 fun b => eventually_all.2 fun r => hne b r] with u h0 hu hv ht
  refine ⟨hv.1, ht.1, ht.2.1, ht.2.2.1, ?_, fun w hw => h0 (mem_iUnion.2 ⟨w, hw⟩)⟩
  refine Fin.append_injective_iff.2 ⟨hσi.comp hv.2, ht.2.2.2, fun r b h => hu b r ?_⟩
  rw [h]
  exact ((extChartAt (𝓡 n) (e' b)).right_inv (ht.2.1 b)).symm

variable (n k) in
/-- The coordinates of two pieces and of seam points, in the order of the common coordinates. -/
def jointSwap (K₁ m₁ K₂ m₂ : ℕ) :
    ((ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) × PowerVector n k) ≃L[ℝ]
      JointVector n k K₁ m₁ K₂ m₂ :=
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm

/-- The reordering preserves Lebesgue measure. -/
theorem measurePreserving_jointSwap {K₁ m₁ K₂ m₂ : ℕ} :
    MeasurePreserving (jointSwap n k K₁ m₁ K₂ m₂) ((volume.prod volume).prod volume)
      (jointVolume n k K₁ m₁ K₂ m₂) := by
  have := sigmaFinite_volume_configuration (n := n) (K := K₁) (m := m₁)
  have := sigmaFinite_volume_configuration (n := n) (K := K₂) (m := m₂)
  have := sigmaFinite_volume_tuple k n
  exact ((measurePreserving_prodAssoc (volume : Measure (PowerVector n k))
    (volume : Measure (ConfigurationVector n K₁ m₁))
    (volume : Measure (ConfigurationVector n K₂ m₂))).symm MeasurableEquiv.prodAssoc).comp
      Measure.measurePreserving_swap

variable {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P) {K₁ K₂ m₁ m₂ : ℕ}

/-- The standard vectors of both pieces and of the seam points, in the common coordinates. -/
theorem exists_tripleBasis (n k K₁ m₁ K₂ m₂ : ℕ) :
    ∃ B : Basis (Fin (K₁ * (n + 1) + m₁ * n + (K₂ * (n + 1) + m₂ * n) + k * n)) ℝ
        (JointVector n k K₁ m₁ K₂ m₂),
      ⇑B = ⇑(jointSwap n k K₁ m₁ K₂ m₂) ∘
        pairFrame (pairFrame (configurationBasis n K₁ m₁) (configurationBasis n K₂ m₂))
          (seamBasis n k ∘ Fin.cast (show k * n = 0 * (n + 1) + k * n by simp)) := by
  refine ⟨(((((configurationBasis n K₁ m₁).prod (configurationBasis n K₂ m₂)).reindex
      finSumFinEquiv).prod ((seamBasis n k).reindex (finCongr
        (show 0 * (n + 1) + k * n = k * n by simp)))).reindex finSumFinEquiv).map
      (jointSwap n k K₁ m₁ K₂ m₂).toLinearEquiv, funext fun i => ?_⟩
  simp only [comp_apply, Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    Basis.reindex_apply]
  induction i using Fin.addCases with
  | left i => induction i using Fin.addCases <;> simp [pairFrame]
  | right i => simp [pairFrame]

variable {G₁ : GaugeData n P₁.M P₁.N} {G₂ : GaugeData n P₂.M P₂.N}
  (L₁ : List (PointFactor n K₁ (k + m₁) P₁.M P₁.N))
  (L₂ : List (PointFactor n K₂ (k + m₂) P₂.M P₂.N))
  (p : ((Fin K₁ → P₁.M) × (Fin m₁ → P₁.N)) × ((Fin K₂ → P₂.M) × (Fin m₂ → P₂.N)))
  (e : Fin k → Gl.S)

/-- The product in the common coordinates of both pieces. -/
theorem tripleValue_eq_jointIntegrand
    {B : Basis (Fin (K₁ * (n + 1) + m₁ * n + (K₂ * (n + 1) + m₂ * n) + k * n)) ℝ
      (JointVector n k K₁ m₁ K₂ m₂)}
    (hB : ⇑B = ⇑(jointSwap n k K₁ m₁ K₂ m₂) ∘
        pairFrame (pairFrame (configurationBasis n K₁ m₁) (configurationBasis n K₂ m₂))
          (seamBasis n k ∘ Fin.cast (show k * n = 0 * (n + 1) + k * n by simp)))
    (z : (ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) × PowerVector n k) :
    tripleValue Gl (factorForms G₁ L₁) (factorForms G₂ L₂) p e z =
      pieceWeight p.1.1 p.1.2 z.1.1 * pieceWeight p.2.1 p.2.2 z.1.2 *
          seamWeight Gl.seamOrientation e (fun r => (extChartAt (𝓡 n) (e r)).symm (z.2 r)) *
        jointIntegrand Gl.seam₁ Gl.seam₂ G₁ G₂ p.1.1 p.2.1 e p.1.2 p.2.2 id id [] L₁ L₂ B
          (jointSwap n k K₁ m₁ K₂ m₂ z) := by
  set T := ((chartTangent p.1.1 p.1.2 z.1.1).prodMap (chartTangent p.2.1 p.2.2 z.1.2)).prodMap
    (powerTangent e z.2)
  have hframe : ∀ {K m : ℕ} {Q : PolarisedManifold n} (c : Fin K → Q.M) (e' : Fin m → Q.N)
      (u : ConfigurationVector n K m), configurationFrame c (configurationBulkPoint c u) e'
        (configurationBoundaryPoint e' u) =
        ⇑(chartTangent c e' u) ∘ ⇑(configurationBasis n K m) := fun c e' u => funext fun i =>
    (_root_.BVBFV.configurationFrame_eq_chartTangent c e' u i).trans
      (congrArg (chartTangent c e' u) (_root_.BVBFV.configurationBasis_apply i).symm)
  have hF : pairFrame
      (pairFrame (configurationFrame p.1.1 (configurationBulkPoint p.1.1 z.1.1) p.1.2
        (configurationBoundaryPoint p.1.2 z.1.1)) (configurationFrame p.2.1
          (configurationBulkPoint p.2.1 z.1.2) p.2.2 (configurationBoundaryPoint p.2.2 z.1.2)))
      (powerFrame fun r =>
        seamPointFrame (e r) ((extChartAt (𝓡 n) (e r)).symm (z.2 r))) =
      ⇑(T.comp ((jointSwap n k K₁ m₁ K₂ m₂).symm : JointVector n k K₁ m₁ K₂ m₂ →L[ℝ] _)) ∘
        ⇑B := by
    have hs := powerTangent_comp_seamBasis e z.2
    funext i
    simp only [comp_apply, ContinuousLinearMap.comp_apply, hB, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, hframe, T]
    induction i using Fin.addCases with
    | left i => induction i using Fin.addCases <;> simp [pairFrame]
    | right i =>
      have h := congrFun hs (Fin.cast (by simp) i)
      simp only [comp_apply] at h
      simp [pairFrame, h, Prod.ext_iff]
  simp only [tripleValue, jointIntegrand, pieceWeight]
  refine congrArg₂ (· * ·) rfl ?_
  rw [hF, ← _root_.BVBFV.wedgeValue_map_comp, List.map_append]
  simp only [jointFactors, List.map_nil, List.nil_append]
  refine congrArg (fun l => wedgeValue l B) (congrArg₂ (· ++ ·) ?_ ?_) <;>
  · simp only [factorForms, List.map_map]
    rfl

variable {L₁ L₂ p e}

/-- The product of regular factors is continuous at distinct points of both pieces. -/
theorem continuousOn_jointIntegrand_nil (hi₁ : G₁.incl = P₁.incl)
    (hη₁ : IsSmoothOnTwoPoints P₁ G₁.eta) (hi₂ : G₂.incl = P₂.incl)
    (hη₂ : IsSmoothOnTwoPoints P₂ G₂.eta) (hL₁ : ∀ j ∈ L₁, j.IsRegular)
    (hL₂ : ∀ j ∈ L₂, j.IsRegular) {N : ℕ} (B : Basis (Fin N) ℝ (JointVector n k K₁ m₁ K₂ m₂)) :
    ContinuousOn (jointIntegrand Gl.seam₁ Gl.seam₂ G₁ G₂ p.1.1 p.2.1 e p.1.2 p.2.2 id id [] L₁ L₂ B)
      (jointSeparated Gl.seam₁ Gl.seam₂ p.1.1 p.2.1 e p.1.2 p.2.2 id id) := by
  unfold jointIntegrand
  simp only [jointFactors_eq_map, List.map_nil, List.nil_append]
  refine _root_.BVBFV.continuousOn_wedgeValue _ _ _ (fun j hj => ?_) _ continuousOn_const
  simp only [List.mem_append, List.mem_map, comp_apply] at hj
  rcases hj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (firstPiece (K₂ := K₂) (m₂ := m₂)
      (n := n) (K₁ := K₁) (m₁ := m₁) (id : Fin k → Fin k)) :
        (PowerVector n k × ConfigurationVector n K₁ m₁) [⋀^Fin i.degree]→L[ℝ] ℝ →L[ℝ]
          JointVector n k K₁ m₁ K₂ m₂ [⋀^Fin i.degree]→L[ℝ] ℝ).continuous.comp_continuousOn
      ((continuousOn_value_seamFrame (isSeamMap_seam₁ Gl) hi₁ hη₁ (hL₁ i hi) p.1.1 (e ∘ id)
        p.1.2).comp (firstPiece _).continuous.continuousOn fun z hz => hz.2.1)
  · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (secondPiece (K₁ := K₁) (m₁ := m₁)
      (n := n) (K₂ := K₂) (m₂ := m₂) (id : Fin k → Fin k)) :
        (PowerVector n k × ConfigurationVector n K₂ m₂) [⋀^Fin i.degree]→L[ℝ] ℝ →L[ℝ]
          JointVector n k K₁ m₁ K₂ m₂ [⋀^Fin i.degree]→L[ℝ] ℝ).continuous.comp_continuousOn
      ((continuousOn_value_seamFrame (isSeamMap_seam₂ Gl) hi₂ hη₂ (hL₂ i hi) p.2.1 (e ∘ id)
        p.2.2).comp (secondPiece _).continuous.continuousOn fun z hz => hz.2.2)

variable (n k) in
/-- The coordinates of the seam and of the second piece among those of two pieces. -/
theorem quasiMeasurePreserving_seam_snd (K₁ m₁ K₂ m₂ : ℕ) :
    Measure.QuasiMeasurePreserving
      (fun z : (ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) × PowerVector n k =>
        (z.2, z.1.2)) ((volume.prod volume).prod volume) (volume.prod volume) := by
  have := sigmaFinite_volume_configuration (n := n) (K := K₁) (m := m₁)
  have := sigmaFinite_volume_configuration (n := n) (K := K₂) (m := m₂)
  have := sigmaFinite_volume_tuple k n
  exact Measure.quasiMeasurePreserving_fst.comp
    (((measurePreserving_prodAssoc (volume : Measure (PowerVector n k))
        (volume : Measure (ConfigurationVector n K₂ m₂))
        (volume : Measure (ConfigurationVector n K₁ m₁))).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id (volume : Measure (PowerVector n k))).prod
        Measure.measurePreserving_swap).comp
          Measure.measurePreserving_swap)).quasiMeasurePreserving

/-- Almost all coordinates in the boxes are those of distinct points of both pieces. -/
theorem ae_mem_jointSeparated (hn : 1 ≤ n) :
    ∀ᵐ z ∂(((volume : Measure (ConfigurationVector n K₁ m₁)).prod
        (volume : Measure (ConfigurationVector n K₂ m₂))).prod
          (volume : Measure (PowerVector n k))),
      z ∈ (configurationTarget (n := n) p.1.1 p.1.2 ×ˢ configurationTarget (n := n) p.2.1 p.2.2) ×ˢ
          (univ.pi fun r => (extChartAt (𝓡 n) (e r)).target) →
        jointSwap n k K₁ m₁ K₂ m₂ z ∈
          jointSeparated Gl.seam₁ Gl.seam₂ p.1.1 p.2.1 e p.1.2 p.2.2 id id := by
  have := sigmaFinite_volume_configuration (n := n) (K := K₁) (m := m₁)
  have := sigmaFinite_volume_configuration (n := n) (K := K₂) (m := m₂)
  have := sigmaFinite_volume_tuple k n
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_mem_powerTarget (fun h => absurd h (by omega)) e),
    (Measure.quasiMeasurePreserving_fst.comp
      measurePreserving_jointSwap.quasiMeasurePreserving).ae
        (ae_mem_seamSeparated hn Gl.seam₁_spec.1.continuous Gl.seam₁_spec.2.1.injective
          p.1.1 e p.1.2),
    (quasiMeasurePreserving_seam_snd n k K₁ m₁ K₂ m₂).ae
      (ae_mem_seamSeparated hn Gl.seam₂_spec.1.continuous Gl.seam₂_spec.2.1.injective
        p.2.1 e p.2.2)] with z hp h₁ h₂ hz
  exact ⟨(hp hz.2).1, h₁ (hp hz.2) hz.1.1, h₂ (hp hz.2) hz.1.2⟩

/-- **The product is integrable.** -/
theorem integrableOn_tripleValue (hn : 1 ≤ n) (hi₁ : G₁.incl = P₁.incl)
    (hη₁ : IsSmoothOnTwoPoints P₁ G₁.eta) (hi₂ : G₂.incl = P₂.incl)
    (hη₂ : IsSmoothOnTwoPoints P₂ G₂.eta) (hL₁ : ∀ j ∈ L₁, j.IsRegular)
    (hL₂ : ∀ j ∈ L₂, j.IsRegular)
    (p : ((Fin K₁ → P₁.M) × (Fin m₁ → P₁.N)) × ((Fin K₂ → P₂.M) × (Fin m₂ → P₂.N)))
    (e : Fin k → Gl.S) :
    IntegrableOn (tripleValue Gl (factorForms G₁ L₁) (factorForms G₂ L₂) p e)
      ((configurationTarget p.1.1 p.1.2 ×ˢ configurationTarget p.2.1 p.2.2) ×ˢ
        (univ.pi fun r => (extChartAt (𝓡 n) (e r)).target))
      ((volume.prod volume).prod volume) := by
  classical
  have := sigmaFinite_volume_configuration (n := n) (K := K₁) (m := m₁)
  have := sigmaFinite_volume_configuration (n := n) (K := K₂) (m := m₂)
  have := sigmaFinite_volume_tuple k n
  obtain ⟨B, hB⟩ := exists_tripleBasis n k K₁ m₁ K₂ m₂
  set Φ := jointSwap n k K₁ m₁ K₂ m₂
  set box := (configurationTarget (n := n) p.1.1 p.1.2 ×ˢ
    configurationTarget (n := n) p.2.1 p.2.2) ×ˢ (univ.pi fun r => (extChartAt (𝓡 n) (e r)).target)
  have hbox : MeasurableSet box := (measurableSet_target.prod measurableSet_target).prod
    (MeasurableSet.univ_pi fun r => Manifold.measurableSet_extChartAt_target _ (e r))
  set J := jointSeparated (K₁ := K₁) (K₂ := K₂) (m₁ := m₁) (m₂ := m₂) Gl.seam₁ Gl.seam₂
    p.1.1 p.2.1 e p.1.2 p.2.2 (id : Fin k → Fin k) id
  have hJm : MeasurableSet J := measurableSet_jointSeparated Gl.seam₁_spec.1.continuous
    Gl.seam₂_spec.1.continuous
  set A := box ∩ Φ ⁻¹' J
  have hA : MeasurableSet A := hbox.inter (hJm.preimage Φ.continuous.measurable)
  have hAe : A =ᵐ[((volume : Measure (ConfigurationVector n K₁ m₁)).prod
      (volume : Measure (ConfigurationVector n K₂ m₂))).prod (volume : Measure (PowerVector n k))]
      box := eventuallyEq_set.2 ((ae_mem_jointSeparated Gl hn).mono fun z hz => ⟨fun h => h.1,
    fun h => ⟨h, hz h⟩⟩)
  refine IntegrableOn.congr_set_ae ?_ hAe.symm
  -- Where the weights do not vanish the coordinates lie in a compact set.
  let Qs : Set (PowerVector n k) := univ.pi fun r =>
    extChartAt (𝓡 n) (e r) '' tsupport ((Manifold.chartPartition (𝓡 n) Gl.S).1 (e r))
  have hsrc : ∀ r, tsupport ((Manifold.chartPartition (𝓡 n) Gl.S).1 (e r)) ⊆
      (extChartAt (𝓡 n) (e r)).source := fun r => by
    rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡 n) Gl.S).2 (e r)
  have hQs : IsCompact Qs := isCompact_univ_pi fun r =>
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (e r)).mono (hsrc r))
  obtain ⟨g, hg, hg0, hgb⟩ := exists_jointDomination (c₁ := p.1.1) (c₂ := p.2.1) (e := e)
    (e₁ := p.1.2) (e₂ := p.2.2) (ρ₁ := id) (ρ₂ := id) (isSeamMap_seam₁ Gl) (isSeamMap_seam₂ Gl)
    hi₁ hη₁ hi₂ hη₂ (L₀ := []) (by simp) hL₁ hL₂ B
    (Q := (Qs ×ˢ pieceBox (n := n) p.1.1 p.1.2) ×ˢ pieceBox (n := n) p.2.1 p.2.2)
    ((hQs.prod (isCompact_pieceBox p.1.1 p.1.2).1).prod (isCompact_pieceBox p.2.1 p.2.2).1)
    fun z hz => ⟨fun r => ((extChartAt (𝓡 n) (e r)).mapsTo.mono_left (hsrc r)).image_subset
        (hz.1.1 r (mem_univ r)),
      ((isCompact_pieceBox p.1.1 p.1.2).2 _ hz.1.2).1,
      ((isCompact_pieceBox p.1.1 p.1.2).2 _ hz.1.2).2,
      ((isCompact_pieceBox p.2.1 p.2.2).2 _ hz.2).1, ((isCompact_pieceBox p.2.1 p.2.2).2 _ hz.2).2⟩
  refine Integrable.mono' ((measurePreserving_jointSwap.integrable_comp
    hg.aestronglyMeasurable).2 hg).integrableOn ?_ ((ae_restrict_mem hA).mono fun z hz => ?_)
  · refine (ContinuousOn.congr ?_ fun z _ =>
      tripleValue_eq_jointIntegrand Gl L₁ L₂ p e hB z).aestronglyMeasurable hA
    refine ((((continuousOn_pieceWeight p.1.1 p.1.2).comp
      (continuous_fst.comp continuous_fst).continuousOn fun z hz =>
        ⟨hz.1.1.1.1, hz.1.1.1.2.1⟩).mul
      ((continuousOn_pieceWeight p.2.1 p.2.2).comp
        (continuous_snd.comp continuous_fst).continuousOn fun z hz =>
          ⟨hz.1.1.2.1, hz.1.1.2.2.1⟩)).mul
      ((continuousOn_seamWeight Gl.seamOrientation e).comp continuous_snd.continuousOn
        fun z hz r => hz.1.2 r (mem_univ r))).mul ?_
    exact (continuousOn_jointIntegrand_nil Gl hi₁ hη₁ hi₂ hη₂ hL₁ hL₂ B).comp
      Φ.continuous.continuousOn fun z hz => hz.2
  · rw [tripleValue_eq_jointIntegrand Gl L₁ L₂ p e hB z, Real.norm_eq_abs, abs_mul]
    set w := pieceWeight p.1.1 p.1.2 z.1.1 * pieceWeight p.2.1 p.2.2 z.1.2 *
      seamWeight Gl.seamOrientation e (fun r => (extChartAt (𝓡 n) (e r)).symm (z.2 r)) with hwdef
    rcases eq_or_ne w 0 with hw | hw
    · simpa [hw] using hg0 (Φ z)
    obtain ⟨hw', hw₀⟩ := mul_ne_zero_iff.1 hw
    obtain ⟨hw₁, hw₂⟩ := mul_ne_zero_iff.1 hw'
    have hle : |w| ≤ 1 := by
      simp only [hwdef, abs_mul]
      exact mul_le_one₀ (mul_le_one₀ (_root_.BVBFV.abs_weightSign_le _ _) (abs_nonneg _)
        (_root_.BVBFV.abs_weightSign_le _ _)) (abs_nonneg _) (abs_seamWeight_le _ _ _)
    refine (mul_le_of_le_one_left (abs_nonneg _) hle).trans (hgb (Φ z) ⟨?_, hz.2⟩)
    exact ⟨⟨fun r _ => mem_of_seamWeight_ne_zero _ e (fun r => hz.1.2 r (mem_univ r)) hw₀ r,
      mem_pieceBox_of_ne_zero hz.1.1.1.1 hz.1.1.1.2.1 hw₁⟩,
      mem_pieceBox_of_ne_zero hz.1.1.2.1 hz.1.1.2.2.1 hw₂⟩

end QuantisationTheory.BVBFV
