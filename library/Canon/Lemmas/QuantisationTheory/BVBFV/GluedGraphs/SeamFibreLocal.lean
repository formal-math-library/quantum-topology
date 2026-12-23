/-
The integral over a seam point as an integral of a form, and near a point in a parametrisation.
-/
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreSmooth

/-!
# The integral over a seam point near a point of the seam

On given vectors the integrated form is the integral over the seam of a form of top degree.  So it
splits by a cut-off, and the part near a point is an integral in any parametrisation there.

## Main definitions

* `QuantisationTheory.BVBFV.seamPointForm`: the product with given vectors, as a form on the seam.

## Main results

* `QuantisationTheory.BVBFV.integral_smul_seamPointForm`: its integral as a sum over charts.
* `QuantisationTheory.BVBFV.seamFibre_apply_eq_setIntegral_add`: the splitting.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm wedgeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {oS : Manifold.Orientation (𝓡 n) S}
  {F : S → List (HomForm (E × EuclideanSpace ℝ (Fin n)))}

/-- The product of the forms at a seam point with the vectors `v` put first, as a form on the
seam. -/
def seamPointForm (F : S → List (HomForm (E × EuclideanSpace ℝ (Fin n)))) (v : Fin q → E) (p : S) :
    TangentSpace (𝓡 n) p [⋀^Fin n]→L[ℝ] ℝ :=
  insertSlots (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (Fin n)))
    ((Equiv.sumComm _ _).trans finSumFinEquiv) (fun i => (v i, 0)) (wedgeForm (q + n) (F p))

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡 n) ∞ S] in
/-- Its values. -/
theorem seamPointForm_apply (v : Fin q → E) (p : S) (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    seamPointForm F v p u = secondSlot (wedgeForm (q + n) (F p)) u v := by
  rw [seamPointForm, secondSlot_apply]
  refine (insertSlots_apply _ _ _ _ _).trans
    (congrArg (wedgeForm (q + n) (F p)) (funext fun i => ?_))
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pairFrame]

omit [T2Space S] [CompactSpace S] in
/-- On the vectors of a chart it is the reading in that chart. -/
theorem seamPointForm_apply_coord (v : Fin q → E) {c p : S} (hp : p ∈ (extChartAt (𝓡 n) c).source)
    (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    seamPointForm F v p (fun i => tangentCoordChange (𝓡 n) c p p (u i)) =
      secondSlot (seamReading q F c (extChartAt (𝓡 n) c p)) u v := by
  rw [seamPointForm_apply, seamReading, secondSlot_compContinuousLinearMap,
    (extChartAt (𝓡 n) c).left_inv hp]
  rfl

variable (hF : ∀ c, ContinuousOn (seamReading q F c) (extChartAt (𝓡 n) c).target)
include hF

omit [T2Space S] [CompactSpace S] in
/-- It is continuous in charts, also times a continuous function. -/
theorem continuousInCharts_smul_seamPointForm (v : Fin q → E) {w : S → ℝ} (hw : Continuous w) :
    Manifold.ContinuousInCharts (𝓡 n) (fun p => w p • seamPointForm F v p) := fun c u => by
  refine ((hw.continuousOn).mul (((continuous_eval_const (pairFrame v u)).comp_continuousOn
    ((hF c).comp (continuousOn_extChartAt c) (extChartAt (𝓡 n) c).mapsTo)))).congr
      fun p hp => ?_
  show w p * seamPointForm F v p _ = w p * _
  rw [seamPointForm_apply_coord v hp]
  rfl

/-- A function times the density is continuous with compact support. -/
theorem integrable_mul_seamDensity (v : Fin q → E) {w : S → ℝ} (hw : Continuous w) (c : S) :
    Integrable fun z => w ((extChartAt (𝓡 n) c).symm z) * seamDensity oS q F c z v := by
  obtain ⟨hK, hKt⟩ := isCompact_weightSupport (n := n) (S := S) c
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hK fun z hz => by
    simp [seamDensity_eq_zero F hz])
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
  · have hn := (isOpen_extChartAt_target (I := 𝓡 n) c).mem_nhds hz
    have h1 : ContinuousAt (fun z => secondSlot (seamReading q F c z)
        (fun a => EuclideanSpace.single a 1) v) z :=
      ((continuous_eval_const v).comp (standardSlot n E q).continuous).continuousAt.comp
        ((hF c).continuousAt hn) |>.congr (Eventually.of_forall fun z => by
          simp [standardSlot_apply])
    refine ((hw.continuousAt.comp (continuousAt_extChartAt_symm'' hz)).mul
      ((contDiffAt_seamPointWeight (oS := oS) hz).continuousAt.mul h1)).congr ?_
    filter_upwards [hn] with z' hz'
    rw [seamDensity, indicator_of_mem hz', Pi.mul_apply, Pi.mul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, comp_apply]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKt h)] with z' hz'
    simp [seamDensity_eq_zero F hz']

omit hF in
/-- **Its integral is a sum over charts.** -/
theorem integral_smul_seamPointForm (v : Fin q → E) (w : S → ℝ) :
    Manifold.integral (𝓡 n) oS (fun p => w p • seamPointForm F v p) =
      ∑ c ∈ seamCharts (n := n), ∫ z, w ((extChartAt (𝓡 n) c).symm z) *
        seamDensity oS q F c z v := by
  have hd : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex (finCongr hd)
  have hb : ∀ i, b i = EuclideanSpace.single (Fin.cast hd.symm i) 1 := fun i => by simp [b]
  have hvol : b.addHaar = volume := by
    simp only [b, Basis.addHaar_reindex, OrthonormalBasis.addHaar_eq_volume]
  have hint : Manifold.integral (𝓡 n) oS (fun p => w p • seamPointForm F v p) =
      Manifold.chartSum (𝓡 n) oS (fun p => w p • seamPointForm F v p) hd b b.addHaar
        (fun i => ⇑((Manifold.chartPartition (𝓡 n) S).1.toPartitionOfUnity i)) id := by
    rw [Manifold.chartSum_basis (𝓡 n) oS _ hd (finBasis ℝ _) b, Manifold.integral, dif_pos hd]
    rfl
  rw [hint, Manifold.chartSum, hvol]
  have hterm : ∀ c : S, (∫ y in (extChartAt (𝓡 n) (id c)).target,
      ((Manifold.chartPartition (𝓡 n) S).1.toPartitionOfUnity c
          ((extChartAt (𝓡 n) (id c)).symm y) *
        Manifold.frameSign (oS.toFun ((extChartAt (𝓡 n) (id c)).symm y)) (fun j =>
          tangentCoordChange (𝓡 n) (id c) ((extChartAt (𝓡 n) (id c)).symm y)
            ((extChartAt (𝓡 n) (id c)).symm y) (b j))) •
        (fun p => w p • seamPointForm F v p) ((extChartAt (𝓡 n) (id c)).symm y) (fun j =>
          tangentCoordChange (𝓡 n) (id c) ((extChartAt (𝓡 n) (id c)).symm y)
            ((extChartAt (𝓡 n) (id c)).symm y) (b (Fin.cast hd j)))) =
      ∫ z, w ((extChartAt (𝓡 n) c).symm z) * seamDensity oS q F c z v := fun c => by
    rw [← integral_indicator (isOpen_extChartAt_target (id c)).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
    · simp only [id_eq, indicator_of_mem hz, seamDensity, hb]
      show _ • (w _ * seamPointForm F v _ _) = _
      rw [show (fun j => tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
          ((extChartAt (𝓡 n) c).symm z) (EuclideanSpace.single (Fin.cast hd.symm (Fin.cast hd j))
            (1 : ℝ))) = fun j => tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
          ((extChartAt (𝓡 n) c).symm z) (EuclideanSpace.single j (1 : ℝ)) from funext fun j => by
        simp, seamPointForm_apply_coord v ((extChartAt (𝓡 n) c).map_target hz),
        (extChartAt (𝓡 n) c).right_inv hz]
      simp only [seamPointWeight, seamPointFrame, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, SmoothPartitionOfUnity.toPartitionOfUnity]
      ring!
    · simp only [id_eq, seamDensity, indicator_of_notMem hz]
      exact (mul_zero _).symm
  rw [finsum_congr hterm]
  refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
  by_contra h
  refine hc ?_
  simp only [seamCharts, Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq] at h
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  have h0 : ∀ x, (Manifold.chartPartition (𝓡 n) S).1 c x = 0 := fun x => by
    by_contra hx
    exact h fun h0 => hx (congrFun h0 x)
  simp [seamDensity, seamPointWeight, h0]

/-- **The integrated form splits by a cut-off**, and where the cut-off is supported in the image
of a parametrisation it is an integral in that parametrisation. -/
theorem seamFibre_apply_eq_setIntegral_add (v : Fin q → E) {w : S → ℝ} (hw : Continuous w)
    {g : EuclideanSpace ℝ (Fin n) → S} {W : Set (EuclideanSpace ℝ (Fin n))} (hW : MeasurableSet W)
    (hg : ∀ z ∈ W, MDifferentiableAt (𝓡 n) (𝓡 n) g z) (hinj : InjOn g W)
    (hsupp : ∀ p, w p ≠ 0 → p ∈ g '' W) :
    seamFibre oS q F v =
      (∫ a in W, w (g a) * (Manifold.frameSign (oS.toFun (g a)) (fun i => mfderiv (𝓡 n) (𝓡 n) g a
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) *
          seamPointForm F v (g a) fun i => mfderiv (𝓡 n) (𝓡 n) g a (EuclideanSpace.single i 1))) +
      ∑ c ∈ seamCharts (n := n), ∫ z, (1 - w ((extChartAt (𝓡 n) c).symm z)) *
        seamDensity oS q F c z v := by
  have hd : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex (finCongr hd)
  have hb : ∀ i, b i = EuclideanSpace.single (Fin.cast hd.symm i) 1 := fun i => by simp [b]
  have hvol : b.addHaar = volume := by
    simp only [b, Basis.addHaar_reindex, OrthonormalBasis.addHaar_eq_volume]
  have hpar := Manifold.integral_eq_setIntegral_of_null (𝓡 n) oS
    (continuousInCharts_smul_seamPointForm hF v hw) hd b hW hg hinj fun x => by
      refine measure_mono_null (fun y hy => ?_) (measure_empty (μ := b.addHaar))
      refine hy.2.2 (hsupp _ fun h0 => hy.2.1 ?_)
      rw [h0, zero_smul]
  have hsum : seamFibre oS q F v =
      ∑ c ∈ seamCharts (n := n), ∫ z, seamDensity oS q F c z v := by
    rw [seamFibre_eq_sum, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hi : Integrable (seamDensity oS q F c)
    · exact (ContinuousLinearMap.integral_comp_comm
        (ContinuousAlternatingMap.apply ℝ E ℝ v) hi).symm
    · exfalso
      refine hi ?_
      obtain ⟨hK, hKt⟩ := isCompact_weightSupport (n := n) (S := S) c
      refine (integrableOn_iff_integrable_of_support_subset (s := _) fun z hz =>
        by_contra fun h => hz (seamDensity_eq_zero F h)).1
        (ContinuousOn.integrableOn_compact hK ?_)
      have hc : ContinuousOn (fun z => seamPointWeight oS c ((extChartAt (𝓡 n) c).symm z) •
          standardSlot n E q (seamReading q F c z))
          (extChartAt (𝓡 n) c '' tsupport ((Manifold.chartPartition (𝓡 n) S).1 c)) := fun z hz =>
        ((contDiffAt_seamPointWeight (oS := oS) (hKt hz)).continuousAt.continuousWithinAt).smul
          (((standardSlot n E q).continuous.comp_continuousOn (hF c)).mono hKt z hz)
      refine hc.congr fun z hz => ?_
      rw [seamDensity, indicator_of_mem (hKt hz)]
      simp only [standardSlot_apply]
  have hone : ∀ c : S, Integrable fun z => seamDensity oS q F c z v := fun c => by
    simpa using integrable_mul_seamDensity (oS := oS) hF v (w := fun _ => 1) continuous_const c
  have heq : (∫ a in W, w (g a) * (Manifold.frameSign (oS.toFun (g a)) (fun i =>
      mfderiv (𝓡 n) (𝓡 n) g a (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) *
        seamPointForm F v (g a) fun i => mfderiv (𝓡 n) (𝓡 n) g a (EuclideanSpace.single i 1))) =
      ∑ c ∈ seamCharts (n := n), ∫ z, w ((extChartAt (𝓡 n) c).symm z) *
        seamDensity oS q F c z v := by
    rw [← integral_smul_seamPointForm v w, hpar, hvol]
    refine setIntegral_congr_fun hW fun a _ => ?_
    simp only [hb, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    congr 2
  rw [heq, hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← integral_add (integrable_mul_seamDensity hF v hw c)
    (integrable_mul_seamDensity hF v (w := fun p => 1 - w p) (continuous_const.sub hw) c)]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

end QuantisationTheory.BVBFV

end
