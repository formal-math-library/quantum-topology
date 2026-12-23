/-
Families of forms at seam points extended across a boundary of the parameters.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreBoundary

/-!
# Extension of seam families

A family of forms on vectors of a space and of a seam point, smooth in the charts of the seam for
parameters in the part `0 ≤ ℓ` of an open set, agrees there with such a family smooth on all of
the open set: the extensions in the charts are put together by the partition of unity.

## Main definitions

* `QuantisationTheory.BVBFV.familyReading`: a family read in a chart.

## Main results

* `QuantisationTheory.BVBFV.exists_seamFamily_extension`: the extension.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family at seam points, read in the chart at `c`. -/
def familyReading (θ : Z → S → (V × EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ) (c : S)
    (p : Z × EuclideanSpace ℝ (Fin n)) : (V × EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ :=
  (θ p.1 ((extChartAt (𝓡 n) c).symm p.2)).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ V).prodMap (tangentCoordChange (𝓡 n) c
      ((extChartAt (𝓡 n) c).symm p.2) ((extChartAt (𝓡 n) c).symm p.2)))

/-- The change of coordinates of vectors is smooth in the coordinates. -/
theorem contDiffAt_tangentCoordChange {c i : S} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target)
    (hi : (extChartAt (𝓡 n) c).symm z ∈ (extChartAt (𝓡 n) i).source) :
    ContDiffAt ℝ ∞ (fun z => tangentCoordChange (𝓡 n) c i ((extChartAt (𝓡 n) c).symm z)) z := by
  set ec := extChartAt (𝓡 n) c
  set ei := extChartAt (𝓡 n) i
  have hN : ec.target ∩ ec.symm ⁻¹' ei.source ∈ 𝓝 z :=
    inter_mem ((isOpen_extChartAt_target c).mem_nhds hz) (((continuousOn_extChartAt_symm c)
      |>.continuousAt ((isOpen_extChartAt_target c).mem_nhds hz)).preimage_mem_nhds
        ((isOpen_extChartAt_source i).mem_nhds hi))
  have hmap : ContDiffAt ℝ ∞ (ei ∘ ec.symm) z :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp z
      (contMDiffAt_extChartAt' (by simpa [ei, extChartAt_source] using hi))
      ((contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target c).mem_nhds hz)))
  refine (hmap.fderiv_right (m := ∞) le_rfl).congr_of_eventuallyEq ?_
  filter_upwards [hN] with y hy
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ, ec.right_inv hy.1]

variable [T2Space S] [CompactSpace S] [FiniteDimensional ℝ Z]

/-- **The extension.** -/
theorem exists_seamFamily_extension (ℓ : Z →L[ℝ] ℝ) {e : Z} (he : ℓ e = 1) {U : Set Z}
    (hU : IsOpen U) {θ₀ : Z → S → (V × EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ}
    (hθ₀ : ∀ c, ContDiffOn ℝ ∞ (familyReading θ₀ c)
      ((U ∩ {w | 0 ≤ ℓ w}) ×ˢ (extChartAt (𝓡 n) c).target)) :
    ∃ θ : Z → S → (V × EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ,
      (∀ c, ContDiffOn ℝ ∞ (familyReading θ c) (U ×ˢ (extChartAt (𝓡 n) c).target)) ∧
        ∀ w ∈ U, 0 ≤ ℓ w → θ w = θ₀ w := by
  classical
  have hg : ∀ i : S, ∃ g, ContDiffOn ℝ ∞ g (U ×ˢ (extChartAt (𝓡 n) i).target) ∧
      EqOn g (familyReading θ₀ i) ((U ×ˢ (extChartAt (𝓡 n) i).target) ∩
        {p | 0 ≤ ℓ.comp (ContinuousLinearMap.fst ℝ Z (EuclideanSpace ℝ (Fin n))) p}) := fun i =>
    exists_contDiffOn_extension_halfSpace_of_isOpen
      (ℓ.comp (ContinuousLinearMap.fst ℝ Z (EuclideanSpace ℝ (Fin n)))) (e := (e, 0))
      (by simpa using he) (hU.prod (isOpen_extChartAt_target i))
      ((hθ₀ i).mono fun p hp => ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩)
  choose g hg hgθ using hg
  set ρ := (Manifold.chartPartition (𝓡 n) S).1
  refine ⟨fun w s => ∑ i ∈ seamCharts (n := n), ρ i s •
      (g i (w, extChartAt (𝓡 n) i s)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ V).prodMap (tangentCoordChange (𝓡 n) s i s)),
    fun c => ?_, fun w hw hℓ => funext fun s => ?_⟩
  · intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    have hsum : familyReading (fun w s => ∑ i ∈ seamCharts (n := n), ρ i s •
        (g i (w, extChartAt (𝓡 n) i s)).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ V).prodMap (tangentCoordChange (𝓡 n) s i s))) c =
        fun p => ∑ i ∈ seamCharts (n := n), familyReading (fun w s => ρ i s •
          (g i (w, extChartAt (𝓡 n) i s)).compContinuousLinearMap
            ((ContinuousLinearMap.id ℝ V).prodMap (tangentCoordChange (𝓡 n) s i s))) c p :=
      funext fun p => ContinuousAlternatingMap.ext fun v => by
        simp only [familyReading, ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
    rw [hsum]
    refine ContDiffAt.sum fun i _ => ?_
    set s := (extChartAt (𝓡 n) c).symm p.2
    have hct := isOpen_extChartAt_target (I := 𝓡 n) c
    have hsc : ContinuousAt (fun p : Z × EuclideanSpace ℝ (Fin n) =>
        (extChartAt (𝓡 n) c).symm p.2) p :=
      ContinuousAt.comp' ((continuousOn_extChartAt_symm c).continuousAt (hct.mem_nhds hp.2))
        continuousAt_snd
    by_cases hs : s ∈ tsupport (ρ i)
    swap
    · refine (contDiffAt_const (c := (0 : (V × EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ))
        ).congr_of_eventuallyEq ?_
      filter_upwards [hsc.preimage_mem_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds hs)]
        with r hr
      refine ContinuousAlternatingMap.ext fun v => ?_
      have h0 : ρ i ((extChartAt (𝓡 n) c).symm r.2) = 0 := image_eq_zero_of_notMem_tsupport hr
      simp only [familyReading, h0, zero_smul,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rfl
    · have hsi : s ∈ (extChartAt (𝓡 n) i).source :=
        Manifold.chartPartition_isSubordinate (𝓡 n) i hs
      have hcoord : ContDiffAt ℝ ∞ (fun z => extChartAt (𝓡 n) i ((extChartAt (𝓡 n) c).symm z))
          p.2 :=
        contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp p.2
          (contMDiffAt_extChartAt' (by simpa [s, extChartAt_source] using hsi))
          ((contMDiffOn_extChartAt_symm c).contMDiffAt (hct.mem_nhds hp.2)))
      have hρ : ContDiffAt ℝ ∞ (fun z => ρ i ((extChartAt (𝓡 n) c).symm z)) p.2 :=
        ((ρ i).contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn.contDiffAt
          (hct.mem_nhds hp.2)
      have hgi : ContDiffAt ℝ ∞ (fun r : Z × EuclideanSpace ℝ (Fin n) =>
          g i (r.1, extChartAt (𝓡 n) i ((extChartAt (𝓡 n) c).symm r.2))) p :=
        ((hg i).contDiffAt ((hU.prod (isOpen_extChartAt_target i)).mem_nhds
          (show (p.1, extChartAt (𝓡 n) i s) ∈ _ from
            ⟨hp.1, (extChartAt (𝓡 n) i).map_source hsi⟩))).comp p
          (contDiffAt_fst.prodMk (hcoord.comp p contDiffAt_snd))
      have hlin : ContDiffAt ℝ ∞ (fun r : Z × EuclideanSpace ℝ (Fin n) =>
          (ContinuousLinearMap.id ℝ V).prodMap (tangentCoordChange (𝓡 n) c i
            ((extChartAt (𝓡 n) c).symm r.2))) p := by
        exact (ContinuousLinearMap.prodMapL ℝ V V (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))).contDiff.contDiffAt.comp p
            (contDiffAt_const.prodMk
              ((contDiffAt_tangentCoordChange hp.2 hsi).comp p contDiffAt_snd))
      refine ((hρ.comp p contDiffAt_snd).smul
        (Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp p
          (hgi.prodMk hlin))).congr_of_eventuallyEq ?_
      filter_upwards [hsc.preimage_mem_nhds ((isOpen_extChartAt_source i).mem_nhds hsi),
        continuousAt_snd.preimage_mem_nhds (hct.mem_nhds hp.2)] with r hr hr2
      refine ContinuousAlternatingMap.ext fun v => ?_
      simp only [familyReading, comp_apply, Pi.smul_apply',
        ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.smul_apply]
      refine congrArg _ (congrArg _ (funext fun l => Prod.ext rfl ?_))
      exact tangentCoordChange_comp ⟨⟨(extChartAt (𝓡 n) c).map_target hr2,
        mem_extChartAt_source _⟩, hr⟩
  · have hone : ∑ i ∈ seamCharts (n := n), ρ i s = 1 := by
      rw [← finsum_eq_sum_of_support_subset _ fun i hi => ?_]
      · exact ρ.sum_eq_one (mem_univ s)
      · simp only [seamCharts, Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
        exact fun h0 => hi (congrFun h0 s)
    rw [← one_smul ℝ (θ₀ w s), ← hone, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ρ i s = 0
    · simp [hi]
    have hsi : s ∈ (extChartAt (𝓡 n) i).source :=
      Manifold.chartPartition_isSubordinate (𝓡 n) i (subset_tsupport _ hi)
    refine congrArg _ (ContinuousAlternatingMap.ext fun v => ?_)
    rw [hgθ i ⟨⟨hw, (extChartAt (𝓡 n) i).map_source hsi⟩,
      show 0 ≤ ℓ.comp (ContinuousLinearMap.fst ℝ Z (EuclideanSpace ℝ (Fin n))) _ from hℓ⟩]
    simp only [familyReading, (extChartAt (𝓡 n) i).left_inv hsi,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine congrArg _ (funext fun l => Prod.ext rfl ?_)
    exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source s, hsi⟩, mem_extChartAt_source s⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source s))

end QuantisationTheory.BVBFV

end
