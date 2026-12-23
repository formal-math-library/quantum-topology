/-
The differential of forms integrated over one point of a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.State.ChartBridge
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreSmooth

/-!
# The differential commutes with the integral over a seam point

The seam is closed, so by Stokes' theorem the derivatives along the seam integrate to zero: the
differential of the integrated form is the integral of the differential of the product of the
forms in the parameters and the coordinates of the seam point, contracted as before.

## Main definitions

* `QuantisationTheory.BVBFV.seamFrontForm`: the product with vectors of the parameters put first.

## Main results

* `QuantisationTheory.BVBFV.sum_integral_extDeriv_seamFrontForm`: Stokes' theorem on the seam.
* `QuantisationTheory.BVBFV.extDeriv_seamFibre`: the differential of the integrated form.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm wedgeForm powerStandardBasis powerStandardBasis_apply
  addHaar_standardBasis)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Weight

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] {oS : Manifold.Orientation (𝓡 n) S}

/-- A weight times a continuous function of the coordinates is integrable. -/
theorem integrable_indicator_seamPointWeight_mul (c : S)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g (extChartAt (𝓡 n) c).target) :
    Integrable ((extChartAt (𝓡 n) c).target.indicator fun z =>
      seamPointWeight oS c ((extChartAt (𝓡 n) c).symm z) * g z) := by
  obtain ⟨hK, hKt⟩ := isCompact_weightSupport (n := n) c
  set e := extChartAt (𝓡 n) c
  set K := e '' tsupport ((Manifold.chartPartition (𝓡 n) S).1 c)
  have h : ∀ z ∉ K, e.target.indicator (fun z => seamPointWeight oS c (e.symm z) * g z) z = 0 := by
    intro z hz
    refine indicator_apply_eq_zero.2 fun ht => ?_
    rw [seamPointWeight, image_eq_zero_of_notMem_tsupport
      (f := (Manifold.chartPartition (𝓡 n) S).1 c)
        fun hy => hz ⟨_, hy, e.right_inv ht⟩, zero_mul, zero_mul]
  have hc : ContinuousOn (fun z => seamPointWeight oS c (e.symm z) * g z) K := fun z hz =>
    ((contDiffAt_seamPointWeight (oS := oS) (hKt hz)).continuousAt.continuousWithinAt).mul
      ((hg z (hKt hz)).mono hKt)
  refine (integrableOn_iff_integrable_of_support_subset (s := K) fun z hz =>
    by_contra fun hK' => hz (h z hK')).1 ?_
  exact (hc.integrableOn_compact hK).congr_fun (fun z hz => (indicator_of_mem (hKt hz)
    fun z => seamPointWeight oS c (e.symm z) * g z).symm)
    hK.measurableSet

end Weight

section Positive

variable {m q : ℕ} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) S] [IsManifold (𝓡 (m + 1)) ∞ S]
  [T2Space S] [CompactSpace S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {oS : Manifold.Orientation (𝓡 (m + 1)) S}
  {F : E → S → List (HomForm (E × EuclideanSpace ℝ (Fin (m + 1))))} {U : Set E} {ζ : E}

/-- The product of the forms at a seam point with the vectors `v` of the parameters put first, as a
form on the seam. -/
def seamFrontForm (F : S → List (HomForm (E × EuclideanSpace ℝ (Fin (m + 1)))))
    (v : Fin (q + 1) → E) (p : S) : TangentSpace (𝓡 (m + 1)) p [⋀^Fin m]→L[ℝ] ℝ :=
  insertSlots (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (Fin (m + 1))))
    (prependSlots (show q + 1 + m = q + (m + 1) by omega))
    (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin (m + 1))) ∘ v)
    (wedgeForm (q + (m + 1)) (F p))

omit [T2Space S] [CompactSpace S] in
/-- In a chart it is the reading with these vectors put first. -/
theorem formInChartB_seamFrontForm (F : S → List (HomForm (E × EuclideanSpace ℝ (Fin (m + 1)))))
    (v : Fin (q + 1) → E) (c : S) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    Manifold.formInChartB (𝓡 (m + 1)) c (seamFrontForm F v) z =
      insertSlots (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (Fin (m + 1))))
        (prependSlots (show q + 1 + m = q + (m + 1) by omega))
        (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin (m + 1))) ∘ v)
        (seamReading q F c z) := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [insertSlots_apply, seamReading, compContinuousLinearMap_apply]
  refine Eq.trans (insertSlots_apply _ _ _ _ _) ?_
  refine congrArg (wedgeForm (q + (m + 1)) (F ((extChartAt (𝓡 (m + 1)) c).symm z)))
    (funext fun i => ?_)
  simp only [Function.comp_apply]
  rcases (prependSlots (show q + 1 + m = q + (m + 1) by omega)).symm i with j | j
  · rfl
  · exact Prod.ext rfl (ContinuousLinearMap.map_zero _).symm

variable (hU : IsOpen U)
  (hF : ∀ c, ContDiffOn ℝ ∞
    (fun p : E × EuclideanSpace ℝ (Fin (m + 1)) => seamReading q (F p.1) c p.2)
    (U ×ˢ (extChartAt (𝓡 (m + 1)) c).target))

include hF

omit [T2Space S] [CompactSpace S] in
/-- It is a smooth form. -/
theorem isSmoothForm_seamFrontForm (hζ : ζ ∈ U) (v : Fin (q + 1) → E) :
    Manifold.IsSmoothForm (𝓡 (m + 1)) (seamFrontForm (F ζ) v) := fun c => by
  refine ((insertSlots (V := ℝ) (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (Fin (m + 1))))
    (prependSlots (show q + 1 + m = q + (m + 1) by omega))
    (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin (m + 1))) ∘ v)).contDiff.comp_contDiffOn
      ((hF c).comp (contDiff_prodMk_right ζ).contDiffOn fun _ hz => ⟨hζ, hz⟩)).congr fun z _ => ?_
  exact formInChartB_seamFrontForm (F ζ) v c z

/-- **Stokes' theorem on the seam**: the weighted derivatives along the seam integrate to zero. -/
theorem sum_integral_extDeriv_seamFrontForm (hζ : ζ ∈ U) (v : Fin (q + 1) → E) :
    ∑ c ∈ seamCharts (n := m + 1), ∫ z, (extChartAt (𝓡 (m + 1)) c).target.indicator (fun z =>
      seamPointWeight oS c ((extChartAt (𝓡 (m + 1)) c).symm z) *
        extDeriv (fun z =>
          insertSlots (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (Fin (m + 1))))
            (prependSlots (show q + 1 + m = q + (m + 1) by omega))
            (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin (m + 1))) ∘ v)
            (seamReading q (F ζ) c z)) z
          fun a => EuclideanSpace.single a 1) z = 0 := by
  have hk : m + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := finrank_euclideanSpace_fin.symm
  have hβ := isSmoothForm_seamFrontForm hF hζ v
  set β := seamFrontForm (F ζ) v
  have hterm : ∀ (c : S), ∀ z ∈ (extChartAt (𝓡 (m + 1)) c).target,
      extDeriv (fun z => insertSlots (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (Fin (m + 1))))
          (prependSlots (show q + 1 + m = q + (m + 1) by omega))
          (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin (m + 1))) ∘ v)
          (seamReading q (F ζ) c z)) z (fun a => EuclideanSpace.single a 1) =
        Manifold.extDeriv (𝓡 (m + 1)) β ((extChartAt (𝓡 (m + 1)) c).symm z) (fun a =>
          tangentCoordChange (𝓡 (m + 1)) c
          ((extChartAt (𝓡 (m + 1)) c).symm z) ((extChartAt (𝓡 (m + 1)) c).symm z)
          (powerStandardBasis (m + 1) (Fin.cast hk a))) := fun c z hz => by
    have h := Manifold.formInChart_extDeriv hβ c hz
    rw [(𝓡 (m + 1)).range_eq_univ, extDerivWithin_univ] at h
    have heq : Manifold.formInChartB (𝓡 (m + 1)) c β = fun z => insertSlots
        (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (Fin (m + 1))))
        (prependSlots (show q + 1 + m = q + (m + 1) by omega))
        (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin (m + 1))) ∘ v)
        (seamReading q (F ζ) c z) := funext fun z => formInChartB_seamFrontForm (F ζ) v c z
    rw [← heq, ← h, Manifold.formInChart_apply]
    simp only [powerStandardBasis_apply, Fin.cast_cast, Fin.cast_eq_self]
  have hst := Manifold.integral_extDeriv_eq_zero oS hk hβ
  rw [Manifold.integral, dif_pos hk] at hst
  replace hst := (Manifold.chartSum_basis (𝓡 (m + 1)) oS (Manifold.extDeriv (𝓡 (m + 1)) β) hk
    (finBasis ℝ _) (powerStandardBasis (m + 1))
    (fun c => ⇑((Manifold.chartPartition (𝓡 (m + 1)) S).1 c)) id).trans hst
  rw [Manifold.chartSum, addHaar_standardBasis] at hst
  refine (Eq.trans ?_ hst : _ = (0 : ℝ))
  rw [finsum_eq_sum_of_support_subset _ (s := seamCharts (n := m + 1)) ?_]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_indicator (isOpen_extChartAt_target c).measurableSet]
    refine setIntegral_congr_fun (isOpen_extChartAt_target c).measurableSet fun z hz => ?_
    simp only [hterm c z hz, id_eq, smul_eq_mul, seamPointWeight, seamPointFrame,
      powerStandardBasis_apply]
  · intro c hc
    by_contra h
    refine hc ?_
    simp only [seamCharts, Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq] at h
    simp [show ∀ x, (Manifold.chartPartition (𝓡 (m + 1)) S).1 c x = 0 from fun x => by
      by_contra hx; exact h fun h0 => hx (congrFun h0 x)]

include hU in
/-- The differential commutes with the integral over a seam of positive dimension. -/
theorem extDeriv_seamFibre_succ (hζ : ζ ∈ U) (v : Fin (q + 1) → E) :
    extDeriv (fun ζ => seamFibre oS q (F ζ)) ζ v =
      ∑ c ∈ seamCharts (n := m + 1), ∫ z, (extChartAt (𝓡 (m + 1)) c).target.indicator (fun z =>
        seamPointWeight oS c ((extChartAt (𝓡 (m + 1)) c).symm z) *
          extDeriv (fun p : E × EuclideanSpace ℝ (Fin (m + 1)) => seamReading q (F p.1) c p.2)
            (ζ, z) (Sum.elim (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin (m + 1))) ∘ v)
              (fun a => (0, EuclideanSpace.single a 1)) ∘
              (appendSlots (show q + 1 + (m + 1) = q + (m + 1) + 1 by omega)).symm)) z := by
  set Θ := fun c (p : E × EuclideanSpace ℝ (Fin (m + 1))) => seamReading q (F p.1) c p.2
  set inr := ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (Fin (m + 1)))
  set slot := insertSlots (V := ℝ) inr (prependSlots (show q + 1 + m = q + (m + 1) by omega))
    (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin (m + 1))) ∘ v)
  have hd : ∀ c, ∀ z ∈ (extChartAt (𝓡 (m + 1)) c).target, DifferentiableAt ℝ (Θ c) (ζ, z) :=
    fun c z hz =>
    ((hF c).contDiffAt ((hU.prod (isOpen_extChartAt_target c)).mem_nhds ⟨hζ, hz⟩)).differentiableAt
      (by simp)
  have hsec : ∀ c, ∀ z ∈ (extChartAt (𝓡 (m + 1)) c).target,
      extDeriv (Θ c) (ζ, z) (Sum.elim (ContinuousLinearMap.inl ℝ E _ ∘ v)
          (fun a => (0, EuclideanSpace.single a 1)) ∘
            (appendSlots (show q + 1 + (m + 1) = q + (m + 1) + 1 by omega)).symm) =
        extDeriv (fun x => standardSlot (m + 1) E q (Θ c (x, z))) ζ v +
          (-1 : ℝ) ^ (q + 1) * extDeriv (fun w => slot (Θ c (ζ, w))) z
            (fun a => EuclideanSpace.single a 1) := fun c z hz => by
    have hn := hU.prod (isOpen_extChartAt_target (I := (𝓡 (m + 1))) c)
    have h := extDerivWithin_prod_append (hd c z hz).differentiableWithinAt
      (hU.uniqueDiffWithinAt hζ) ((isOpen_extChartAt_target c).uniqueDiffWithinAt hz) hζ hz
      (show q + 1 + (m + 1) = q + (m + 1) + 1 by omega) rfl (show q + 1 + m = q + (m + 1) by omega)
      v (fun a => EuclideanSpace.single a (1 : ℝ))
    rw [extDerivWithin, fderivWithin_of_isOpen hn ⟨hζ, hz⟩, extDerivWithin,
      fderivWithin_of_isOpen hU hζ, extDerivWithin,
      fderivWithin_of_isOpen (isOpen_extChartAt_target c) hz] at h
    refine h.trans ?_
    rw [smul_eq_mul, show (fun z_1 => insertSlots (ContinuousLinearMap.inl ℝ E _)
        (appendSlots (rfl : q + (m + 1) = q + (m + 1)))
        (inr ∘ fun a => EuclideanSpace.single a (1 : ℝ)) (Θ c (z_1, z))) =
      fun x => standardSlot (m + 1) E q (Θ c (x, z)) from funext fun x => by
        simp [standardSlot, appendSlots, inr, Function.comp_def]]
    rfl
  have hcont : ∀ c, ContinuousOn (fun z => extDeriv (Θ c) (ζ, z)
      (Sum.elim (ContinuousLinearMap.inl ℝ E _ ∘ v) (fun a => (0, EuclideanSpace.single a 1)) ∘
        (appendSlots (show q + 1 + (m + 1) = q + (m + 1) + 1 by omega)).symm))
      (extChartAt (𝓡 (m + 1)) c).target := fun c => by
    simp only [extDeriv]
    exact ((continuous_eval_const _).comp_continuousOn
      ((alternatizeUncurryFinCLM ℝ _ ℝ).continuous.comp_continuousOn
        (((hF c).continuousOn_fderiv_of_isOpen (hU.prod (isOpen_extChartAt_target c))
          (by simp)).comp
          (Continuous.prodMk_right ζ).continuousOn fun z hz => ⟨hζ, hz⟩)))
  have hcont₂ : ∀ c, ContinuousOn (fun z => extDeriv (fun w => slot (Θ c (ζ, w))) z
      (fun a => EuclideanSpace.single a 1)) (extChartAt (𝓡 (m + 1)) c).target := fun c => by
    simp only [extDeriv]
    exact ((continuous_eval_const _).comp_continuousOn
      ((alternatizeUncurryFinCLM ℝ _ ℝ).continuous.comp_continuousOn
        ((slot.contDiff.comp_contDiffOn ((hF c).comp (contDiff_prodMk_right ζ).contDiffOn
          fun z hz => ⟨hζ, hz⟩)).continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target c)
            (by simp))))
  have hlhs : extDeriv (fun ζ => seamFibre oS q (F ζ)) ζ v =
      ∑ c ∈ seamCharts (n := m + 1), ∫ z, (extChartAt (𝓡 (m + 1)) c).target.indicator (fun z =>
        seamPointWeight oS c ((extChartAt (𝓡 (m + 1)) c).symm z) *
          extDeriv (fun x => standardSlot (m + 1) E q (Θ c (x, z))) ζ v) z := by
    set L := fun i : Fin (q + 1) => (ContinuousAlternatingMap.apply ℝ E ℝ (Fin.removeNth i v)).comp
      (ContinuousLinearMap.apply ℝ (E [⋀^Fin q]→L[ℝ] ℝ) (v i)) with hL
    have hjoint : ∀ c, ContinuousOn (fun z => fderiv ℝ
        (fun x => standardSlot (m + 1) E q (Θ c (x, z))) ζ)
        (extChartAt (𝓡 (m + 1)) c).target := fun c => by
      refine ((continuousOn_const (c := standardSlot (m + 1) E q)).clm_comp
        ((((hF c).continuousOn_fderiv_of_isOpen (hU.prod (isOpen_extChartAt_target c))
          (by simp)).comp (Continuous.prodMk_right ζ).continuousOn fun z hz => ⟨hζ, hz⟩).clm_comp
            (continuousOn_const (c := ContinuousLinearMap.inl ℝ E
              (EuclideanSpace ℝ (Fin (m + 1))))))).congr fun z hz => ?_
      exact ((standardSlot (m + 1) E q).hasFDerivAt.comp ζ
        ((hd c z hz).hasFDerivAt.comp ζ (hasFDerivAt_prodMk_left ζ z))).fderiv
    have hscalar : ∀ i c z, L i (fderiv ℝ (fun ζ => seamDensity oS q (F ζ) c z) ζ) =
        (extChartAt (𝓡 (m + 1)) c).target.indicator (fun z =>
          seamPointWeight oS c ((extChartAt (𝓡 (m + 1)) c).symm z) *
            L i (fderiv ℝ (fun x => standardSlot (m + 1) E q (Θ c (x, z))) ζ)) z := fun i c z => by
      by_cases hz : z ∈ (extChartAt (𝓡 (m + 1)) c).target
      · have hfun : (fun ζ => seamDensity oS q (F ζ) c z) = fun x =>
            seamPointWeight oS c ((extChartAt (𝓡 (m + 1)) c).symm z) •
              standardSlot (m + 1) E q (Θ c (x, z)) := funext fun x => by
          rw [seamDensity, indicator_of_mem hz, standardSlot_apply]
        have hdiff : DifferentiableAt ℝ (fun x => standardSlot (m + 1) E q (Θ c (x, z))) ζ :=
          ((standardSlot (m + 1) E q).hasFDerivAt.comp ζ
            (HasFDerivAt.comp (f := fun x => (x, z)) (g := Θ c) ζ (hd c z hz).hasFDerivAt
              (hasFDerivAt_prodMk_left ζ z))).differentiableAt
        rw [indicator_of_mem hz, hfun]
        exact (congrArg (L i) (hdiff.hasFDerivAt.const_smul _).fderiv).trans
          ((L i).map_smul _ _)
      · have hfun : (fun ζ => seamDensity oS q (F ζ) c z) = fun _ => 0 :=
          funext fun x => indicator_of_notMem hz _
        rw [indicator_of_notMem hz, hfun]
        simp
    have hint : ∀ c, Integrable fun z => fderiv ℝ (fun ζ => seamDensity oS q (F ζ) c z) ζ := by
      intro c
      obtain ⟨hK, -⟩ := isCompact_weightSupport (n := m + 1) c
      refine Continuous.integrable_of_hasCompactSupport ?_
        (HasCompactSupport.intro hK fun z hz => ?_)
      · have hsmooth := contDiffOn_seamDensity (oS := oS) hU (hF c)
        have h := ((hsmooth.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).comp
          (Continuous.prodMk_right ζ).continuousOn fun z _ => ⟨hζ, mem_univ z⟩).clm_comp
            (continuousOn_const (s := univ)
              (c := ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin (m + 1)))))
        refine (continuousOn_univ.1 (h.congr fun z hz => ?_))
        exact (((hsmooth.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hζ, mem_univ z⟩)
          ).differentiableAt (by simp)).hasFDerivAt.comp ζ
            (hasFDerivAt_prodMk_left ζ z)).fderiv
      · simp [seamDensity_eq_zero _ hz]
    have hfd : ∀ i, L i (fderiv ℝ (fun ζ => seamFibre oS q (F ζ)) ζ) =
        ∑ c ∈ seamCharts (n := m + 1), ∫ z, L i
          (fderiv ℝ (fun ζ => seamDensity oS q (F ζ) c z) ζ) := fun i => by
      have h : fderiv ℝ (fun ζ => seamFibre oS q (F ζ)) ζ =
          ∑ c ∈ seamCharts (n := m + 1), ∫ z, fderiv ℝ (fun ζ => seamDensity oS q (F ζ) c z) ζ :=
        ContinuousLinearMap.ext fun u => by
          rw [fderiv_seamFibre_apply hU hF hζ u, _root_.sum_apply]
          exact Finset.sum_congr rfl fun c _ => (ContinuousLinearMap.integral_apply (hint c) u).symm
      rw [h, _root_.map_sum]
      exact Finset.sum_congr rfl fun c _ => ((L i).integral_comp_comm (hint c)).symm
    have hsum : ∀ (G : E →L[ℝ] E [⋀^Fin q]→L[ℝ] ℝ),
        alternatizeUncurryFin G v = ∑ i : Fin (q + 1), (-1 : ℝ) ^ (i : ℕ) * L i G := fun G => by
      rw [alternatizeUncurryFin_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zsmul_eq_mul]
      push_cast
      rfl
    simp only [extDeriv, hsum, hfd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [← integral_const_mul, hscalar]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ (extChartAt (𝓡 (m + 1)) c).target
      · simp only [indicator_of_mem hz]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      · simp only [indicator_of_notMem hz, mul_zero, Finset.sum_const_zero]
    · exact fun i _ => (integrable_indicator_seamPointWeight_mul c
        ((L i).continuous.comp_continuousOn (hjoint c))).const_mul _
  suffices hsum : (∑ c ∈ seamCharts (n := m + 1), ∫ z, (extChartAt (𝓡 (m + 1)) c).target.indicator
      (fun z => seamPointWeight oS c ((extChartAt (𝓡 (m + 1)) c).symm z) *
        extDeriv (Θ c) (ζ, z) (Sum.elim (ContinuousLinearMap.inl ℝ E _ ∘ v)
          (fun a => (0, EuclideanSpace.single a 1)) ∘
            (appendSlots (show q + 1 + (m + 1) = q + (m + 1) + 1 by omega)).symm)) z) =
      (∑ c ∈ seamCharts (n := m + 1), ∫ z, (extChartAt (𝓡 (m + 1)) c).target.indicator (fun z =>
        seamPointWeight oS c ((extChartAt (𝓡 (m + 1)) c).symm z) *
          extDeriv (fun x => standardSlot (m + 1) E q (Θ c (x, z))) ζ v) z) + (-1) ^ (q + 1) * 0 by
    rw [hlhs, hsum, mul_zero, add_zero]
  rw [← sum_integral_extDeriv_seamFrontForm (oS := oS) hF hζ v, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← integral_const_mul, ← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ (extChartAt (𝓡 (m + 1)) c).target
    · simp only [indicator_of_mem hz, hsec c z hz]
      ring
    · simp only [indicator_of_notMem hz, mul_zero, add_zero]
  · refine integrable_indicator_seamPointWeight_mul c ?_
    refine ((hcont c).sub ((hcont₂ c).const_mul ((-1 : ℝ) ^ (q + 1)))).congr fun z hz => ?_
    simp only [Pi.sub_apply]
    rw [hsec c z hz]
    ring
  · exact (integrable_indicator_seamPointWeight_mul c (hcont₂ c)).const_mul _

end Positive

section General

variable {n q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {oS : Manifold.Orientation (𝓡 n) S}
  {F : E → S → List (HomForm (E × EuclideanSpace ℝ (Fin n)))} {U : Set E} {ζ : E}

/-- The integral over the space of dimension zero is the value at its point. -/
theorem integral_euclideanSpace_fin_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (f : EuclideanSpace ℝ (Fin 0) → V) : ∫ z, f z = f 0 := by
  have h := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage
    (MeasurableSet.univ (α := Fin 0 → ℝ)).nullMeasurableSet
  rw [preimage_univ] at h
  rw [integral_unique, Measure.real, h]
  simp [volume_pi]
  exact congrArg f (Subsingleton.elim _ _)

/-- The differential commutes with the integral over a seam of points. -/
theorem extDeriv_seamFibre_zero {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) S] [IsManifold (𝓡 0) ∞ S] [T2Space S] [CompactSpace S]
    {oS : Manifold.Orientation (𝓡 0) S} {F : E → S → List (HomForm (E × EuclideanSpace ℝ (Fin 0)))}
    (hU : IsOpen U)
    (hF : ∀ c, ContDiffOn ℝ ∞
      (fun p : E × EuclideanSpace ℝ (Fin 0) => seamReading q (F p.1) c p.2)
      (U ×ˢ (extChartAt (𝓡 0) c).target))
    (hζ : ζ ∈ U) (v : Fin (q + 1) → E) :
    extDeriv (fun ζ => seamFibre oS q (F ζ)) ζ v =
      ∑ c ∈ seamCharts (n := 0), ∫ z, (extChartAt (𝓡 0) c).target.indicator (fun z =>
        seamPointWeight oS c ((extChartAt (𝓡 0) c).symm z) *
          extDeriv (fun p : E × EuclideanSpace ℝ (Fin 0) => seamReading q (F p.1) c p.2)
            (ζ, z) (Sum.elim (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin 0)) ∘ v)
              (fun a => (0, EuclideanSpace.single a 1)) ∘
              (appendSlots (show q + 1 + 0 = q + 0 + 1 from rfl)).symm)) z := by
  have hmem : ∀ (c : S) z, z ∈ (extChartAt (𝓡 0) c).target :=
    fun c z => Subsingleton.elim (extChartAt (𝓡 0) c c) z ▸ mem_extChartAt_target c
  set J := ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin 0))
  set w := fun c => seamPointWeight oS c ((extChartAt (𝓡 0) c).symm 0)
  set Θ := fun c (p : E × EuclideanSpace ℝ (Fin 0)) => seamReading q (F p.1) c p.2
  have hd : ∀ c, DifferentiableAt ℝ (Θ c) (J ζ) := fun c =>
    ((hF c).contDiffAt ((hU.prod (isOpen_extChartAt_target c)).mem_nhds
      ⟨hζ, hmem c _⟩)).differentiableAt (by simp)
  have hg : ∀ c, DifferentiableAt ℝ (fun x => (Θ c (J x)).compContinuousLinearMap J) ζ := fun c =>
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin q)
      J).differentiableAt.comp (J ζ) (hd c)).comp ζ J.differentiableAt
  have hfun : ∀ x, seamFibre oS q (F x) = ∑ c ∈ seamCharts (n := 0),
      w c • (Θ c (J x)).compContinuousLinearMap J := fun x => by
    rw [seamFibre_eq_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_euclideanSpace_fin_zero, seamDensity]
    refine (indicator_of_mem (hmem c _) _).trans ?_
    refine ContinuousAlternatingMap.ext fun u => ?_
    show w c * _ = w c * _
    refine congrArg (w c * ·) ?_
    refine (secondSlot_apply _ _ _).trans ?_
    refine congrArg _ (funext fun i => ?_)
    exact Prod.ext (congrArg Prod.fst (Fin.append_left _ _ i)) (Subsingleton.elim _ _)
  rw [funext hfun, extDeriv, fderiv_fun_sum fun c _ => (hg c).fun_const_smul _,
    ← alternatizeUncurryFinCLM_apply (𝕜 := ℝ), _root_.map_sum, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [fderiv_fun_const_smul (hg c), _root_.map_smul, alternatizeUncurryFinCLM_apply,
    ContinuousAlternatingMap.smul_apply,
    integral_euclideanSpace_fin_zero]
  refine Eq.trans ?_ (indicator_of_mem (hmem c _) _).symm
  show w c * _ = w c * _
  refine congrArg (w c * ·) ?_
  have h : extDeriv (fun x => (Θ c (J x)).compContinuousLinearMap (fderiv ℝ J x)) ζ = _ :=
    _root_.extDeriv_pullback (r := ∞) (hd c) J.contDiff.contDiffAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  simp only [ContinuousLinearMap.fderiv] at h
  refine (congrArg (fun a : E [⋀^Fin (q + 1)]→L[ℝ] ℝ => a v) h).trans ?_
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg _ (funext fun i => Prod.ext ?_ (Subsingleton.elim _ _))
  refine Fin.addCases (m := q + 1) (n := 0) (fun j => ?_) (fun j => j.elim0) i
  simp only [appendSlots, Function.comp_apply, Equiv.symm_trans_apply, finCongr_symm,
    finCongr_apply, Fin.cast_eq_self,
    finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- **The differential of the integrated form is the integral of the differential** of the product
of the forms, with the coordinate vectors of the seam point in its last arguments. -/
theorem extDeriv_seamFibre (hU : IsOpen U)
    (hF : ∀ c, ContDiffOn ℝ ∞
      (fun p : E × EuclideanSpace ℝ (Fin n) => seamReading q (F p.1) c p.2)
      (U ×ˢ (extChartAt (𝓡 n) c).target))
    (hζ : ζ ∈ U) (v : Fin (q + 1) → E) :
    extDeriv (fun ζ => seamFibre oS q (F ζ)) ζ v =
      ∑ c ∈ seamCharts (n := n), ∫ z, (extChartAt (𝓡 n) c).target.indicator (fun z =>
        seamPointWeight oS c ((extChartAt (𝓡 n) c).symm z) *
          extDeriv (fun p : E × EuclideanSpace ℝ (Fin n) => seamReading q (F p.1) c p.2)
            (ζ, z) (Sum.elim (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin n)) ∘ v)
              (fun a => (0, EuclideanSpace.single a 1)) ∘
              (appendSlots (show q + 1 + n = q + n + 1 by omega)).symm)) z := by
  cases n with
  | zero => exact extDeriv_seamFibre_zero hU hF hζ v
  | succ m => exact extDeriv_seamFibre_succ hU hF hζ v

end General

end QuantisationTheory.BVBFV
