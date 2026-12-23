/-
Forms integrated over one point of a seam depend smoothly on parameters.
-/
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.Manifold.Integral.Fubini
import Canon.Lemmas.Manifold.ProductForm.Slots
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibre
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# Smoothness of the integral over a seam point

In the chart at `c` the forms at a seam point are read on the coordinate vectors of the point.  If
their product is smooth in a parameter and the coordinates, the integrated form is smooth in the
parameter, is differentiated under the integral and is bounded by the integrals of the bounds.

## Main definitions

* `QuantisationTheory.BVBFV.seamReading`: the product read in a chart of the seam.
* `QuantisationTheory.BVBFV.seamDensity`: the weighted contraction in a chart.

## Main results

* `QuantisationTheory.BVBFV.seamFibre_eq_sum`: the integrated form as a finite sum over charts.
* `QuantisationTheory.BVBFV.integrable_seamDensity`: continuous readings give integrable densities.
* `QuantisationTheory.BVBFV.contDiffOn_seamFibre`: smoothness.
* `QuantisationTheory.BVBFV.fderiv_seamFibre_apply`: differentiation under the integral.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm wedgeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The sign of a basis of the model space read in a chart is constant near each point of the
chart. -/
theorem frameSign_chartBasis_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (b : Basis (Fin (finrank ℝ E)) ℝ E) {c p₀ : M}
    (hp₀ : p₀ ∈ (extChartAt I c).source) :
    ∀ᶠ p in 𝓝 p₀, Manifold.frameSign (o.toFun p) (fun a => tangentCoordChange I c p p (b a)) =
      Manifold.frameSign (o.toFun p₀) fun a => tangentCoordChange I c p₀ p₀ (b a) := by
  let S := (finBasis ℝ E).constr ℝ ⇑b
  have hS : LinearMap.det S ≠ 0 := by
    rw [show S = ((finBasis ℝ E).equiv b (Equiv.refl _)).toLinearMap from
      (finBasis ℝ E).ext fun i => by simp [S]]
    exact (LinearEquiv.isUnit_det' _).ne_zero
  have key : ∀ p ∈ (extChartAt I c).source,
      Manifold.frameSign (o.toFun p) (fun a => tangentCoordChange I c p p (b a)) =
        SignType.sign (LinearMap.det S) *
          Manifold.frameSign (o.toFun p) (Manifold.chartFrame I c p) := fun p hp => by
    have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
    have hT : LinearMap.det (tangentCoordChange I c p p).toLinearMap ≠ 0 :=
      Manifold.det_tangentCoordChange_ne_zero I hp
    have h1 := Manifold.frameSign_comp_basis (V := TangentSpace I p) (o.toFun p) b
      (tangentCoordChange I c p p).toLinearMap hT
    have h2 := Manifold.frameSign_comp_basis (V := TangentSpace I p) (o.toFun p) (finBasis ℝ E) S hS
    have h3 := Manifold.frameSign_comp_basis (V := TangentSpace I p) (o.toFun p) (finBasis ℝ E)
      (tangentCoordChange I c p p).toLinearMap hT
    have h4 : ⇑S ∘ ⇑(finBasis ℝ E) = ⇑b := funext fun i => (finBasis ℝ E).constr_basis ℝ _ i
    exact h1.trans ((congrArg (fun t : ℝ => (SignType.sign (LinearMap.det
      (tangentCoordChange I c p p).toLinearMap) : ℝ) * t)
        ((congrArg (Manifold.frameSign (o.toFun p)) h4.symm).trans h2)).trans
          ((mul_left_comm _ _ _).trans (congrArg _ h3.symm)))
  filter_upwards [Manifold.frameSign_chartFrame_eventuallyEq I o hp₀,
    (isOpen_extChartAt_source (I := I) c).mem_nhds hp₀] with p h hp
  rw [key p hp, key p₀ hp₀, h]

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

variable (n E) in
/-- The standard vectors of the second factor put in the last arguments, as a map of forms. -/
def standardSlot (q : ℕ) :
    ((E × EuclideanSpace ℝ (Fin n)) [⋀^Fin (q + n)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin q]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.insertSlots (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin n)))
    finSumFinEquiv
    fun a => (0, EuclideanSpace.single a 1)

/-- It is the contraction with the standard vectors. -/
theorem standardSlot_apply (q : ℕ) (θ : (E × EuclideanSpace ℝ (Fin n)) [⋀^Fin (q + n)]→L[ℝ] ℝ) :
    standardSlot n E q θ = secondSlot θ fun a => EuclideanSpace.single a 1 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [standardSlot, ContinuousAlternatingMap.insertSlots_apply, secondSlot_apply]
  refine congrArg θ (funext fun i => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pairFrame]

/-- The product of the forms at a point, read on the coordinate vectors of the chart at `c`. -/
def seamReading (q : ℕ) (F : S → List (HomForm (E × EuclideanSpace ℝ (Fin n)))) (c : S)
    (z : EuclideanSpace ℝ (Fin n)) : (E × EuclideanSpace ℝ (Fin n)) [⋀^Fin (q + n)]→L[ℝ] ℝ :=
  (wedgeForm (q + n) (F ((extChartAt (𝓡 n) c).symm z))).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ E).prodMap
      (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z) ((extChartAt (𝓡 n) c).symm z)))

/-- The weighted contraction in the chart at `c`, zero outside it. -/
def seamDensity (oS : Manifold.Orientation (𝓡 n) S) (q : ℕ)
    (F : S → List (HomForm (E × EuclideanSpace ℝ (Fin n)))) (c : S) :
    EuclideanSpace ℝ (Fin n) → E [⋀^Fin q]→L[ℝ] ℝ :=
  (extChartAt (𝓡 n) c).target.indicator fun z =>
    seamPointWeight oS c ((extChartAt (𝓡 n) c).symm z) •
      secondSlot (seamReading q F c z) fun a => EuclideanSpace.single a 1

variable (oS : Manifold.Orientation (𝓡 n) S) {q : ℕ}

/-- The charts with a weight. -/
def seamCharts : Finset S :=
  (Manifold.finite_partition_ne_zero
    (Manifold.chartPartition (𝓡 n) S).1.toPartitionOfUnity).toFinset

/-- **The integrated form is a finite sum over charts.** -/
theorem seamFibre_eq_sum (F : S → List (HomForm (E × EuclideanSpace ℝ (Fin n)))) :
    seamFibre oS q F = ∑ c ∈ seamCharts (n := n), ∫ z, seamDensity oS q F c z := by
  have hint : ∀ c, ∫ z, seamDensity oS q F c z =
      ∫ z in (extChartAt (𝓡 n) c).target, seamPointWeight oS c ((extChartAt (𝓡 n) c).symm z) •
        secondSlot (wedgeForm (q + n) (F ((extChartAt (𝓡 n) c).symm z)))
          (seamPointFrame c ((extChartAt (𝓡 n) c).symm z)) := fun c => by
    rw [seamDensity, integral_indicator (isOpen_extChartAt_target c).measurableSet]
    refine setIntegral_congr_fun (isOpen_extChartAt_target c).measurableSet fun z _ => ?_
    simp only [seamReading, secondSlot_compContinuousLinearMap]
    rfl
  simp only [hint]
  refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
  by_contra h
  refine hc ?_
  simp only [seamCharts, Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq] at h
  simp [seamPointWeight, show ∀ x, (Manifold.chartPartition (𝓡 n) S).1 c x = 0 from fun x => by
    by_contra hx; exact h fun h0 => hx (congrFun h0 x)]

variable {oS}

/-- The weighted contraction vanishes outside a compact set of the chart. -/
theorem seamDensity_eq_zero (F : S → List (HomForm (E × EuclideanSpace ℝ (Fin n)))) {c : S}
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∉ extChartAt (𝓡 n) c '' tsupport ((Manifold.chartPartition (𝓡 n) S).1 c)) :
    seamDensity oS q F c z = 0 := by
  refine indicator_apply_eq_zero.2 fun ht => ?_
  have h : (Manifold.chartPartition (𝓡 n) S).1 c ((extChartAt (𝓡 n) c).symm z) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hy => hz ⟨_, hy, (extChartAt (𝓡 n) c).right_inv ht⟩
  rw [seamPointWeight, h, zero_mul, zero_smul]

/-- The coordinates of the support of a weight form a compact subset of the chart. -/
theorem isCompact_weightSupport (c : S) :
    IsCompact (extChartAt (𝓡 n) c '' tsupport ((Manifold.chartPartition (𝓡 n) S).1 c)) ∧
      extChartAt (𝓡 n) c '' tsupport ((Manifold.chartPartition (𝓡 n) S).1 c) ⊆
        (extChartAt (𝓡 n) c).target := by
  have hsub : tsupport ((Manifold.chartPartition (𝓡 n) S).1 c) ⊆ (extChartAt (𝓡 n) c).source :=
    Manifold.chartPartition_isSubordinate (𝓡 n) c
  exact ⟨(isClosed_tsupport _).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt c).mono hsub),
    image_subset_iff.2 fun y hy => (extChartAt (𝓡 n) c).map_source (hsub hy)⟩

/-- The weight is smooth in the coordinates of the chart. -/
theorem contDiffAt_seamPointWeight {c : S} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    ContDiffAt ℝ ∞ (fun z => seamPointWeight oS c ((extChartAt (𝓡 n) c).symm z)) z := by
  have ht : IsOpen (extChartAt (𝓡 n) c).target := isOpen_extChartAt_target c
  have hρ : ContDiffAt ℝ ∞ (fun z =>
      (Manifold.chartPartition (𝓡 n) S).1 c ((extChartAt (𝓡 n) c).symm z)) z :=
    (((Manifold.chartPartition (𝓡 n) S).1 c).contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm c)).contDiffOn.contDiffAt (ht.mem_nhds hz)
  have hsign := ((continuousOn_extChartAt_symm c).continuousAt (ht.mem_nhds hz)).eventually
    (frameSign_chartBasis_eventuallyEq oS
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin).symm)
      ((extChartAt (𝓡 n) c).map_target hz))
  refine (hρ.mul (contDiffAt_const (c := Manifold.frameSign (oS.toFun ((extChartAt (𝓡 n) c).symm z))
    fun a => seamPointFrame c ((extChartAt (𝓡 n) c).symm z)
      (Fin.cast finrank_euclideanSpace_fin a)))).congr_of_eventuallyEq ?_
  filter_upwards [hsign] with w hw
  simp only [seamPointWeight, seamPointFrame]
  simp only [Basis.coe_reindex, OrthonormalBasis.coe_toBasis, Function.comp_apply,
    EuclideanSpace.basisFun_apply, Equiv.symm_symm, finCongr_apply] at hw
  rw [hw]

/-- The densities of readings continuous in the coordinates are integrable. -/
theorem integrable_seamDensity {F : S → List (HomForm (E × EuclideanSpace ℝ (Fin n)))}
    {c : S} (hF : ContinuousOn (seamReading q F c) (extChartAt (𝓡 n) c).target) :
    Integrable (seamDensity oS q F c) := by
  obtain ⟨hK, hKt⟩ := isCompact_weightSupport (n := n) c
  have hcont : ContinuousOn (seamDensity oS q F c)
      (extChartAt (𝓡 n) c '' tsupport ((Manifold.chartPartition (𝓡 n) S).1 c)) := by
    have hweight : ContinuousOn (fun z => seamPointWeight oS c ((extChartAt (𝓡 n) c).symm z))
        (extChartAt (𝓡 n) c).target := fun z hz =>
      (contDiffAt_seamPointWeight hz).continuousAt.continuousWithinAt
    refine ((hweight.smul ((standardSlot n E q).continuous.comp_continuousOn hF)).mono hKt).congr
      fun z hz => ?_
    rw [seamDensity, indicator_of_mem (hKt hz), Pi.smul_apply', Function.comp_apply,
      standardSlot_apply]
  exact (hcont.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero fun z hz =>
    seamDensity_eq_zero _ hz

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {U : Set Q}
  {F : Q → S → List (HomForm (E × EuclideanSpace ℝ (Fin n)))}

/-- The weighted contraction of a smooth family is smooth on all vectors of the seam. -/
theorem contDiffOn_seamDensity (hU : IsOpen U) {c : S}
    (hF : ContDiffOn ℝ ∞ (fun p : Q × EuclideanSpace ℝ (Fin n) => seamReading q (F p.1) c p.2)
      (U ×ˢ (extChartAt (𝓡 n) c).target)) :
    ContDiffOn ℝ ∞ (fun p : Q × EuclideanSpace ℝ (Fin n) => seamDensity oS q (F p.1) c p.2)
      (U ×ˢ univ) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hK, hKt⟩ := isCompact_weightSupport (n := n) c
  by_cases ht : p.2 ∈ (extChartAt (𝓡 n) c).target
  · have hn := (hU.prod (isOpen_extChartAt_target c)).mem_nhds ⟨hp.1, ht⟩
    refine (((contDiffAt_seamPointWeight (oS := oS) ht).comp p contDiffAt_snd).smul
      ((standardSlot n E q).contDiff.contDiffAt.comp p (hF.contDiffAt hn))).congr_of_eventuallyEq ?_
    filter_upwards [hn] with r hr
    rw [seamDensity, indicator_of_mem hr.2, Pi.smul_apply', Function.comp_apply,
      Function.comp_apply,
      standardSlot_apply]
  · refine (contDiffAt_const (c := (0 : E [⋀^Fin q]→L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds fun h => ht (hKt h))] with r hr
    exact seamDensity_eq_zero _ hr

/-- **The integrated form is smooth in parameters.** -/
theorem contDiffOn_seamFibre (hU : IsOpen U)
    (hF : ∀ c, ContDiffOn ℝ ∞ (fun p : Q × EuclideanSpace ℝ (Fin n) => seamReading q (F p.1) c p.2)
      (U ×ˢ (extChartAt (𝓡 n) c).target)) :
    ContDiffOn ℝ ∞ (fun ζ => seamFibre oS q (F ζ)) U := by
  simp only [seamFibre_eq_sum]
  refine ContDiffOn.sum fun c _ => ?_
  obtain ⟨R, hR⟩ := (isCompact_weightSupport (n := n) c).1.isBounded.exists_norm_le
  exact AngularForm.contDiffOn_integral (R := fun _ => R) hU (contDiffOn_seamDensity hU (hF c))
    continuousOn_const fun ζ _ z hz => hR z (by_contra fun h => hz (seamDensity_eq_zero _ h))

/-- **The integrated form is differentiated under the integral.** -/
theorem fderiv_seamFibre_apply (hU : IsOpen U)
    (hF : ∀ c, ContDiffOn ℝ ∞ (fun p : Q × EuclideanSpace ℝ (Fin n) => seamReading q (F p.1) c p.2)
      (U ×ˢ (extChartAt (𝓡 n) c).target)) {ζ : Q} (hζ : ζ ∈ U) (v : Q) :
    fderiv ℝ (fun ζ => seamFibre oS q (F ζ)) ζ v =
      ∑ c ∈ seamCharts (n := n), ∫ z, fderiv ℝ (fun ζ => seamDensity oS q (F ζ) c z) ζ v := by
  simp only [seamFibre_eq_sum]
  have hR := fun c => (isCompact_weightSupport (n := n) (S := S) c).1.isBounded.exists_norm_le
  choose R hR using hR
  have hd : ∀ c, DifferentiableAt ℝ (fun ζ => ∫ z, seamDensity oS q (F ζ) c z) ζ := fun c =>
    ((AngularForm.contDiffOn_integral (R := fun _ => R c) hU (contDiffOn_seamDensity hU (hF c))
      continuousOn_const fun ζ _ z hz => hR c z
        (by_contra fun h => hz (seamDensity_eq_zero _ h))).contDiffAt
          (hU.mem_nhds hζ)).differentiableAt (by simp)
  rw [fderiv_fun_sum fun c _ => hd c, _root_.sum_apply]
  exact Finset.sum_congr rfl fun c _ => AngularForm.fderiv_integral_apply (R := fun _ => R c) hU
    (contDiffOn_seamDensity hU (hF c)) continuousOn_const
    (fun ζ _ z hz => hR c z (by_contra fun h => hz (seamDensity_eq_zero _ h))) hζ v

end QuantisationTheory.BVBFV
