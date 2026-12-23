/-
The part of a seam integral near the seam point at which a polar leg is singular.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PolarLeg
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PolarLegWedge
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreLocal

/-!
# The part near the singular seam point

With a cut-off in the image of the parametrisation, the seam integral of a polar leg times a smooth
form is the integral over the seam of a polar family, which vanishes on the face on horizontal
vectors.

## Main definitions

* `QuantisationTheory.BVBFV.seamParameterSign`: the sign of the parametrised seam frame.
* `QuantisationTheory.BVBFV.legNear`: the polar family.

## Main results

* `QuantisationTheory.BVBFV.IsPolarLeg.isPolarFamily_legNear`: it is a polar family.
* `QuantisationTheory.BVBFV.IsPolarLeg.polarIntegral_legNear`: its integral.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm wedgeForm wedgeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (SeamVector n) S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s₀ : S}
  {ψ : SeamVector n → SeamVector n} {W : Set (SeamVector n)} {T : Set (PointVector n)}
  {L : S → PointVector n × SeamVector n → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
  {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}

/-- The seam parameter of polar coordinates around it of the point `u` with horizontal part
`q.1.1`. -/
def polarBase (q : PolarArgument n (SeamVector n × X)) : SeamVector n :=
  q.1.1 - q.2.1 • horizontal (‖q.2.2‖⁻¹ • q.2.2)

/-- The point of polar coordinates around the seam parameter `polarBase q`. -/
def polarCentre (q : PolarArgument n (SeamVector n × X)) : PointVector n :=
  seamInclusion (polarBase q) + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Its horizontal part. -/
theorem horizontal_polarCentre (q : PolarArgument n (SeamVector n × X)) :
    horizontal (polarCentre q) = q.1.1 := by
  simp [polarCentre, polarBase, horizontal_seamInclusion]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The centre on the face. -/
theorem polarCentre_eq (q : PolarArgument n (SeamVector n × X))
    (h : q.2.1 • (‖q.2.2‖⁻¹ • q.2.2) 0 = 0) : polarCentre q = seamInclusion q.1.1 := by
  rw [← horizontal_polarCentre q, seamInclusion_horizontal]
  rw [polarCentre, polarBase]
  simpa using h

variable [IsManifold (𝓡 n) ∞ S]

/-- The parametrised seam point is differentiable. -/
theorem IsPolarLeg.mfderiv_seamParameterPoint (hL : IsPolarLeg s₀ ψ W T L A) {a : SeamVector n}
    (ha : a ∈ W) :
    MDifferentiableAt (𝓡 n) (𝓡 n) (seamParameterPoint s₀ ψ) a ∧
      mfderiv (𝓡 n) (𝓡 n) (seamParameterPoint s₀ ψ) a =
        (tangentCoordChange (𝓡 n) s₀ (seamParameterPoint s₀ ψ a)
          (seamParameterPoint s₀ ψ a)).comp (fderiv ℝ ψ a) := by
  have hz := hL.param_mapsTo ha
  have hd := ((hL.param_smooth.contDiffAt (hL.isOpen_parameters.mem_nhds ha)).differentiableAt
    (n := ∞) (by simp)).hasFDerivAt.hasMFDerivAt
  have hs : HasMFDerivAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) s₀).symm (ψ a)
      (tangentCoordChange (𝓡 n) s₀ (seamParameterPoint s₀ ψ a)
        (seamParameterPoint s₀ ψ a)) := by
    have h1 := (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) hz).hasMFDerivWithinAt
    have hp : (extChartAt (𝓡 n) s₀).symm (ψ a) ∈ (chartAt (SeamVector n) s₀).source := by
      rw [← extChartAt_source (I := 𝓡 n)]
      exact (extChartAt (𝓡 n) s₀).map_target hz
    have h2 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) hp
    rw [(extChartAt (𝓡 n) s₀).right_inv hz] at h2
    rw [ModelWithCorners.range_eq_univ] at h1 h2
    rw [h2] at h1
    exact h1.hasMFDerivAt univ_mem
  have h := hs.comp a hd
  exact ⟨h.mdifferentiableAt, h.mfderiv⟩

variable (oS : Manifold.Orientation (𝓡 n) S) (pr : E →L[ℝ] PointVector n) (v : Fin q → E)
  (B : S → X × SeamVector n → (E × SeamVector n) [⋀^Fin q]→L[ℝ] ℝ)
  (κ : PointVector n → ℝ) (χ : S → ℝ)

/-- The sign of the seam frame of the parametrisation. -/
def seamParameterSign (s₀ : S) (ψ : SeamVector n → SeamVector n) (a : SeamVector n) : ℝ :=
  Manifold.frameSign (oS.toFun (seamParameterPoint s₀ ψ a)) fun i =>
    mfderiv (𝓡 n) (𝓡 n) (seamParameterPoint s₀ ψ) a
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)

/-- The sign is locally constant. -/
theorem IsPolarLeg.seamParameterSign_eventuallyEq (hL : IsPolarLeg s₀ ψ W T L A)
    {a : SeamVector n} (ha : a ∈ W) :
    ∀ᶠ b in 𝓝 a, seamParameterSign oS s₀ ψ b = seamParameterSign oS s₀ ψ a := by
  set σ := seamParameterPoint s₀ ψ
  set β := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ))).symm
  have hβ : ∀ i, β i = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1 := fun i =>
    by simp [β]
  have hdet : ∀ b ∈ W, (fderiv ℝ ψ b).det ≠ 0 := fun b hb =>
    (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ b).toLinearMap
      (hL.param_injective b hb))).ne_zero
  have key : ∀ b ∈ W, seamParameterSign oS s₀ ψ b = SignType.sign (fderiv ℝ ψ b).det *
      Manifold.frameSign (oS.toFun (σ b))
        fun i => tangentCoordChange (𝓡 n) s₀ (σ b) (σ b) (β i) := fun b hb => by
    have : FiniteDimensional ℝ (TangentSpace (𝓡 n) (σ b)) :=
      inferInstanceAs (FiniteDimensional ℝ (SeamVector n))
    set C := (tangentCoordChange (𝓡 n) s₀ (σ b) (σ b)).toLinearMap
    have hC : LinearMap.det C ≠ 0 :=
      Manifold.det_tangentCoordChange_ne_zero (𝓡 n)
        ((extChartAt (𝓡 n) s₀).map_target (hL.param_mapsTo hb))
    have hCD : LinearMap.det (C ∘ₗ (fderiv ℝ ψ b).toLinearMap) ≠ 0 := by
      rw [LinearMap.det_comp]; exact mul_ne_zero hC (hdet b hb)
    have h1 := Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 n) (σ b)) (oS.toFun (σ b)) β
      (C ∘ₗ (fderiv ℝ ψ b).toLinearMap) hCD
    have h2 := Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 n) (σ b)) (oS.toFun (σ b)) β
      C hC
    rw [seamParameterSign, (hL.mfderiv_seamParameterPoint hb).2]
    simp only [← hβ]
    refine h1.trans (Eq.trans ?_ (congrArg _ h2.symm))
    show (SignType.sign (LinearMap.det (C ∘ₗ (fderiv ℝ ψ b).toLinearMap)) : ℝ) * _ = _
    rw [LinearMap.det_comp, sign_mul, SignType.coe_mul]
    rw [ContinuousLinearMap.det]
    exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)
  have hW := hL.isOpen_parameters
  have hsign : ∀ᶠ b in 𝓝 a, SignType.sign (fderiv ℝ ψ b).det = SignType.sign (fderiv ℝ ψ a).det :=
    by
    have hc : ContinuousAt (fun b => (fderiv ℝ ψ b).det) a :=
      ((ContinuousLinearMap.continuous_det.comp_continuousOn
        (hL.param_smooth.continuousOn_fderiv_of_isOpen hW (by simp)))).continuousAt (hW.mem_nhds ha)
    rcases (hdet a ha).lt_or_gt with h | h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with b hb
      rw [sign_neg h, sign_neg hb]
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with b hb
      rw [sign_pos h, sign_pos hb]
  filter_upwards [hsign, hW.mem_nhds ha,
    (hL.mfderiv_seamParameterPoint ha).1.continuousAt.eventually
      (frameSign_chartBasis_eventuallyEq oS β
        ((extChartAt (𝓡 n) s₀).map_target (hL.param_mapsTo ha)))] with b h1 hb h2
  rw [key b hb, key a ha, h1, h2]

/-- **The family near the seam point.** -/
def legNear (s₀ : S) (ψ : SeamVector n → SeamVector n) (W : Set (SeamVector n))
    (A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ)
    (q : PolarArgument n (SeamVector n × X)) : ℝ :=
  W.indicator (fun b => κ (polarCentre q) * (χ (seamParameterPoint s₀ ψ b) *
    (seamParameterSign oS s₀ ψ b * legWedge pr v (A (b, q.2))
      ((B s₀ (q.1.2, ψ b)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ E).prodMap (fderiv ℝ ψ b)))))) (polarBase q)

variable {oS pr v B κ χ} (hL : IsPolarLeg s₀ ψ W T L A) {U : Set X}
  {K : Set (SeamVector n)} (hK : IsCompact K) (hKW : K ⊆ W)
  (hχ0 : ∀ b ∈ W, b ∉ K → χ (seamParameterPoint s₀ ψ b) = 0)
  (hB : ContDiffOn ℝ ∞ (B s₀) (U ×ˢ (extChartAt (𝓡 n) s₀).target))
  (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hκT : tsupport κ ⊆ T)
  (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)

omit [IsManifold (𝓡 n) ∞ S] [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Centre and base in the domain of the polar form. -/
theorem mem_polarLegDomain {q : PolarArgument n (SeamVector n × X)}
    (hq : q ∈ polarFamilyDomain n (univ ×ˢ U)) (hb : polarBase q ∈ W) (hu : polarCentre q ∈ T) :
    ((polarBase q, q.2) : PolarArgument n (SeamVector n)) ∈ polarLegDomain W T :=
  ⟨⟨mem_univ _, hq.2⟩, hb, hu⟩

include hL hK hKW hχ0 hB hκ hκc hκT hχ in
/-- **It is a polar family.** -/
theorem IsPolarLeg.isPolarFamily_legNear :
    ∃ M : ℝ, IsPolarFamily (univ ×ˢ U) (fun _ => M)
      (legNear oS pr v B κ χ s₀ ψ W A : PolarArgument n (SeamVector n × X) → ℝ) := by
  obtain ⟨M₁, hM₁⟩ := hκc.isCompact.isBounded.exists_norm_le
  obtain ⟨M₂, hM₂⟩ := (hK.image seamInclusion.continuous).isBounded.exists_norm_le
  refine ⟨M₁ + M₂, fun p hp => ?_, continuousOn_const, fun p hp hlt => ?_⟩
  · set D := polarFamilyDomain n ((univ : Set (SeamVector n)) ×ˢ U)
    have hθ : ∀ r ∈ D, r.2.2 ≠ 0 := fun r hr => hr.2.2.1
    have hdir : ContDiffOn ℝ ∞
        (fun r : PolarArgument n (SeamVector n × X) => ‖r.2.2‖⁻¹ • r.2.2) D :=
      (((contDiff_snd.comp contDiff_snd).contDiffOn.norm ℝ hθ).inv
        fun r hr => norm_ne_zero_iff.2 (hθ r hr)).smul (contDiff_snd.comp contDiff_snd).contDiffOn
    have hρ : ContDiff ℝ ∞ fun r : PolarArgument n (SeamVector n × X) => r.2.1 :=
      contDiff_fst.comp contDiff_snd
    have hbase : ContDiffOn ℝ ∞ (polarBase (n := n) (X := X)) D :=
      (contDiff_fst.comp contDiff_fst).contDiffOn.sub
        (hρ.contDiffOn.smul (horizontal.contDiff.comp_contDiffOn hdir))
    have hcentre : ContDiffOn ℝ ∞ (polarCentre (n := n) (X := X)) D :=
      (seamInclusion.contDiff.comp_contDiffOn hbase).add (hρ.contDiffOn.smul hdir)
    by_cases hb : polarBase p ∈ W
    swap
    · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        (indicator_of_notMem hb _)
      filter_upwards [(hbase.continuousOn p hp).preimage_mem_nhdsWithin
        (hK.isClosed.isOpen_compl.mem_nhds fun h => hb (hKW h))] with r hr
      by_cases hrW : polarBase r ∈ W
      · rw [legNear, indicator_of_mem hrW, hχ0 _ hrW hr]
        simp
      · exact indicator_of_notMem hrW _
    by_cases hu : polarCentre p ∈ T
    swap
    · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [(hcentre.continuousOn p hp).preimage_mem_nhdsWithin
          ((isClosed_tsupport κ).isOpen_compl.mem_nhds fun h => hu (hκT h))] with r hr
        by_cases hrW : polarBase r ∈ W
        · rw [legNear, indicator_of_mem hrW, image_eq_zero_of_notMem_tsupport hr]
          simp
        · exact indicator_of_notMem hrW _
      · rw [legNear, indicator_of_mem hb, image_eq_zero_of_notMem_tsupport fun h => hu (hκT h)]
        simp
    set O := D ∩ ((polarBase (n := n) (X := X)) ⁻¹' W ∩ polarCentre ⁻¹' T)
    have hO : O ∈ 𝓝[D] p := inter_mem self_mem_nhdsWithin (inter_mem
      ((hbase.continuousOn p hp).preimage_mem_nhdsWithin (hL.isOpen_parameters.mem_nhds hb))
      ((hcentre.continuousOn p hp).preimage_mem_nhdsWithin (hL.isOpen_points.mem_nhds hu)))
    have hbO : ContDiffOn ℝ ∞ (polarBase (n := n) (X := X)) O := hbase.mono inter_subset_left
    have hA : ContDiffOn ℝ ∞ (fun r : PolarArgument n (SeamVector n × X) => A (polarBase r, r.2))
        O :=
      hL.polar_smooth.comp (hbO.prodMk contDiff_snd.contDiffOn)
        fun r hr => mem_polarLegDomain hr.1 hr.2.1 hr.2.2
    have hψO : ContDiffOn ℝ ∞ (fun r => ψ (polarBase r)) O :=
      hL.param_smooth.comp hbO fun r hr => hr.2.1
    have hDψ : ContDiffOn ℝ ∞ (fun r => (ContinuousLinearMap.id ℝ E).prodMap
        (fderiv ℝ ψ (polarBase r))) O := by
      exact (ContinuousLinearMap.prodMapL ℝ E E (SeamVector n)
        (SeamVector n)).contDiff.comp_contDiffOn
        (contDiffOn_const.prodMk ((hL.param_smooth.fderiv_of_isOpen hL.isOpen_parameters
          le_rfl).comp hbO fun r hr => hr.2.1))
    have hBO : ContDiffOn ℝ ∞ (fun r : PolarArgument n (SeamVector n × X) =>
        B s₀ (r.1.2, ψ (polarBase r))) O :=
      hB.comp ((contDiff_snd.comp contDiff_fst).contDiffOn.prodMk hψO)
        fun r hr => ⟨hr.1.1.2, hL.param_mapsTo hr.2.1⟩
    have hwedge : ContDiffOn ℝ ∞ (fun r => legWedge pr v (A (polarBase r, r.2))
        ((B s₀ (r.1.2, ψ (polarBase r))).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ E).prodMap (fderiv ℝ ψ (polarBase r))))) O :=
      contDiffOn_legWedge pr v hA
        (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
          (hBO.prodMk hDψ))
    have hχO : ContDiffOn ℝ ∞ (fun r => χ (seamParameterPoint s₀ ψ (polarBase r))) O :=
      ((hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm s₀)).contDiffOn).comp hψO
        fun r hr => hL.param_mapsTo hr.2.1
    have hall : ContDiffWithinAt ℝ ∞ (fun r => κ (polarCentre r) *
        (χ (seamParameterPoint s₀ ψ (polarBase r)) * (seamParameterSign oS s₀ ψ (polarBase p) *
          legWedge pr v (A (polarBase r, r.2))
            ((B s₀ (r.1.2, ψ (polarBase r))).compContinuousLinearMap
              ((ContinuousLinearMap.id ℝ E).prodMap (fderiv ℝ ψ (polarBase r))))))) D p :=
      (((hκ.comp_contDiffOn (hcentre.mono inter_subset_left)).mul
        (hχO.mul (contDiffOn_const.mul hwedge))) p ⟨hp, hb, hu⟩).mono_of_mem_nhdsWithin hO
    refine hall.congr_of_eventuallyEq ?_ (indicator_of_mem hb _)
    filter_upwards [hO, (hbase.continuousOn p hp).tendsto.eventually
      (hL.seamParameterSign_eventuallyEq oS hb)] with r hr hs
    rw [legNear, indicator_of_mem (show polarBase r ∈ W from hr.2.1), hs]
  · refine indicator_apply_eq_zero.2 fun hb => ?_
    by_contra h
    obtain ⟨hκ0, hrest⟩ := mul_ne_zero_iff.1 h
    have h1 := hM₁ _ (subset_tsupport κ hκ0)
    have h2 := hM₂ _ (mem_image_of_mem seamInclusion
      (by_contra fun hbK => left_ne_zero_of_mul hrest (hχ0 _ hb hbK)))
    have hn : ‖p.2.1 • (‖p.2.2‖⁻¹ • p.2.2)‖ = p.2.1 := by
      rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp.2.2.1),
        mul_one, Real.norm_of_nonneg hp.2.1]
    rw [show p.2.1 • (‖p.2.2‖⁻¹ • p.2.2) = polarCentre p - seamInclusion (polarBase p) by
      simp [polarCentre]] at hn
    exact absurd hlt (not_lt.2 (hn ▸ (norm_sub_le _ _).trans (add_le_add h1 h2)))

variable (hv : ∀ i, pr (v i) 0 = 0)

include hL hκT hv in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- It vanishes on the face on horizontal vectors. -/
theorem IsPolarLeg.legNear_eq_zero {p : PolarArgument n (SeamVector n × X)}
    (hp : p ∈ polarFamilyDomain n (univ ×ˢ U)) (h0 : p.2.2 0 = 0) :
    legNear oS pr v B κ χ s₀ ψ W A p = 0 := by
  refine indicator_apply_eq_zero.2 fun hb => ?_
  by_cases hu : polarCentre p ∈ T
  · rw [legWedge_eq_zero hv (hL.polar_face _ (mem_polarLegDomain hp hb hu) h0)]
    simp
  · rw [image_eq_zero_of_notMem_tsupport fun h => hu (hκT h), zero_mul]

variable {F : S → List (HomForm (E × SeamVector n))}

include hL hκT in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- **Its integral** is the part of the seam integral in the parametrisation. -/
theorem IsPolarLeg.polarIntegral_legNear (a : SeamVector n) (w : X) {t : ℝ} (ht : 0 < t)
    (hF : polarPoint t a ∈ T → ∀ z ∈ (extChartAt (𝓡 n) s₀).target,
      seamReading q F s₀ z = wedgeForm (q + n)
        [(⟨n, (L s₀ (polarPoint t a, z)).compContinuousLinearMap
            (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))⟩ :
          HomForm (E × SeamVector n)), ⟨q, B s₀ (w, z)⟩]) :
    polarIntegral n (legNear oS pr v B κ χ s₀ ψ W A) ((a, w), fun _ => t) =
      κ (polarPoint t a) * ∫ b in W, χ (seamParameterPoint s₀ ψ b) *
        (seamParameterSign oS s₀ ψ b * seamPointForm F v (seamParameterPoint s₀ ψ b)
          fun i => mfderiv (𝓡 n) (𝓡 n) (seamParameterPoint s₀ ψ) b
            (EuclideanSpace.single i 1)) := by
  rw [← integral_indicator hL.isOpen_parameters.measurableSet, ← integral_const_mul,
    ← integral_sub_left_eq_self _ _ a]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  set d := polarPoint t c
  have hd := norm_polarPoint_pos ht c
  have hθ : ‖‖d‖⁻¹ • d‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hd)
  have hρθ : ‖d‖ • (‖d‖⁻¹ • d) = d := by rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  set p : PolarArgument n (SeamVector n × X) := ((a, w), ‖d‖, ‖d‖⁻¹ • d)
  have hb : polarBase p = a - c := by
    simp only [polarBase, p, hθ, inv_one, one_smul]
    rw [← map_smul, hρθ, horizontal_polarPoint]
  have hu : polarCentre p = polarPoint t a := by
    simp only [polarCentre, hb, p, hθ, inv_one, one_smul]
    rw [hρθ]
    simp only [d, polarPoint, map_sub]
    abel
  show (‖d‖ ^ n)⁻¹ • legNear oS pr v B κ χ s₀ ψ W A p = _
  rw [legNear, hb, hu, smul_eq_mul]
  by_cases hW : a - c ∈ W
  swap
  · simp [indicator_of_notMem hW]
  beta_reduce
  rw [indicator_of_mem hW, indicator_of_mem hW]
  by_cases hT : polarPoint t a ∈ T
  swap
  · simp [image_eq_zero_of_notMem_tsupport fun h => hT (hκT h)]
  have hsrc := (extChartAt (𝓡 n) s₀).map_target (hL.param_mapsTo hW)
  have hdom : (((a - c), ‖d‖, ‖d‖⁻¹ • d) : PolarArgument n (SeamVector n)) ∈
      polarLegDomain W T := by
    refine ⟨polarPoint_mem (mem_univ _) (norm_nonneg _) ht c, hW, ?_⟩
    show seamInclusion (a - c) + ‖d‖ • (‖‖d‖⁻¹ • d‖⁻¹ • (‖d‖⁻¹ • d)) ∈ T
    rw [← hu] at hT
    simpa only [polarCentre, hb, p] using hT
  have heq := hL.polar_eq _ hdom hd
  rw [show seamInclusion (a - c) + ‖d‖ • (‖‖d‖⁻¹ • d‖⁻¹ • (‖d‖⁻¹ • d)) = polarPoint t a from by
    rw [← hu]; simp only [polarCentre, hb, p]] at heq
  have hval : seamPointForm F v (seamParameterPoint s₀ ψ (a - c))
      (fun i => mfderiv (𝓡 n) (𝓡 n) (seamParameterPoint s₀ ψ) (a - c)
        (EuclideanSpace.single i 1)) =
      (‖d‖ ^ n)⁻¹ * legWedge pr v (A (a - c, ‖d‖, ‖d‖⁻¹ • d))
        ((B s₀ (w, ψ (a - c))).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ E).prodMap (fderiv ℝ ψ (a - c)))) := by
    rw [(hL.mfderiv_seamParameterPoint hW).2]
    refine (seamPointForm_apply_coord v hsrc
      fun i => fderiv ℝ ψ (a - c) (EuclideanSpace.single i 1)).trans ?_
    dsimp only at heq
    rw [(extChartAt (𝓡 n) s₀).right_inv (hL.param_mapsTo hW), secondSlot_apply,
      hF hT _ (hL.param_mapsTo hW), wedgeForm_apply,
      legWedge_compContinuousLinearMap pr v, ← legWedge_smul, ← heq]
  rw [hval]
  ring

end QuantisationTheory.BVBFV

end
