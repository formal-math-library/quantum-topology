/-
The part of a seam integral away from the seam point at which a polar leg is singular.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PolarLegNear

/-!
# The part away from the singular seam point

With a cut-off that is one near the singular points, the rest of the seam integral in each chart of
the seam is smooth up to height zero.  Read in polar coordinates it is a polar family, which
vanishes on the face on horizontal vectors.

## Main definitions

* `QuantisationTheory.BVBFV.legFar`: the polar family.

## Main results

* `QuantisationTheory.BVBFV.IsPolarLeg.isPolarFamily_legFar`: it is a polar family.
* `QuantisationTheory.BVBFV.IsPolarLeg.polarIntegral_legFar`: its integral.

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
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s₀ : S}
  {ψ : SeamVector n → SeamVector n} {W : Set (SeamVector n)} {T : Set (PointVector n)}
  {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
  (oS : Manifold.Orientation (𝓡 n) S) (pr : E →L[ℝ] PointVector n) (v : Fin q → E)
  (B : S → X × SeamVector n → (E × SeamVector n) [⋀^Fin q]→L[ℝ] ℝ)
  (κ : PointVector n → ℝ) (χ : S → ℝ)
  (L : S → PointVector n × SeamVector n → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ)

/-- The part of the integrand away from the seam point, in the chart at `c`, for the point with
height `p.2` over `p.1.1`. -/
def legFarDensity (c : S) (p : (SeamVector n × X) × ℝ) : SeamVector n → ℝ :=
  (extChartAt (𝓡 n) c).target.indicator fun z => κ (polarPoint p.2 p.1.1) *
    ((1 - χ ((extChartAt (𝓡 n) c).symm z)) * (seamPointWeight oS c ((extChartAt (𝓡 n) c).symm z) *
      legWedge pr v (L c (polarPoint p.2 p.1.1, z)) (B c (p.1.2, z))))

/-- **The family away from the seam point.** -/
def legFar (c : S) (r : PolarArgument n (SeamVector n × X)) : ℝ :=
  r.2.1 ^ n * legFarDensity oS pr v B κ χ L c (r.1, (r.2.1 • (‖r.2.2‖⁻¹ • r.2.2)) 0)
    (horizontal (r.2.1 • (‖r.2.2‖⁻¹ • r.2.2)))

variable {oS pr v B κ χ L} (hL : IsPolarLeg s₀ ψ W T L A) {U : Set X}
  (hB : ∀ c, ContDiffOn ℝ ∞ (B c) (U ×ˢ (extChartAt (𝓡 n) c).target))
  (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hκT : tsupport κ ⊆ T)
  (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
  (hχ1 : ∀ u ∈ tsupport κ, ∀ᶠ s in 𝓝 (seamParameterPoint s₀ ψ (horizontal u)), χ s = 1)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- It is zero outside the support of the weight. -/
theorem legFarDensity_eq_zero {c : S} {p : (SeamVector n × X) × ℝ} {z : SeamVector n}
    (hz : z ∉ extChartAt (𝓡 n) c '' tsupport ((Manifold.chartPartition (𝓡 n) S).1 c)) :
    legFarDensity oS pr v B κ χ L c p z = 0 := by
  refine indicator_apply_eq_zero.2 fun ht => ?_
  have h : (Manifold.chartPartition (𝓡 n) S).1 c ((extChartAt (𝓡 n) c).symm z) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hy => hz ⟨_, hy, (extChartAt (𝓡 n) c).right_inv ht⟩
  rw [seamPointWeight, h, zero_mul, zero_mul, mul_zero, mul_zero]

include hL hB hκ hκT hχ hχ1 in
/-- **It is smooth up to height zero.** -/
theorem IsPolarLeg.contDiffOn_legFarDensity (c : S) :
    ContDiffOn ℝ ∞ (fun p : ((SeamVector n × X) × ℝ) × SeamVector n =>
      legFarDensity oS pr v B κ χ L c p.1 p.2) ((((univ : Set (SeamVector n)) ×ˢ U) ×ˢ Ici 0) ×ˢ
        univ) := by
  rintro p ⟨⟨⟨-, hw⟩, ht⟩, -⟩
  obtain ⟨hK, hKt⟩ := isCompact_weightSupport (n := n) (S := S) c
  set D := (((univ : Set (SeamVector n)) ×ˢ U) ×ˢ Ici (0 : ℝ)) ×ˢ (univ : Set (SeamVector n))
  by_cases hz : p.2 ∈ (extChartAt (𝓡 n) c).target
  swap
  · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      (indicator_of_notMem hz _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKt h)))] with r hr
    exact legFarDensity_eq_zero hr
  have hpt : ContDiff ℝ ∞ fun r : ((SeamVector n × X) × ℝ) × SeamVector n =>
      polarPoint r.1.2 r.1.1.1 :=
    ((contDiff_snd.comp contDiff_fst).smul contDiff_const).add (seamInclusion.contDiff.comp
      (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)))
  have htn : ∀ᶠ r : ((SeamVector n × X) × ℝ) × SeamVector n in 𝓝[D] p,
      r.2 ∈ (extChartAt (𝓡 n) c).target :=
    mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target c).mem_nhds hz))
  by_cases hu : polarPoint p.1.2 p.1.1.1 ∈ tsupport κ
  swap
  · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hpt.continuous.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport κ).isOpen_compl.mem_nhds hu)), htn] with r hr hr'
      rw [legFarDensity, indicator_of_mem hr', image_eq_zero_of_notMem_tsupport hr, zero_mul]
    · rw [legFarDensity, indicator_of_mem hz, image_eq_zero_of_notMem_tsupport hu, zero_mul]
  by_cases hsing : p.1.2 = 0 ∧
      (extChartAt (𝓡 n) c).symm p.2 = seamParameterPoint s₀ ψ p.1.1.1
  · have h1 := hχ1 _ hu
    rw [horizontal_polarPoint, ← hsing.2] at h1
    refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [htn, mem_nhdsWithin_of_mem_nhds ((continuous_snd.continuousAt).tendsto
        ((continuousAt_extChartAt_symm'' hz).preimage_mem_nhds h1))] with r hr hr'
      rw [legFarDensity, indicator_of_mem hr,
        show χ ((extChartAt (𝓡 n) c).symm r.2) = 1 from hr', sub_self, zero_mul, mul_zero]
    · rw [legFarDensity, indicator_of_mem hz, h1.self_of_nhds, sub_self, zero_mul, mul_zero]
  set O := D ∩ {r : ((SeamVector n × X) × ℝ) × SeamVector n |
    (polarPoint r.1.2 r.1.1.1, r.2) ∈ legRegularSet s₀ ψ T c}
  have hreg : O ∈ 𝓝[D] p := by
    refine inter_mem self_mem_nhdsWithin ?_
    have hT : ∀ᶠ r : ((SeamVector n × X) × ℝ) × SeamVector n in 𝓝[D] p,
        polarPoint r.1.2 r.1.1.1 ∈ T :=
      mem_nhdsWithin_of_mem_nhds (hpt.continuous.continuousAt.preimage_mem_nhds
        (hL.isOpen_points.mem_nhds (hκT hu)))
    have hne : ∀ᶠ r : ((SeamVector n × X) × ℝ) × SeamVector n in 𝓝[D] p,
        r.1.2 = 0 → (extChartAt (𝓡 n) c).symm r.2 ≠ seamParameterPoint s₀ ψ r.1.1.1 := by
      by_cases h0 : p.1.2 = 0
      · have hσ : ContinuousAt (fun r : ((SeamVector n × X) × ℝ) × SeamVector n =>
            seamParameterPoint s₀ ψ r.1.1.1) p :=
          ContinuousAt.comp (g := seamParameterPoint s₀ ψ) (hL.mfderiv_seamParameterPoint (by
            simpa using hL.horizontal_mem _ (hκT hu))).1.continuousAt (by fun_prop)
        have hs : ContinuousAt (fun r : ((SeamVector n × X) × ℝ) × SeamVector n =>
            (extChartAt (𝓡 n) c).symm r.2) p :=
          (continuousAt_extChartAt_symm'' hz).comp continuous_snd.continuousAt
        exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset ((hs.prodMk hσ).preimage_mem_nhds
          (isClosed_diagonal.isOpen_compl.mem_nhds fun h => hsing ⟨h0, h⟩))
            fun r hr _ h => hr h)
      · exact mem_nhdsWithin_of_mem_nhds ((continuous_snd.comp continuous_fst).continuousAt
          |>.eventually (isOpen_compl_singleton.mem_nhds h0)
          |>.mono fun r hr h => absurd h hr)
    filter_upwards [hT, hne, htn, self_mem_nhdsWithin] with r h1 h2 h3 h4
    exact ⟨h1, by simpa using h4.1.2, h3, by simpa using h2⟩
  have hBO : ContDiffOn ℝ ∞ (fun r : ((SeamVector n × X) × ℝ) × SeamVector n =>
      B c (r.1.1.2, r.2)) O :=
    (hB c).comp ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).prodMk
      contDiff_snd).contDiffOn fun r hr => ⟨hr.1.1.1.2, hr.2.2.2.1⟩
  have hwedge : ContDiffOn ℝ ∞ (fun r : ((SeamVector n × X) × ℝ) × SeamVector n =>
      legWedge pr v (L c (polarPoint r.1.2 r.1.1.1, r.2)) (B c (r.1.1.2, r.2))) O :=
    contDiffOn_legWedge pr v ((hL.smooth c).comp (hpt.prodMk contDiff_snd).contDiffOn
      fun r hr => hr.2) hBO
  have hχz : ContDiffOn ℝ ∞ (fun r : ((SeamVector n × X) × ℝ) × SeamVector n =>
      χ ((extChartAt (𝓡 n) c).symm r.2)) O :=
    ((hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).comp
      contDiff_snd.contDiffOn fun r hr => hr.2.2.2.1
  have hweight : ContDiffOn ℝ ∞ (fun r : ((SeamVector n × X) × ℝ) × SeamVector n =>
      seamPointWeight oS c ((extChartAt (𝓡 n) c).symm r.2)) O := fun r hr =>
    ((contDiffAt_seamPointWeight hr.2.2.2.1).comp r contDiffAt_snd).contDiffWithinAt
  refine ((((hκ.comp hpt).contDiffOn.mul (((contDiffOn_const
    (c := (1 : ℝ))).sub hχz).mul (hweight.mul hwedge)))
    p (mem_of_mem_nhdsWithin
      (⟨⟨⟨mem_univ _, hw⟩, ht⟩, mem_univ _⟩ : p ∈ D) hreg)).mono_of_mem_nhdsWithin
      hreg).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [htn] with r hr
    rw [legFarDensity, indicator_of_mem hr]
    rfl
  · rw [legFarDensity, indicator_of_mem hz]
    rfl

include hL hB hκ hκc hκT hχ hχ1 in
/-- **It is a polar family.** -/
theorem IsPolarLeg.isPolarFamily_legFar (c : S) :
    ∃ M : ℝ, IsPolarFamily (univ ×ˢ U) (fun _ => M)
      (legFar oS pr v B κ χ L c : PolarArgument n (SeamVector n × X) → ℝ) := by
  obtain ⟨hK, hKt⟩ := isCompact_weightSupport (n := n) (S := S) c
  obtain ⟨M₁, hM₁⟩ := hκc.isCompact.isBounded.exists_norm_le
  obtain ⟨M₂, hM₂⟩ := hK.isBounded.exists_norm_le
  refine ⟨M₁ + M₂, ?_, continuousOn_const, fun p hp hlt => ?_⟩
  · set D := polarFamilyDomain n ((univ : Set (SeamVector n)) ×ˢ U)
    have hθ : ∀ r ∈ D, r.2.2 ≠ 0 := fun r hr => hr.2.2.1
    have hρ : ContDiff ℝ ∞ fun r : PolarArgument n (SeamVector n × X) => r.2.1 :=
      contDiff_fst.comp contDiff_snd
    have hd : ContDiffOn ℝ ∞ (fun r : PolarArgument n (SeamVector n × X) =>
        r.2.1 • (‖r.2.2‖⁻¹ • r.2.2)) D :=
      hρ.contDiffOn.smul ((((contDiff_snd.comp contDiff_snd).contDiffOn.norm ℝ hθ).inv
        fun r hr => norm_ne_zero_iff.2 (hθ r hr)).smul (contDiff_snd.comp contDiff_snd).contDiffOn)
    refine (hρ.pow n).contDiffOn.mul ((hL.contDiffOn_legFarDensity hB hκ hκT hχ hχ1 c).comp
      ((contDiff_fst.contDiffOn.prodMk ((EuclideanSpace.proj (0 : Fin (n + 1)) :
        PointVector n →L[ℝ] ℝ).contDiff.comp_contDiffOn hd)).prodMk
          (horizontal.contDiff.comp_contDiffOn hd)) fun r hr => ⟨⟨hr.1, ?_⟩, mem_univ _⟩)
    show 0 ≤ (r.2.1 • (‖r.2.2‖⁻¹ • r.2.2)) 0
    simpa using mul_nonneg hr.2.1 (mul_nonneg (inv_nonneg.2 (norm_nonneg r.2.2)) hr.2.2.2)
  · set d := p.2.1 • (‖p.2.2‖⁻¹ • p.2.2) with hd
    by_contra h
    have h' : legFarDensity oS pr v B κ χ L c (p.1, d 0) (horizontal d) ≠ 0 :=
      fun h0 => h (by rw [legFar, ← hd, h0, mul_zero])
    obtain ⟨hz, hne⟩ := indicator_apply_ne_zero.1 h'
    have hκ0 := hM₁ _ (subset_tsupport κ (left_ne_zero_of_mul hne))
    have hzK := hM₂ _ (by_contra fun hzK => h' (legFarDensity_eq_zero hzK))
    have hn : ‖d‖ = p.2.1 := by
      rw [hd, norm_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hp.2.2.1), mul_one, Real.norm_of_nonneg hp.2.1]
    have hd' : d = d 0 • normalVector + seamInclusion (horizontal d) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have ht : ‖d 0 • (normalVector : PointVector n)‖ ≤ M₁ := by
      refine le_trans ?_ hκ0
      rw [norm_smul, show ‖(normalVector : PointVector n)‖ = 1 by simp [normalVector], mul_one,
        Real.norm_eq_abs]
      simpa using abs_apply_zero_le (polarPoint (d 0) p.1.1)
    have : ‖d‖ ≤ M₁ + M₂ := by
      rw [hd']
      refine (norm_add_le _ _).trans (add_le_add ht ?_)
      rwa [norm_seamInclusion]
    exact absurd hlt (not_lt.2 (hn ▸ this))

variable (hv : ∀ i, pr (v i) 0 = 0)

include hL hκT hχ1 hv in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- It vanishes at height zero on horizontal vectors. -/
theorem IsPolarLeg.legFarDensity_eq_zero_of_height (c : S) (a : SeamVector n) (w : X)
    (z : SeamVector n) : legFarDensity oS pr v B κ χ L c ((a, w), 0) z = 0 := by
  refine indicator_apply_eq_zero.2 fun hz => ?_
  by_cases hu : polarPoint 0 a ∈ tsupport κ
  swap
  · rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]
  by_cases hs : (extChartAt (𝓡 n) c).symm z = seamParameterPoint s₀ ψ a
  · have h1 := (hχ1 _ hu).self_of_nhds
    rw [horizontal_polarPoint, ← hs] at h1
    rw [h1, sub_self, zero_mul, mul_zero]
  · rw [legWedge_eq_zero hv (hL.tangential c (polarPoint 0 a, z)
      ⟨hκT hu, by simp, hz, fun _ => by simpa using hs⟩ (by simp))]
    simp

include hL hκT hχ1 hv in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- It vanishes on the face and at radius zero on horizontal vectors. -/
theorem IsPolarLeg.legFar_eq_zero (c : S) {p : PolarArgument n (SeamVector n × X)}
    (h0 : p.2.1 = 0 ∨ p.2.2 0 = 0) : legFar oS pr v B κ χ L c p = 0 := by
  rw [legFar, show (p.2.1 • (‖p.2.2‖⁻¹ • p.2.2)) 0 = 0 by rcases h0 with h | h <;> simp [h],
    hL.legFarDensity_eq_zero_of_height hκT hχ1 hv c p.1.1 p.1.2, mul_zero]

variable {F : S → List (HomForm (E × SeamVector n))}

include hκT in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- **Its integral** is the rest of the seam integral in the chart at `c`. -/
theorem IsPolarLeg.polarIntegral_legFar (c : S) (a : SeamVector n) (w : X) {t : ℝ} (ht : 0 < t)
    (hF : polarPoint t a ∈ T → ∀ z ∈ (extChartAt (𝓡 n) c).target,
      seamReading q F c z = wedgeForm (q + n)
        [(⟨n, (L c (polarPoint t a, z)).compContinuousLinearMap
            (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))⟩ :
          HomForm (E × SeamVector n)), ⟨q, B c (w, z)⟩]) :
    polarIntegral n (legFar oS pr v B κ χ L c) ((a, w), fun _ => t) =
      κ (polarPoint t a) * ∫ z, (1 - χ ((extChartAt (𝓡 n) c).symm z)) *
        seamDensity oS q F c z v := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  set d := polarPoint t z
  have hd := norm_polarPoint_pos ht z
  have hρθ : ‖d‖ • (‖‖d‖⁻¹ • d‖⁻¹ • (‖d‖⁻¹ • d)) = d := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne', inv_one, one_smul, smul_smul,
      mul_inv_cancel₀ hd.ne', one_smul]
  show (‖d‖ ^ n)⁻¹ • legFar oS pr v B κ χ L c ((a, w), ‖d‖, ‖d‖⁻¹ • d) = _
  simp only [legFar, hρθ, polarPoint_zero, horizontal_polarPoint, d, smul_eq_mul, legFarDensity,
    seamDensity]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hd.ne'), one_mul]
  by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
  swap
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]
    simp
  rw [indicator_of_mem hz, indicator_of_mem hz]
  by_cases hu : polarPoint t a ∈ T
  swap
  · simp [image_eq_zero_of_notMem_tsupport fun h => hu (hκT h)]
  rw [ContinuousAlternatingMap.smul_apply, secondSlot_apply, hF hu z hz, wedgeForm_apply]
  rfl

end QuantisationTheory.BVBFV

end
