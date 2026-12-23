/-
Integrals of forms that are singular where two points of a manifold meet.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.PairBound
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.Manifold.Integral.Fubini
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Integrals of singular forms

A form of degree `q` smooth on the blown-up two-point space of a manifold `M` of dimension `n + 1`
is bounded near the diagonal by a multiple of `|x - x'| ^ (-q)`.  For `q ≤ n` its pull-backs to
`M × Y` and `Y × M` by a smooth map `Y → M` are therefore integrable, and the integral of a product
with such a pull-back is the limit of the integrals with the forms cut off near the diagonal.

## Main results

* `Supplements.exists_norm_formInChartB_le`: the bound near the diagonal.
* `Supplements.tendsto_integral_wedgeForms_pullback`: convergence for a map to pairs of points
  along which the inverse power of their distance is locally integrable.
* `Supplements.tendsto_integral_prodMap_id`, `Supplements.tendsto_integral_prodMap_id_right`:
  convergence over `M × Y` and `Y × M`.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

section Power

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- An inverse power of the norm of order less than the dimension is integrable on balls. -/
theorem integrableOn_inv_norm_pow {k : ℕ} (hk : k < finrank ℝ V) (μ : Measure V)
    [μ.IsAddHaarMeasure] (r : ℝ) : IntegrableOn (fun v : V => (‖v‖ ^ k)⁻¹) (ball 0 r) μ := by
  have : Nontrivial V := finrank_pos_iff.1 (k.zero_le.trans_lt hk)
  rw [integrableOn_fun_norm_addHaar μ (f := fun y : ℝ => (y ^ k)⁻¹)]
  refine ((continuous_pow (finrank ℝ V - 1 - k)).integrableOn_Icc (a := 0) (b := r)
    |>.mono_set Ioo_subset_Icc_self).congr_fun (fun y hy => ?_) measurableSet_Ioo
  exact pow_sub₀ y hy.1.ne' (by omega)

/-- An inverse power of the distance to a point that depends on further coordinates is integrable in
all coordinates together. -/
theorem integrableOn_inv_norm_sub_pow {k : ℕ} (hk : k < finrank ℝ V) (μ : Measure (V × W))
    [μ.IsAddHaarMeasure] {h : W → V} {s : Set V} (hs : IsCompact s) {t : Set W} (ht : IsCompact t)
    (hh : ContinuousOn h t) :
    IntegrableOn (fun z : V × W => (‖h z.2 - z.1‖ ^ k)⁻¹) (s ×ˢ t) μ := by
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn (f := fun a => a) continuousOn_id
  obtain ⟨B, hB⟩ := ht.exists_bound_of_continuousOn hh
  let ν : Measure V := Measure.addHaar
  let ρ : Measure W := Measure.addHaar
  rw [Measure.isAddLeftInvariant_eq_smul μ (ν.prod ρ), IntegrableOn, Measure.restrict_smul]
  refine Integrable.smul_measure_nnreal ?_
  let φ : V → ℝ≥0∞ := (ball 0 (A + B + 1)).indicator fun v => ‖(‖v‖ ^ k)⁻¹‖ₑ
  have hφ : ∫⁻ v, φ v ∂ν < ⊤ := by
    rw [lintegral_indicator measurableSet_ball]
    exact (integrableOn_inv_norm_pow hk ν (A + B + 1)).2
  have hm : AEStronglyMeasurable (fun z : V × W => (‖h z.2 - z.1‖ ^ k)⁻¹)
      ((ν.prod ρ).restrict (s ×ˢ t)) := by
    have hc : ContinuousOn (fun z : V × W => h z.2 - z.1) (s ×ˢ t) :=
      (hh.comp continuousOn_snd fun z hz => hz.2).sub continuousOn_fst
    have := hc.aestronglyMeasurable (μ := ν.prod ρ) (hs.measurableSet.prod ht.measurableSet)
    exact ((this.norm.aemeasurable.pow_const k).inv).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, ← Measure.prod_restrict] at *
  rw [lintegral_prod_symm _ (by simpa using hm.enorm)]
  calc ∫⁻ w in t, ∫⁻ v in s, ‖(‖h w - v‖ ^ k)⁻¹‖ₑ ∂ν ∂ρ
      ≤ ∫⁻ w in t, ∫⁻ v, φ v ∂ν ∂ρ := by
        refine setLIntegral_mono_ae' ht.measurableSet (Eventually.of_forall fun w hw => ?_)
        rw [← lintegral_sub_left_eq_self φ (h w)]
        refine (setLIntegral_congr_fun hs.measurableSet fun v hv => ?_).trans_le
          (setLIntegral_le_lintegral s _)
        have hb : h w - v ∈ ball 0 (A + B + 1) := mem_ball_zero_iff.2 (by
          linarith [norm_sub_le (h w) v, hA v hv, hB w hw])
        exact (indicator_of_mem hb fun v => ‖(‖v‖ ^ k)⁻¹‖ₑ).symm
    _ = (∫⁻ v, φ v ∂ν) * ρ t := by rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top hφ ht.measure_lt_top

/-- A set that has at most one point over every point of the second factor is a null set. -/
theorem measure_eq_zero_of_subsingleton [Nontrivial V] (μ : Measure (V × W)) [μ.IsAddHaarMeasure]
    {D : Set (V × W)} (hD : MeasurableSet D)
    (h : ∀ w, ((fun v => (v, w)) ⁻¹' D).Subsingleton) : μ D = 0 := by
  rw [Measure.isAddLeftInvariant_eq_smul μ ((Measure.addHaar : Measure V).prod Measure.addHaar),
    Measure.smul_apply, Measure.prod_apply_symm hD]
  simp [fun w => (h w).measure_zero (Measure.addHaar : Measure V)]

end Power

section Singularity

variable {n q : ℕ} {P : PolarisedManifold n}

/-- Every motion of two points that is not longer than their distance has a bounded lift to the
coordinates of nearby pairs. -/
theorem exists_nearbyPair_lift (B : ℝ) : ∃ C : ℝ, ∀ a b : EuclideanSpace ℝ (Fin (n + 1)),
    a ≠ b → ‖b - a‖ ≤ B → ∀ v, ‖v‖ ≤ ‖b - a‖ →
      ∃ u : NearbyPair n, ‖u‖ ≤ C ∧ fderiv ℝ nearbyPairMap (pairCoordinates a b) u = v := by
  obtain ⟨K, hK, hKle⟩ := exists_norm_le_coordinateNorm (n := n)
  refine ⟨max (‖horizontalProj n‖ * B) (2 * K), fun a b hab hB v hv => ?_⟩
  set D := coordinateNorm (b - a) with hDdef
  set T := max (a 0) D with hTdef
  have hD : 0 < D := coordinateNorm_pos (sub_ne_zero.2 hab.symm)
  have hT : 0 < T := lt_max_of_lt_right hD
  have hvD : ‖v‖ ≤ K * D := hv.trans (hKle _)
  have h1 : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have h2 : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine ⟨(horizontalProj n v.1, 0, (v.1 0 / T) • EuclideanSpace.single 0 1, 0,
    D⁻¹ • (v.2 - v.1)), ?_, ?_⟩
  · have hC : 0 ≤ max (‖horizontalProj n‖ * B) (2 * K) := le_max_of_le_right (by positivity)
    simp only [Prod.norm_def, norm_zero, max_le_iff]
    refine ⟨le_max_of_le_left (((horizontalProj n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h1.trans (hv.trans hB)) (norm_nonneg _))), hC,
      le_max_of_le_right ?_, hC, le_max_of_le_right ?_⟩
    · rw [norm_smul, PiLp.norm_single, norm_one, mul_one, norm_div, Real.norm_of_nonneg hT.le,
        div_le_iff₀ hT]
      calc ‖v.1 0‖ ≤ K * D := (PiLp.norm_apply_le v.1 0).trans (h1.trans hvD)
        _ ≤ K * T := mul_le_mul_of_nonneg_left (le_max_right _ _) hK0
        _ ≤ 2 * K * T := by nlinarith [mul_nonneg hK0 hT.le]
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hD.le, inv_mul_le_iff₀ hD]
      linarith [norm_sub_le v.2 v.1]
  · rw [fderiv_nearbyPairMap]
    have e1 : horizontalLift n (horizontalProj n v.1) +
        T • ((v.1 0 / T) • EuclideanSpace.single 0 (1 : ℝ)) = v.1 := by
      rw [smul_smul, mul_div_cancel₀ _ hT.ne', horizontalLift_add_vertical]
    refine Prod.ext ?_ ?_
    · simpa [pairCoordinates] using e1
    · simp only [pairCoordinates, zero_smul, smul_add, zero_add, ← hDdef, ← hTdef]
      rw [← add_assoc, e1, smul_smul, smul_smul, mul_div_cancel₀ _ hT.ne',
        mul_inv_cancel₀ hD.ne', one_smul, add_sub_cancel]

/-- **The singularity on the diagonal.**  A form smooth on the two-point space is bounded near the
diagonal by the inverse power of the distance given by its degree. -/
theorem exists_norm_formInChartB_le {η : P.PairForm q} (hη : IsSmoothOnTwoPoints P η) (x₀ : P.M)
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡∂ (n + 1)) x₀).target) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b →
      ‖Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η (a, b)‖ ≤
        R * (‖b - a‖ ^ q)⁻¹ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun a => a) continuousOn_id
  obtain ⟨C, hC⟩ := exists_nearbyPair_lift (n := n) (2 * B)
  obtain ⟨R, hR, hbound⟩ := exists_nearbyPair_lift_bound hη x₀ hK hKt C
  refine ⟨R, hR, fun a ha b hb hab => ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
    fun v => ?_⟩
  have hd : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  set F := Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η (a, b)
  by_cases hv : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hv
    rw [F.map_coord_zero i hi, norm_zero]
    positivity
  push Not at hv
  have hw := hbound a ha b hb hab (fun i => (‖b - a‖ * ‖v i‖⁻¹) • v i) fun i =>
    hC a b hab (by linarith [norm_sub_le b a, hB a ha, hB b hb]) _ (by
      rw [norm_smul, norm_mul, norm_norm, norm_inv, norm_norm, mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv i)), mul_one])
  have hp : 0 < ∏ i, ‖v i‖ := Finset.prod_pos fun i _ => norm_pos_iff.2 (hv i)
  rw [F.map_smul_univ, smul_eq_mul, abs_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib, abs_of_pos (by positivity),
    ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ hp, ← le_div_iff₀' (by positivity)] at hw
  exact hw.trans_eq (by rw [div_eq_mul_inv]; ring)

end Singularity

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {n q : ℕ} {P : PolarisedManifold n} {f : X → P.M × P.M}

/-- The coordinates at `x₀` of the second of the two points `f x` less those of the first. -/
def chartDifference (f : X → P.M × P.M) (x₀ : P.M) (x : X) : EuclideanSpace ℝ (Fin (n + 1)) :=
  extChartAt (𝓡∂ (n + 1)) x₀ (f x).2 - extChartAt (𝓡∂ (n + 1)) x₀ (f x).1

variable [IsManifold J ∞ X]

/-- Near a point sent to the diagonal the pull-back of a form smooth on the two-point space is
bounded by the inverse power of the distance of the two points. -/
theorem exists_eventually_norm_pullback_le {η : P.PairForm q} (hη : IsSmoothOnTwoPoints P η)
    (hf : ContMDiff J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ f) (c : X) {z₀ : E}
    (hz₀ : z₀ ∈ (extChartAt J c).target) {x₀ : P.M}
    (hd : (f ((extChartAt J c).symm z₀)).1 = (f ((extChartAt J c).symm z₀)).2)
    (hx₀ : (f ((extChartAt J c).symm z₀)).1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[(extChartAt J c).target] z₀,
      (f ((extChartAt J c).symm z)).1 ≠ (f ((extChartAt J c).symm z)).2 →
        ‖Manifold.formInChartB J c
            (Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f η) z‖ ≤
          C * (‖chartDifference f x₀ ((extChartAt J c).symm z)‖ ^ q)⁻¹ := by
  set I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  set g := f ∘ (extChartAt J c).symm
  set b := (g z₀).1 with hb
  -- both points stay in a compact neighbourhood of the common point in the chart
  obtain ⟨N, ⟨hN, hNc⟩, hNs⟩ := (compact_basis_nhds b).mem_iff.1
    ((isOpen_extChartAt_source (I := 𝓡∂ (n + 1)) x₀).mem_nhds hx₀)
  obtain ⟨R, hR, hle⟩ := exists_norm_formInChartB_le hη x₀ (K := φ '' N)
    (hNc.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hNs))
    (image_subset_iff.2 fun x hx => φ.map_source (hNs hx))
  have hg : ContinuousOn g (extChartAt J c).target :=
    hf.continuous.comp_continuousOn (continuousOn_extChartAt_symm c)
  have h1 : ∀ᶠ z in 𝓝[(extChartAt J c).target] z₀, (g z).1 ∈ N :=
    ((continuous_fst.comp_continuousOn hg) z₀ hz₀).eventually hN
  have h2 : ∀ᶠ z in 𝓝[(extChartAt J c).target] z₀, (g z).2 ∈ N :=
    ((continuous_snd.comp_continuousOn hg) z₀ hz₀).eventually
      (show N ∈ 𝓝 (g z₀).2 by rw [← show b = (g z₀).2 from hd]; exact hN)
  have hsrc : ∀ z, (g z).1 ∈ N → (g z).2 ∈ N → g z ∈ (extChartAt I (x₀, x₀)).source := by
    intro z h1 h2
    rw [extChartAt_prod]
    exact ⟨hNs h1, hNs h2⟩
  -- the derivative is bounded
  set L := fderivWithin ℝ (extChartAt I (x₀, x₀) ∘ f ∘ (extChartAt J c).symm) (range J)
  have h3 : ∀ᶠ z in 𝓝[(extChartAt J c).target] z₀, ‖L z‖ ≤ ‖L z₀‖ + 1 := by
    have e1 := (extChartAt J c).map_target hz₀
    have e2 := hsrc z₀ (h1.self_of_nhdsWithin hz₀) (h2.self_of_nhdsWithin hz₀)
    rw [extChartAt_source] at e1 e2
    have hG := ((contMDiffAt_iff_of_mem_source (I := J) (I' := I) e1 e2).1 (hf _)).2
    rw [(extChartAt J c).right_inv hz₀] at hG
    have hL : ContDiffWithinAt ℝ ∞ L (range J) z₀ :=
      hG.fderivWithin_right J.uniqueDiffOn (by simp) (extChartAt_target_subset_range c hz₀)
    exact (hL.continuousWithinAt.mono (extChartAt_target_subset_range c)).norm.tendsto
      |>.eventually_le_const (lt_add_one _)
  refine ⟨R * (‖L z₀‖ + 1) ^ q, ?_⟩
  filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with z h1 h2 h3 hz hne
  rw [formInChartB_pullback_apply_eq hz (hsrc z h1 h2) (hf.mdifferentiableAt (by simp)) η]
  have hb := hle _ (mem_image_of_mem φ h1) _ (mem_image_of_mem φ h2) fun h =>
    hne (φ.injOn (hNs h1) (hNs h2) h)
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fintype.card_fin]
  calc _ ≤ R * (‖chartDifference f x₀ ((extChartAt J c).symm z)‖ ^ q)⁻¹ * (‖L z₀‖ + 1) ^ q :=
        mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) h3 q) (by positivity) (by positivity)
    _ = _ := by ring

variable [MeasurableSpace E] [BorelSpace E] {p r : ℕ}

/-- **Local integrability.**  A product of smooth forms and of the pull-back of a form smooth on the
two-point space has locally integrable coefficients if the inverse power of the distance of the two
points is locally integrable. -/
theorem locallyIntegrableOn_wedgeForms_pullback {η : P.PairForm q} (hη : IsSmoothOnTwoPoints P η)
    (hf : ContMDiff J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ f)
    {α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm J α)
    {β : (x : X) → TangentSpace J x [⋀^Fin r]→L[ℝ] ℝ} (hβ : Manifold.IsSmoothForm J β)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (c : X)
    (hnull : μ {z ∈ (extChartAt J c).target |
      (f ((extChartAt J c).symm z)).1 = (f ((extChartAt J c).symm z)).2} = 0)
    (hsing : ∀ z₀ ∈ (extChartAt J c).target,
      (f ((extChartAt J c).symm z₀)).1 = (f ((extChartAt J c).symm z₀)).2 →
      ∃ x₀ : P.M, (f ((extChartAt J c).symm z₀)).1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧
        IntegrableAtFilter (fun z => (‖chartDifference f x₀ ((extChartAt J c).symm z)‖ ^ q)⁻¹)
          (𝓝[(extChartAt J c).target] z₀) μ) (v : Fin (p + (q + r)) → E) :
    LocallyIntegrableOn (fun z => Manifold.formInChartB J c (Manifold.wedgeForms α
      (Manifold.wedgeForms (Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f η) β)) z v)
      (extChartAt J c).target μ := by
  set T := (extChartAt J c).target
  set g := f ∘ (extChartAt J c).symm
  set A := Manifold.formInChartB J c α
  set B := Manifold.formInChartB J c β
  set Φ := Manifold.formInChartB J c (Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f η)
  simp only [Manifold.WedgeAlgebra.formInChartB_wedgeForms]
  set F : E → ℝ := fun z => Manifold.wedgeAt (A z) (Manifold.wedgeAt (Φ z) (B z)) v
  -- off the diagonal the coefficient is continuous
  set S := {z ∈ T | (g z).1 ≠ (g z).2}
  have hg : ContinuousOn g T := hf.continuous.comp_continuousOn (continuousOn_extChartAt_symm c)
  obtain ⟨U, hU, hUS⟩ := continuousOn_iff'.1 hg {x | x.1 ≠ x.2}
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hSU : S = T ∩ U := by
    rw [inter_comm, ← hUS, inter_comm]
    rfl
  have hS : MeasurableSet S := by
    rw [hSU]
    exact (Manifold.measurableSet_extChartAt_target J c).inter hU.measurableSet
  obtain ⟨L, hL⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt
    (E := E) (A := ℝ) (p := p) (q := q + r)
  obtain ⟨L', hL'⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt
    (E := E) (A := ℝ) (p := q) (q := r)
  have hF : ContinuousOn F S := by
    have hΦ : ContinuousOn Φ S := fun z hz =>
      (Manifold.contDiffWithinAt_formInChart c hz.1
        (Manifold.contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun x => hf x)
          (hη.contDiffWithinAt _ hz.2))).continuousWithinAt.mono fun w hw =>
            extChartAt_target_subset_range c hw.1
    have hA : ContinuousOn A S := (hα c).continuousOn.mono inter_subset_left
    have hB : ContinuousOn B S := (hβ c).continuousOn.mono inter_subset_left
    have := (L.continuous.comp_continuousOn hA).clm_apply
      ((L'.continuous.comp_continuousOn hΦ).clm_apply hB)
    refine (((ContinuousAlternatingMap.apply ℝ E ℝ v).continuous).comp_continuousOn this).congr
      fun z _ => ?_
    simp only [F, ← hL, ← hL']
    rfl
  intro z₀ hz₀
  by_cases hd : (g z₀).1 = (g z₀).2
  · -- near the diagonal it is bounded by the inverse power of the distance
    obtain ⟨x₀, hx₀, t, ht, hint⟩ := hsing z₀ hz₀ hd
    obtain ⟨C, hC⟩ := exists_eventually_norm_pullback_le hη hf c hz₀ hd hx₀
    have hA : ∀ᶠ z in 𝓝[T] z₀, ‖A z‖ ≤ ‖A z₀‖ + 1 :=
      ((hα c).continuousOn z₀ hz₀).norm.tendsto.eventually_le_const (lt_add_one _)
    have hB : ∀ᶠ z in 𝓝[T] z₀, ‖B z‖ ≤ ‖B z₀‖ + 1 :=
      ((hβ c).continuousOn z₀ hz₀).norm.tendsto.eventually_le_const (lt_add_one _)
    obtain ⟨u, hu, hzu, hut⟩ :=
      mem_nhdsWithin.1 ((eventually_mem_set.2 ht).and (hC.and (hA.and hB)))
    have hw : MeasurableSet (u ∩ T) :=
      hu.measurableSet.inter (Manifold.measurableSet_extChartAt_target J c)
    have hae : ∀ᵐ z ∂μ, z ∈ u ∩ T → z ∈ S := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz hzw
      exact ⟨hzw.2, fun h => hz ⟨hzw.2, h⟩⟩
    refine ⟨u ∩ T, inter_comm T u ▸ inter_mem_nhdsWithin T (hu.mem_nhds hzu), ?_⟩
    refine ((hint.mono_set fun z hz => (hut hz).1).const_mul
      (‖L‖ * (‖A z₀‖ + 1) * (‖L'‖ * C * (‖B z₀‖ + 1)) * ∏ i, ‖v i‖)).mono'
      ((hF.aestronglyMeasurable hS).mono_measure (Measure.restrict_mono_ae hae)) ?_
    rw [ae_restrict_iff' hw]
    filter_upwards [hae] with z hz hzw
    obtain ⟨-, h1, h2, h3⟩ := hut hzw
    have h4 := h1 (hz hzw).2
    calc ‖F z‖ ≤ ‖L (A z) (L' (Φ z) (B z))‖ * ∏ i, ‖v i‖ := by
          simp only [hL, hL']
          exact ContinuousAlternatingMap.le_opNorm _ v
      _ ≤ ‖L‖ * ‖A z‖ * (‖L'‖ * ‖Φ z‖ * ‖B z‖) * ∏ i, ‖v i‖ := by
          gcongr
          exact (L.le_opNorm₂ _ _).trans (by gcongr; exact L'.le_opNorm₂ _ _)
      _ ≤ ‖L‖ * (‖A z₀‖ + 1) * (‖L'‖ *
            (C * (‖chartDifference f x₀ ((extChartAt J c).symm z)‖ ^ q)⁻¹) * (‖B z₀‖ + 1)) *
              ∏ i, ‖v i‖ := by
          gcongr
          exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans h4)
      _ = _ := by ring
  · have hmem : S ∈ 𝓝[T] z₀ := by
      rw [hSU]
      exact inter_mem_nhdsWithin T (hU.mem_nhds (hSU ▸ (⟨hz₀, hd⟩ : z₀ ∈ S) : z₀ ∈ T ∩ U).2)
    exact (hF.locallyIntegrableOn hS z₀ ⟨hz₀, hd⟩).filter_mono (nhdsWithin_le_iff.2 hmem)

variable [FiniteDimensional ℝ E] [T2Space X] [CompactSpace X] {ι : Type*} {l : Filter ι}
  [l.IsCountablyGenerated]

/-- **Dominated convergence** for a form with locally integrable coefficients. -/
theorem tendsto_integral_fun_smul (o : Manifold.Orientation J X)
    {α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] ℝ}
    (hα : ∀ (c : X) (v : Fin p → E), LocallyIntegrableOn
      (fun z => Manifold.formInChartB J c α z v) (extChartAt J c).target (finBasis ℝ E).addHaar)
    {χ : ι → X → ℝ} (hχ : ∀ i, Continuous (χ i)) (hle : ∀ i x, |χ i x| ≤ 1)
    (hlim : ∀ c : X, ∀ᵐ z ∂(finBasis ℝ E).addHaar.restrict (extChartAt J c).target,
      Tendsto (fun i => χ i ((extChartAt J c).symm z)) l (𝓝 1)) :
    Tendsto (fun i => Manifold.integral J o fun x => χ i x • α x) l
      (𝓝 (Manifold.integral J o α)) := by
  by_cases h : p = finrank ℝ E
  swap
  · simp only [Manifold.integral, dif_neg h]
    exact tendsto_const_nhds
  subst h
  simp only [Manifold.integral_eq_sum_chartTerm]
  refine tendsto_finsetSum _ fun c _ => ?_
  set T := (extChartAt J c).target
  set ρ := (Manifold.chartPartition J X).1 c
  set w : E → ℝ := fun z => ρ ((extChartAt J c).symm z) *
    Manifold.frameSign (o.toFun ((extChartAt J c).symm z))
      (Manifold.chartFrame J c ((extChartAt J c).symm z)) with hw
  have hT : MeasurableSet T := Manifold.measurableSet_extChartAt_target J c
  have hsymm : ContinuousOn (extChartAt J c).symm T := continuousOn_extChartAt_symm c
  have hwc : ContinuousOn w T := by
    refine (ρ.2.continuous.comp_continuousOn hsymm).mul fun z hz => ?_
    have := Manifold.frameSign_chartFrame_eventuallyEq J o ((extChartAt J c).map_target hz)
    exact continuousWithinAt_const.congr_of_eventuallyEq ((hsymm z hz).eventually this) rfl
  -- the weight is carried by a compact part of the chart
  have hsrc : tsupport ρ ⊆ (extChartAt J c).source := Manifold.chartPartition_isSubordinate J c
  have hK : IsCompact (extChartAt J c '' tsupport ρ) :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn ((continuousOn_extChartAt c).mono hsrc)
  have hKT : extChartAt J c '' tsupport ρ ⊆ T :=
    image_subset_iff.2 fun x hx => (extChartAt J c).map_source (hsrc hx)
  have hint : IntegrableOn (fun z => w z • α ((extChartAt J c).symm z)
      (Manifold.chartFrame J c ((extChartAt J c).symm z))) T (finBasis ℝ E).addHaar := by
    refine IntegrableOn.of_forall_sdiff_eq_zero (((hα c (finBasis ℝ E)).integrableOn_compact_subset
      hKT hK).continuousOn_smul (hwc.mono hKT) hK) hT fun z hz => ?_
    have : ρ ((extChartAt J c).symm z) = 0 := by
      by_contra hne
      exact hz.2 ⟨_, subset_tsupport _ hne, (extChartAt J c).right_inv hz.1⟩
    simp only [hw, this, zero_mul, zero_smul]
  have hsplit : ∀ i, (fun z => w z • (χ i ((extChartAt J c).symm z) • α ((extChartAt J c).symm z))
      (Manifold.chartFrame J c ((extChartAt J c).symm z))) = fun z =>
        χ i ((extChartAt J c).symm z) • w z • α ((extChartAt J c).symm z)
          (Manifold.chartFrame J c ((extChartAt J c).symm z)) :=
    fun i => funext fun z => smul_comm _ _ _
  refine (tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun i =>
    ((hχ i).comp_continuousOn hsymm).aestronglyMeasurable hT |>.smul hint.1)
    (Eventually.of_forall fun i => Eventually.of_forall fun z => ?_) hint.norm ?_).congr fun i =>
      congrArg (fun g => ∫ z in T, g z ∂(finBasis ℝ E).addHaar) (hsplit i).symm
  · rw [Pi.smul_apply', norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hle i _)
  · filter_upwards [hlim c] with z hz
    have h1 := hz.smul_const (w z • α ((extChartAt J c).symm z)
      (Manifold.chartFrame J c ((extChartAt J c).symm z)))
    rwa [one_smul] at h1

/-- **Convergence of singular integrals.**  A form smooth on the two-point space is pulled back by a
map to pairs of points along which the inverse power of their distance is locally integrable.  The
integral of a product with it is the limit of those with the forms cut off near the diagonal. -/
theorem tendsto_integral_wedgeForms_pullback {η : P.PairForm q} (hη : IsSmoothOnTwoPoints P η)
    (hf : ContMDiff J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ f) (o : Manifold.Orientation J X)
    {α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm J α)
    {β : (x : X) → TangentSpace J x [⋀^Fin r]→L[ℝ] ℝ} (hβ : Manifold.IsSmoothForm J β)
    (hnull : ∀ c : X, (finBasis ℝ E).addHaar {z ∈ (extChartAt J c).target |
      (f ((extChartAt J c).symm z)).1 = (f ((extChartAt J c).symm z)).2} = 0)
    (hsing : ∀ c : X, ∀ z₀ ∈ (extChartAt J c).target,
      (f ((extChartAt J c).symm z₀)).1 = (f ((extChartAt J c).symm z₀)).2 →
      ∃ x₀ : P.M, (f ((extChartAt J c).symm z₀)).1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧
        IntegrableAtFilter (fun z => (‖chartDifference f x₀ ((extChartAt J c).symm z)‖ ^ q)⁻¹)
          (𝓝[(extChartAt J c).target] z₀) (finBasis ℝ E).addHaar)
    {χ : ι → P.M × P.M → ℝ} (hχ : ∀ i, Continuous (χ i)) (hle : ∀ i z, |χ i z| ≤ 1)
    (hlim : ∀ z, z.1 ≠ z.2 → Tendsto (fun i => χ i z) l (𝓝 1)) :
    Tendsto (fun i => Manifold.integral J o (Manifold.wedgeForms α (Manifold.wedgeForms
        (Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f fun z => χ i z • η z) β))) l
      (𝓝 (Manifold.integral J o (Manifold.wedgeForms α (Manifold.wedgeForms
        (Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f η) β)))) := by
  refine (tendsto_integral_fun_smul o (fun c => locallyIntegrableOn_wedgeForms_pullback hη hf hα hβ
    _ c (hnull c) (hsing c)) (fun i => (hχ i).comp hf.continuous) (fun i x => hle i (f x))
    fun c => ?_).congr fun i => congrArg _ (funext fun x => ?_)
  · rw [ae_restrict_iff' (Manifold.measurableSet_extChartAt_target J c)]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hnull c)] with z hz hzT
    exact hlim _ fun h => hz ⟨hzT, h⟩
  · exact ((congrArg (Manifold.wedgeAt (E := E) (α x)) (Manifold.WedgeAlgebra.wedgeAt_smul_left
      (E := E) (χ i (f x)) (Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f η x)
        (β x))).trans (Manifold.WedgeAlgebra.wedgeAt_smul_right (E := E) _ _ _)).symm

end Pullback

section Product

variable {n q : ℕ} {P : PolarisedManifold n}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ W H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {g : Y → P.M}

/-- The pairs `(x, y)` with `x = g y` form a null set in every chart. -/
theorem measure_prodMap_id_diagonal (hg : Continuous g)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)) × W)) [μ.IsAddHaarMeasure] (c : P.M × Y) :
    μ {z ∈ (extChartAt ((𝓡∂ (n + 1)).prod J) c).target |
      (Prod.map id g ((extChartAt ((𝓡∂ (n + 1)).prod J) c).symm z)).1 =
        (Prod.map id g ((extChartAt ((𝓡∂ (n + 1)).prod J) c).symm z)).2} = 0 := by
  obtain ⟨U, hU, hUT⟩ := continuousOn_iff_isClosed.1 ((continuous_id.prodMap hg).comp_continuousOn
    (continuousOn_extChartAt_symm (I := (𝓡∂ (n + 1)).prod J) c)) {x | x.1 = x.2}
    (isClosed_eq continuous_fst continuous_snd)
  refine measure_eq_zero_of_subsingleton μ ?_ fun w v hv v' hv' => ?_
  · have := hU.measurableSet.inter
      (Manifold.measurableSet_extChartAt_target ((𝓡∂ (n + 1)).prod J) c)
    rw [← hUT] at this
    convert this using 1
    ext z
    exact and_comm
  · rw [extChartAt_prod] at hv hv'
    exact (extChartAt (𝓡∂ (n + 1)) c.1).symm.injOn hv.1.1 hv'.1.1 (hv.2.trans hv'.2.symm)

variable [T2Space Y] [CompactSpace Y]

/-- On pairs `(x, y)` an inverse power of the distance of `x` and `g y` is locally integrable. -/
theorem integrableAtFilter_prodMap_id (hg : Continuous g) (hq : q ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)) × W)) [μ.IsAddHaarMeasure] (c : P.M × Y)
    {z : EuclideanSpace ℝ (Fin (n + 1)) × W}
    (hz : z ∈ (extChartAt ((𝓡∂ (n + 1)).prod J) c).target)
    (hd : (Prod.map id g ((extChartAt ((𝓡∂ (n + 1)).prod J) c).symm z)).1 =
      (Prod.map id g ((extChartAt ((𝓡∂ (n + 1)).prod J) c).symm z)).2) :
    IntegrableAtFilter (fun z => (‖chartDifference (Prod.map id g) c.1
      ((extChartAt ((𝓡∂ (n + 1)).prod J) c).symm z)‖ ^ q)⁻¹)
      (𝓝[(extChartAt ((𝓡∂ (n + 1)).prod J) c).target] z) μ := by
  obtain ⟨v, w⟩ := z
  rw [extChartAt_prod] at hz hd ⊢
  set φ := extChartAt (𝓡∂ (n + 1)) c.1
  set ψ := extChartAt J c.2
  have hgy : g (ψ.symm w) ∈ φ.source :=
    (show φ.symm v = g (ψ.symm w) from hd) ▸ φ.map_target hz.1
  -- a compact neighbourhood in `Y` that `g` sends into the chart of `M`
  obtain ⟨N, ⟨hN, hNc⟩, hNs⟩ := (compact_basis_nhds (ψ.symm w)).mem_iff.1 (inter_mem
    ((isOpen_extChartAt_source (I := J) c.2).mem_nhds (ψ.map_target hz.2))
    (hg.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡∂ (n + 1)) c.1).mem_nhds hgy)))
  have ht : IsCompact (ψ '' N) := hNc.image_of_continuousOn
    ((continuousOn_extChartAt c.2).mono fun x hx => (hNs hx).1)
  have hts : ψ '' N ⊆ ψ.target := image_subset_iff.2 fun x hx => ψ.map_source (hNs hx).1
  have hh : ContinuousOn (fun w => φ (g (ψ.symm w))) (ψ '' N) := by
    refine (continuousOn_extChartAt c.1).comp (hg.comp_continuousOn
      ((continuousOn_extChartAt_symm c.2).mono hts)) ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [ψ.left_inv (hNs hx).1]
    exact (hNs hx).2
  have hs := isCompact_closedBall v 1
  refine ⟨closedBall v 1 ×ˢ (ψ '' N) ∩ φ.target ×ˢ ψ.target, ?_, ?_⟩
  · refine inter_mem (nhdsWithin_prod (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds v one_pos))
      ?_) self_mem_nhdsWithin
    filter_upwards [continuousOn_extChartAt_symm c.2 w hz.2 hN, self_mem_nhdsWithin] with w' h h'
    exact ⟨_, h, ψ.right_inv h'⟩
  · refine ((integrableOn_inv_norm_sub_pow (k := q) (by simpa using Nat.lt_succ_of_le hq) μ hs ht
      hh).mono_set inter_subset_left).congr_fun ?_ ((hs.measurableSet.prod ht.measurableSet).inter
        ((Manifold.measurableSet_extChartAt_target _ _).prod
          (Manifold.measurableSet_extChartAt_target _ _)))
    rintro ⟨v', w'⟩ ⟨-, h⟩
    show _ = (‖φ (g (ψ.symm w')) - φ (φ.symm v')‖ ^ q)⁻¹
    rw [φ.right_inv h.1]

variable [IsManifold J ∞ Y] {p r : ℕ} {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {χ : ι → P.M × P.M → ℝ}

/-- **Integrals over `M × Y`** of a product with a form that is singular where `x = g y` are limits
of those with the forms cut off. -/
theorem tendsto_integral_prodMap_id {η : P.PairForm q} (hη : IsSmoothOnTwoPoints P η) (hq : q ≤ n)
    (hg : ContMDiff J (𝓡∂ (n + 1)) ∞ g) (o : Manifold.Orientation ((𝓡∂ (n + 1)).prod J) (P.M × Y))
    {α : (x : P.M × Y) → TangentSpace ((𝓡∂ (n + 1)).prod J) x [⋀^Fin p]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod J) α)
    {β : (x : P.M × Y) → TangentSpace ((𝓡∂ (n + 1)).prod J) x [⋀^Fin r]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod J) β)
    (hχ : ∀ i, Continuous (χ i)) (hle : ∀ i z, |χ i z| ≤ 1)
    (hlim : ∀ z, z.1 ≠ z.2 → Tendsto (fun i => χ i z) l (𝓝 1)) :
    Tendsto (fun i => Manifold.integral ((𝓡∂ (n + 1)).prod J) o (Manifold.wedgeForms α
        (Manifold.wedgeForms (Manifold.pullback ((𝓡∂ (n + 1)).prod J)
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id g) fun z => χ i z • η z) β))) l
      (𝓝 (Manifold.integral ((𝓡∂ (n + 1)).prod J) o (Manifold.wedgeForms α
        (Manifold.wedgeForms (Manifold.pullback ((𝓡∂ (n + 1)).prod J)
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id g) η) β)))) :=
  tendsto_integral_wedgeForms_pullback hη (contMDiff_id.prodMap hg) o hα hβ
    (fun c => measure_prodMap_id_diagonal hg.continuous _ c)
    (fun c _ hz hd => ⟨c.1, by
      rw [extChartAt_prod] at hz ⊢
      exact (extChartAt (𝓡∂ (n + 1)) c.1).map_target hz.1,
      integrableAtFilter_prodMap_id hg.continuous hq _ c hz hd⟩) hχ hle hlim

/-- **Integrals over `Y × M`** of a product with a form that is singular where `g y = x` are limits
of those with the forms cut off. -/
theorem tendsto_integral_prodMap_id_right {η : P.PairForm q} (hη : IsSmoothOnTwoPoints P η)
    (hq : q ≤ n) (hg : ContMDiff J (𝓡∂ (n + 1)) ∞ g)
    (o : Manifold.Orientation (J.prod (𝓡∂ (n + 1))) (Y × P.M))
    {α : (x : Y × P.M) → TangentSpace (J.prod (𝓡∂ (n + 1))) x [⋀^Fin p]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (J.prod (𝓡∂ (n + 1))) α)
    {β : (x : Y × P.M) → TangentSpace (J.prod (𝓡∂ (n + 1))) x [⋀^Fin r]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (J.prod (𝓡∂ (n + 1))) β)
    (hχ : ∀ i, Continuous (χ i)) (hle : ∀ i z, |χ i z| ≤ 1)
    (hlim : ∀ z, z.1 ≠ z.2 → Tendsto (fun i => χ i z) l (𝓝 1)) :
    Tendsto (fun i => Manifold.integral (J.prod (𝓡∂ (n + 1))) o (Manifold.wedgeForms α
        (Manifold.wedgeForms (Manifold.pullback (J.prod (𝓡∂ (n + 1)))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map g id) fun z => χ i z • η z) β))) l
      (𝓝 (Manifold.integral (J.prod (𝓡∂ (n + 1))) o (Manifold.wedgeForms α
        (Manifold.wedgeForms (Manifold.pullback (J.prod (𝓡∂ (n + 1)))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map g id) η) β)))) := by
  -- the swap of the coordinates leads back to `M × Y`
  let e := ContinuousLinearEquiv.prodComm ℝ W (EuclideanSpace ℝ (Fin (n + 1)))
  let μ := (finBasis ℝ (W × EuclideanSpace ℝ (Fin (n + 1)))).addHaar
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine tendsto_integral_wedgeForms_pullback hη (hg.prodMap contMDiff_id) o hα hβ (fun c => ?_)
    (fun c z hz hd => ⟨c.2, ?_, ?_⟩) hχ hle hlim
  · have := measure_prodMap_id_diagonal (J := J) hg.continuous (μ.map e) c.swap
    rw [he.map_apply] at this
    convert this using 2
    ext z
    rw [extChartAt_prod, mem_preimage, extChartAt_prod]
    exact and_congr and_comm eq_comm
  · rw [extChartAt_prod] at hz hd ⊢
    rw [hd]
    exact (extChartAt (𝓡∂ (n + 1)) c.2).map_target hz.2
  · obtain ⟨t, ht, hint⟩ := integrableAtFilter_prodMap_id (J := J) hg.continuous hq (μ.map e) c.swap
      (z := z.swap) (by rw [extChartAt_prod] at hz ⊢; exact hz.symm)
      (by rw [extChartAt_prod] at hd ⊢; exact hd.symm)
    rw [extChartAt_prod] at ht hz ⊢
    refine ⟨e ⁻¹' t, (e.continuous.continuousWithinAt.tendsto_nhdsWithin fun w hw => hw.symm) ht,
      (he.integrableOn_map_iff.1 hint).congr (Eventually.of_forall fun w => ?_)⟩
    rw [extChartAt_prod]
    exact congrArg (fun a => (a ^ q)⁻¹) (norm_sub_rev _ _)

end Product

end Supplements
