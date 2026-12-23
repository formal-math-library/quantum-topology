/-
Two functionals of two fields on a curve whose principal kernels have a divergent product.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.TestStates
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.TwoPointKernel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Kernels with a divergent product

The inverse square root of the distance of two points of a curve is integrable and its square is
not.  So the functionals integrating two one-forms, or two functions, against it have principal
kernels, and no pairing: the integral of the product of the kernels diverges.

## Main definitions

* `QuantisationTheory.BVBFV.inverseRoot`: the inverse square root of the distance near a point.
* `QuantisationTheory.BVBFV.twoFieldFunctional`: the functional integrating two fields against a
  form on pairs of points.

## Main results

* `QuantisationTheory.BVBFV.isConfigurationIntegrable_placedForms_iff`: a function times forms in
  one product of charts is integrable when its coefficient is.
* `QuantisationTheory.BVBFV.not_isConfigurationIntegrable_inverseRoot_sq`: the square diverges.
* `QuantisationTheory.BVBFV.exists_isPrincipalKernel_forall_not_isDegreePairing`: the functionals.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

section Chart

variable {n m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

variable (n m N) in
/-- A form on the manifold put at one of `m` points: its degree, the number of the point and the
form. -/
abbrev PlacedForm : Type :=
  Σ d : ℕ, Fin m × ((y : N) → TangentSpace (𝓡 n) y [⋀^Fin d]→L[ℝ] ℝ)

/-- The forms at the points of a configuration. -/
def placedForms (L : List (PlacedForm n m N)) (y : Fin m → N) : List (HomForm (PowerVector n m)) :=
  L.map fun j => ⟨j.1, pointForm j.2.1 j.2.2 y⟩

variable [IsManifold (𝓡 n) ∞ N]

/-- The sign of the frame of a product of charts at the points with coordinates `v`. -/
def powerSign (oN : Manifold.Orientation (𝓡 n) N) (e : Fin m → N) (v : PowerVector n m) : ℝ :=
  ∏ r, chartSign oN (e r) ((extChartAt (𝓡 n) (e r)).symm (v r))

/-- The product of the forms in the coordinates of a product of charts. -/
def placedCoefficient (L : List (PlacedForm n m N)) (e : Fin m → N) (v : PowerVector n m) : ℝ :=
  wedgeValue (L.map fun j =>
    (⟨j.1, (formInChartB (𝓡 n) (e j.2.1) j.2.2 (v j.2.1)).compContinuousLinearMap
      (ContinuousLinearMap.proj j.2.1)⟩ : HomForm (PowerVector n m))) (seamBasis n m)

variable [T2Space N] [CompactSpace N]

/-- **A function times forms, living in one product of charts**, is absolutely integrable exactly
when its coefficient there is. -/
theorem isConfigurationIntegrable_placedForms_iff (oN : Manifold.Orientation (𝓡 n) N)
    (e : Fin m → N) {h : (Fin m → N) → ℝ}
    (hh : ∀ y, h y ≠ 0 → ∀ r, y r ∈ (extChartAt (𝓡 n) (e r)).source) (L : List (PlacedForm n m N)) :
    IsConfigurationIntegrable (emptyOrientation n) oN
        (fun _ y (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
          ((h y * wedgeValue (placedForms L y) fun r => (w r).2 : ℝ) : ℂ)) ↔
      IntegrableOn (fun v => ((powerSign oN e v *
        (h (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) * placedCoefficient L e v) : ℝ) : ℂ))
        (chartConfigurations (n := n) e) := by
  have htop : IsTopForm (n := n) fun (_ : Fin 0 → Empty) y
      (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
        ((h y * wedgeValue (placedForms L y) fun r => (w r).2 : ℝ) : ℂ) := fun x y => by
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue (placedForms L y) (0 * (n + 1) + m * n)
    exact ⟨Complex.ofRealCLM.toLinearMap.compAlternatingMap
      (h y • Ω.compLinearMap (LinearMap.snd ℝ _ _)), fun w => by
        simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply,
          AlternatingMap.compLinearMap_apply, hΩ]
        rfl⟩
  rw [isConfigurationIntegrable_iff_chart htop Fin.elim0 e fun x y hxy w => ?_]
  swap
  · refine Complex.ofReal_eq_zero.2 (mul_eq_zero_of_left ?_ _)
    by_contra hne
    exact hxy ⟨fun v => v.elim0, hh y hne⟩
  set T := chartConfigurations (n := n) e
  set g : PowerVector n m → ℂ := fun v =>
    ((powerSign oN e v * (h (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) *
      placedCoefficient L e v) : ℝ) : ℂ)
  have hset : configurationTarget (n := n) (Fin.elim0 : Fin 0 → Empty) e = univ ×ˢ T := by
    ext u
    exact ⟨fun h => ⟨mem_univ _, h.2.1, h.2.2.2⟩,
      fun h => ⟨fun v => v.elim0, h.2.1, injective_of_subsingleton _, h.2.2⟩⟩
  have hcoef : chartCoefficient (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y
      (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
        ((h y * wedgeValue (placedForms L y) fun r => (w r).2 : ℝ) : ℂ)) Fin.elim0 e =
      fun u => g u.2 := by
    funext u
    simp only [chartCoefficient, configurationSign, Finset.univ_eq_empty, Finset.prod_empty,
      one_mul]
    refine (Complex.ofReal_mul _ _).symm.trans (congrArg Complex.ofReal (congrArg (_ * ·)
      (congrArg (_ * ·) ?_)))
    refine (congrArg (wedgeValue _) (snd_configurationFrame_eq Fin.elim0 _ e u.2)).trans ?_
    rw [← wedgeValue_map_comp, placedForms, List.map_map]
    refine congrArg (fun l => wedgeValue l _) (List.map_congr_left fun j _ =>
      congrArg (Sigma.mk j.1) ?_)
    ext w
    rfl
  have hfin : IsFiniteMeasure (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) :=
    ⟨by simp [volume_pi]⟩
  have h0 : (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) ≠ 0 := fun h0 => by
    simpa [volume_pi] using congrArg (fun μ => μ Set.univ) h0
  rw [hcoef, hset, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ]
  exact Integrable.comp_snd_iff (f := g) h0

omit [T2Space N] [CompactSpace N] in
/-- The coefficient of smooth forms is continuous. -/
theorem continuousOn_placedCoefficient (e : Fin m → N) {L : List (PlacedForm n m N)}
    (hL : ∀ j ∈ L, IsSmoothForm (𝓡 n) j.2.2) :
    ContinuousOn (placedCoefficient L e) (univ.pi fun r => (extChartAt (𝓡 n) (e r)).target) :=
  continuousOn_wedgeValue L (fun j => j.1) _ (fun j hj =>
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ)
      (ContinuousLinearMap.proj j.2.1 :
        PowerVector n m →L[ℝ] EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn
      (((hL j hj (e j.2.1)).continuousOn).comp (continuous_apply j.2.1).continuousOn
        fun v (hv : v ∈ univ.pi fun r => (extChartAt (𝓡 n) (e r)).target) =>
          hv j.2.1 (mem_univ _))) _ continuousOn_const

omit [T2Space N] [CompactSpace N] in
/-- The sign of the frame is continuous. -/
theorem continuousOn_powerSign (oN : Manifold.Orientation (𝓡 n) N) (e : Fin m → N) :
    ContinuousOn (powerSign oN e) (chartConfigurations (n := n) e) :=
  continuousOn_finsetProd _ fun r _ => (continuousOn_chartSign oN (e r)).comp
    ((continuousOn_extChartAt_symm (e r)).comp (continuous_apply r).continuousOn
      fun v (hv : v ∈ chartConfigurations (n := n) e) => hv.1 r)
    fun v (hv : v ∈ chartConfigurations (n := n) e) => (extChartAt (𝓡 n) (e r)).map_target (hv.1 r)

omit [T2Space N] [CompactSpace N] in
/-- It is a unit. -/
theorem abs_powerSign (oN : Manifold.Orientation (𝓡 n) N) (e : Fin m → N) (v : PowerVector n m) :
    |powerSign oN e v| = 1 := by
  rw [powerSign, Finset.abs_prod]
  exact Finset.prod_eq_one fun r _ => abs_frameSign _ _

/-- **An integrable function with compact support in a product of charts times smooth forms** is
absolutely integrable. -/
theorem isConfigurationIntegrable_placedForms (oN : Manifold.Orientation (𝓡 n) N)
    (e : Fin m → N) {h : (Fin m → N) → ℝ} {Q : Set (PowerVector n m)} (hQ : IsCompact Q)
    (hQe : Q ⊆ univ.pi fun r => (extChartAt (𝓡 n) (e r)).target)
    (hh : ∀ y, h y ≠ 0 → (∀ r, y r ∈ (extChartAt (𝓡 n) (e r)).source) ∧
      (fun r => extChartAt (𝓡 n) (e r) (y r)) ∈ Q)
    (hi : IntegrableOn (fun v => h fun r => (extChartAt (𝓡 n) (e r)).symm (v r))
      (chartConfigurations (n := n) e)) {L : List (PlacedForm n m N)}
    (hL : ∀ j ∈ L, IsSmoothForm (𝓡 n) j.2.2) :
    IsConfigurationIntegrable (emptyOrientation n) oN
      (fun _ y (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
        ((h y * wedgeValue (placedForms L y) fun r => (w r).2 : ℝ) : ℂ)) := by
  rw [isConfigurationIntegrable_placedForms_iff oN e fun y hy => (hh y hy).1]
  have hTm := (isOpen_chartConfigurations (n := n) e).measurableSet
  obtain ⟨R, hR⟩ := hQ.exists_bound_of_continuousOn
    ((continuousOn_placedCoefficient e hL).mono hQe)
  refine Integrable.ofReal (f := fun v => powerSign oN e v *
    (h (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) * placedCoefficient L e v)) ?_
  refine (Integrable.bdd_mul (c := |R|) hi (f := Q.indicator fun v =>
    powerSign oN e v * placedCoefficient L e v) ?_ (.of_forall fun v => ?_)).congr ?_
  · exact (((continuousOn_powerSign oN e).mul ((continuousOn_placedCoefficient e hL).mono
      fun v hv r _ => hv.1 r)).aestronglyMeasurable hTm).indicator hQ.measurableSet
  · by_cases hv : v ∈ Q
    · rw [indicator_of_mem hv, norm_mul, Real.norm_eq_abs, abs_powerSign, one_mul]
      exact (hR v hv).trans (le_abs_self R)
    · rw [indicator_of_notMem hv, norm_zero]
      exact abs_nonneg R
  · filter_upwards [ae_restrict_mem hTm] with v hv
    by_cases hv' : v ∈ Q
    · simp only [indicator_of_mem hv']
      ring
    · have h0 : h (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) = 0 := by
        by_contra hne
        refine hv' ?_
        convert (hh _ hne).2 using 1
        exact funext fun r => ((extChartAt (𝓡 n) (e r)).right_inv (hv.1 r)).symm
      simp only [h0, zero_mul, mul_zero]

end Chart

section Singular

/-- The power `s` of the norm is integrable near zero on a line exactly for `-1 < s`. -/
theorem integrableOn_norm_rpow_iff {r s : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) => ‖x‖ ^ s) (Metric.ball 0 r) ↔ -1 < s := by
  rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (f := fun t : ℝ => t ^ s), ← intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  simp

/-- The power `s` of the distance is integrable near the diagonal of a line exactly for
`-1 < s`. -/
theorem integrableOn_dist_rpow_iff {p₀ : EuclideanSpace ℝ (Fin 1)} {r s : ℝ} (hr : 0 < r) :
    IntegrableOn (fun v : PowerVector 1 2 => ‖v 0 - v 1‖ ^ s) (univ.pi fun _ => Metric.ball p₀ r) ↔
      -1 < s := by
  let E := EuclideanSpace ℝ (Fin 1)
  let σ : PowerVector 1 2 ≃ᵐ E × E := MeasurableEquiv.finTwoArrow.trans
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
  have hσ : MeasurePreserving σ volume volume :=
    (measurePreserving_sub_prod (volume : Measure E) (volume : Measure E)).comp
      (measurePreserving_finTwoArrow (volume : Measure E))
  have key : ∀ t, 0 < t → (IntegrableOn (fun v : PowerVector 1 2 => ‖v 0 - v 1‖ ^ s)
      (σ ⁻¹' Metric.ball 0 t ×ˢ Metric.ball p₀ t) ↔ -1 < s) := fun t ht => by
    have h0 : (volume : Measure E).restrict (Metric.ball p₀ t) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact (Metric.measure_ball_pos volume p₀ ht).ne'
    have : IsFiniteMeasure ((volume : Measure E).restrict (Metric.ball p₀ t)) :=
      ⟨by simpa using measure_ball_lt_top⟩
    rw [← integrableOn_norm_rpow_iff ht]
    refine (hσ.integrableOn_comp_preimage σ.measurableEmbedding
      (f := fun p : E × E => ‖p.1‖ ^ s)).trans ?_
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.comp_fst_iff (f := fun z : E => ‖z‖ ^ s) h0
  refine ⟨fun h => (key (r / 2) (half_pos hr)).1 (h.mono_set fun v hv a _ => ?_),
    fun h => ((key (r + r) (add_pos hr hr)).2 h).mono_set fun v hv => ?_⟩
  · have h1 : ‖v 0 - v 1‖ < r / 2 := mem_ball_zero_iff.1 hv.1
    have h2 : dist (v 1) p₀ < r / 2 := hv.2
    rw [← dist_eq_norm] at h1
    rw [Metric.mem_ball]
    fin_cases a
    · exact (dist_triangle _ (v 1) _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves r))
    · exact h2.trans (half_lt_self hr)
  · have h1 : ∀ a, dist (v a) p₀ < r := fun a => hv a (mem_univ a)
    refine ⟨mem_ball_zero_iff.2 ?_, (h1 1).trans (lt_add_of_pos_left r hr)⟩
    show ‖v 0 - v 1‖ < r + r
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ p₀).trans_lt (add_lt_add (h1 0) (h1 1))

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  [IsManifold (𝓡 1) ∞ N] [T2Space N] [CompactSpace N] {p : N}

/-- The inverse square root of the distance of two points in the chart at `p`, cut off near `p`. -/
def inverseRoot (f : SmoothBumpFunction (𝓡 1) p) (y : Fin 2 → N) : ℝ :=
  f (y 0) * f (y 1) *
    ‖extChartAt (𝓡 1) p (y 0) - extChartAt (𝓡 1) p (y 1)‖ ^ (-(1 / 2) : ℝ)

omit [CompactSpace N] in
/-- It is smooth at distinct points. -/
theorem contDiffOn_inverseRoot (f : SmoothBumpFunction (𝓡 1) p) (e : Fin 2 → N) :
    ContDiffOn ℝ ∞ (fun v : PowerVector 1 2 =>
        inverseRoot f fun r => (extChartAt (𝓡 1) (e r)).symm (v r))
      (chartConfigurations (n := 1) e) := by
  intro v hv
  refine ContDiffAt.contDiffWithinAt ?_
  set pt : PowerVector 1 2 → Fin 2 → N := fun v r => (extChartAt (𝓡 1) (e r)).symm (v r)
  have hsymm : ∀ r, ContMDiffAt 𝓘(ℝ, PowerVector 1 2) (𝓡 1) ∞ (fun v => pt v r) v := fun r =>
    ((contMDiffOn_extChartAt_symm (I := 𝓡 1) (e r)).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 1) (e r)).mem_nhds (hv.1 r))).comp v
        (contDiff_apply ℝ (EuclideanSpace ℝ (Fin 1)) r).contDiffAt.contMDiffAt
  have hf : ∀ r, ContDiffAt ℝ ∞ (fun v => f (pt v r)) v := fun r =>
    contMDiffAt_iff_contDiffAt.1 (f.contMDiff.contMDiffAt.comp v (hsymm r))
  by_cases hsrc : ∀ r, pt v r ∈ (extChartAt (𝓡 1) p).source
  · have hx : ∀ r, ContDiffAt ℝ ∞ (fun v => extChartAt (𝓡 1) p (pt v r)) v := fun r =>
      contMDiffAt_iff_contDiffAt.1
        ((contMDiffAt_extChartAt' (by simpa using hsrc r)).comp v (hsymm r))
    have hne : extChartAt (𝓡 1) p (pt v 0) - extChartAt (𝓡 1) p (pt v 1) ≠ 0 :=
      sub_ne_zero.2 fun h => zero_ne_one (hv.2 ((extChartAt (𝓡 1) p).injOn (hsrc 0) (hsrc 1) h))
    exact ((hf 0).mul (hf 1)).mul ((((hx 0).sub (hx 1)).norm ℝ hne).rpow_const_of_ne
      (norm_ne_zero_iff.2 hne))
  · push Not at hsrc
    obtain ⟨r, hr⟩ := hsrc
    have h0 : ∀ᶠ v' in 𝓝 v, f (pt v' r) = 0 := by
      have hmem : (tsupport f)ᶜ ∈ 𝓝 (pt v r) := (isClosed_tsupport f).isOpen_compl.mem_nhds
        fun h => hr (by simpa using f.tsupport_subset_chartAt_source h)
      filter_upwards [(hsymm r).continuousAt.eventually_mem hmem] with v' hv'
      exact image_eq_zero_of_notMem_tsupport hv'
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h0.mono fun v' hv' => ?_)
    fin_cases r <;> simp [inverseRoot, pt] at hv' ⊢ <;> simp [hv']

/-- The coordinates at `p` of the pairs at which the cut off does not vanish. -/
def rootSupport (f : SmoothBumpFunction (𝓡 1) p) : Set (PowerVector 1 2) :=
  univ.pi fun _ => extChartAt (𝓡 1) p '' tsupport f

omit [IsManifold (𝓡 1) ∞ N] in
/-- They form a compact set. -/
theorem isCompact_rootSupport (f : SmoothBumpFunction (𝓡 1) p) : IsCompact (rootSupport f) :=
  isCompact_univ_pi fun _ => (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt p).mono (by simpa using f.tsupport_subset_chartAt_source))

omit [IsManifold (𝓡 1) ∞ N] [CompactSpace N] in
/-- They lie in the chart. -/
theorem rootSupport_subset (f : SmoothBumpFunction (𝓡 1) p) :
    rootSupport f ⊆ univ.pi fun _ => (extChartAt (𝓡 1) p).target := fun v hv r _ => by
  obtain ⟨x, hx, hxv⟩ := hv r (mem_univ r)
  exact hxv ▸ (extChartAt (𝓡 1) p).map_source (by simpa using f.tsupport_subset_chartAt_source hx)

omit [IsManifold (𝓡 1) ∞ N] [CompactSpace N] in
/-- The coordinates of the pairs at which the function does not vanish are among them. -/
theorem mem_rootSupport (f : SmoothBumpFunction (𝓡 1) p) {y : Fin 2 → N}
    (hy : inverseRoot f y ≠ 0) : (∀ r, y r ∈ (extChartAt (𝓡 1) p).source) ∧
      (fun r => extChartAt (𝓡 1) p (y r)) ∈ rootSupport f := by
  have h : ∀ r, y r ∈ tsupport f := fun r => subset_tsupport _ fun h0 => hy <| by
    fin_cases r <;> simp at h0 <;> simp [inverseRoot, h0]
  exact ⟨fun r => by simpa using f.tsupport_subset_chartAt_source (h r),
    fun r _ => mem_image_of_mem _ (h r)⟩

/-- It is integrable. -/
theorem integrableOn_inverseRoot (f : SmoothBumpFunction (𝓡 1) p) :
    IntegrableOn (fun v : PowerVector 1 2 =>
        inverseRoot f fun r => (extChartAt (𝓡 1) p).symm (v r))
      (chartConfigurations (n := 1) fun _ => p) := by
  have hTm := (isOpen_chartConfigurations (n := 1) fun _ : Fin 2 => p).measurableSet
  obtain ⟨R, hR, hQ⟩ := (isCompact_rootSupport f).isBounded.subset_ball_lt 0 0
  set B : Set (PowerVector 1 2) := univ.pi fun _ => Metric.ball 0 R
  have hB : Integrable (B.indicator fun v : PowerVector 1 2 => ‖v 0 - v 1‖ ^ (-(1 / 2) : ℝ)) :=
    ((integrableOn_dist_rpow_iff hR).2 (by norm_num)).integrable_indicator
      (MeasurableSet.univ_pi fun _ => measurableSet_ball)
  refine Integrable.mono' hB.integrableOn
    ((contDiffOn_inverseRoot f fun _ => p).continuousOn.aestronglyMeasurable hTm) ?_
  filter_upwards [ae_restrict_mem hTm] with v hv
  have hinv : ∀ r, extChartAt (𝓡 1) p ((extChartAt (𝓡 1) p).symm (v r)) = v r := fun r =>
    (extChartAt (𝓡 1) p).right_inv (hv.1 r)
  by_cases h0 : inverseRoot f (fun r => (extChartAt (𝓡 1) p).symm (v r)) = 0
  · rw [h0, norm_zero]
    exact indicator_nonneg (fun v _ => Real.rpow_nonneg (norm_nonneg _) _) v
  have hvB : v ∈ B := fun r _ => by
    have hv' := hQ (mem_rootSupport f h0).2
    simp only [hinv] at hv'
    exact mem_ball_zero_iff.2 ((norm_le_pi_norm v r).trans_lt (mem_ball_zero_iff.1 hv'))
  rw [indicator_of_mem hvB]
  simp only [inverseRoot, hinv]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (f.nonneg), Real.norm_of_nonneg (f.nonneg),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
    (mul_le_one₀ f.le_one f.nonneg f.le_one)

omit [CompactSpace N] in
/-- Near a point a smooth one-form is the coordinate form. -/
theorem exists_lineForm (p : N) :
    ∃ θ : (y : N) → TangentSpace (𝓡 1) y [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡 1) θ ∧
      ∀ᶠ u in 𝓝 (extChartAt (𝓡 1) p p), formInChartB (𝓡 1) p θ u = unitLineForm := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := 𝓡 1) p).mem_nhds (mem_extChartAt_target p))
  let φ : ContDiffBump (extChartAt (𝓡 1) p p) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨θ, hθ, -, hθu⟩ := exists_isSmoothForm_chart p φ.contDiff φ.hasCompactSupport
    (φ.tsupport_eq.trans_subset hsub) unitLineForm
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [φ.eventuallyEq_one,
    (isOpen_extChartAt_target (I := 𝓡 1) p).mem_nhds (mem_extChartAt_target p)] with u hu hut
  refine (hθu u hut).trans ?_
  rw [hu]
  exact one_smul ℝ _

/-- Two copies of a one-form at two points. -/
abbrev linePair (θ : (y : N) → TangentSpace (𝓡 1) y [⋀^Fin 1]→L[ℝ] ℝ) : List (PlacedForm 1 2 N) :=
  List.ofFn fun a => ⟨1, a, θ⟩

/-- **Its square is not integrable**, times a one-form at each point that does not vanish at
`p`. -/
theorem not_isConfigurationIntegrable_inverseRoot_sq (oN : Manifold.Orientation (𝓡 1) N)
    (f : SmoothBumpFunction (𝓡 1) p) {θ : (y : N) → TangentSpace (𝓡 1) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : ∀ᶠ u in 𝓝 (extChartAt (𝓡 1) p p), formInChartB (𝓡 1) p θ u = unitLineForm) {c : ℝ}
    (hc : c ≠ 0) : ¬ IsConfigurationIntegrable (emptyOrientation 1) oN
      (fun _ y (w : Fin (0 * (1 + 1) + 2 * 1) → ConfigurationVector 1 0 2) =>
        ((c * inverseRoot f y ^ 2 * wedgeValue (placedForms (linePair θ) y) fun r => (w r).2 : ℝ) :
          ℂ)) := by
  intro h
  rw [isConfigurationIntegrable_placedForms_iff oN (fun _ => p) (fun y hy =>
    (mem_rootSupport f (by rintro h0; simp [h0] at hy)).1)] at h
  have hone : ∀ᶠ u in 𝓝 (extChartAt (𝓡 1) p p), f ((extChartAt (𝓡 1) p).symm u) = 1 := by
    have hc' := (continuousAt_extChartAt_symm (I := 𝓡 1) p)
    rw [ContinuousAt, extChartAt_to_inv] at hc'
    exact hc'.eventually f.eventuallyEq_one
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hone.and hθ).and
    ((isOpen_extChartAt_target (I := 𝓡 1) p).mem_nhds (mem_extChartAt_target p)))
  set B : Set (PowerVector 1 2) := univ.pi fun _ => Metric.ball (extChartAt (𝓡 1) p p) r
  set T := chartConfigurations (n := 1) fun _ : Fin 2 => p
  have hTm : MeasurableSet T := (isOpen_chartConfigurations _).measurableSet
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_ball
  have hB : ∀ v ∈ B, ∀ r, (f ((extChartAt (𝓡 1) p).symm (v r)) = 1 ∧
      formInChartB (𝓡 1) p θ (v r) = unitLineForm) ∧ v r ∈ (extChartAt (𝓡 1) p).target :=
    fun v hv r => hball (hv r (mem_univ r))
  have hK : |c * pairVolume id| ≠ 0 := abs_ne_zero.2 (mul_ne_zero hc pairVolume_id_ne_zero)
  -- near the point the coefficient is the inverse of the distance, up to a factor
  have hcoef : ∀ v ∈ B ∩ T, ‖((powerSign oN (fun _ => p) v *
      (c * inverseRoot f (fun r => (extChartAt (𝓡 1) p).symm (v r)) ^ 2 *
        placedCoefficient (linePair θ) (fun _ => p) v) : ℝ) : ℂ)‖ =
      |c * pairVolume id| * ‖v 0 - v 1‖ ^ (-1 : ℝ) := by
    rintro v ⟨hv, -⟩
    have hpv : placedCoefficient (linePair θ) (fun _ => p) v = pairVolume id := by
      rw [placedCoefficient, pairVolume, List.map_ofFn]
      refine congrArg (fun l => wedgeValue (List.ofFn l) _) (funext fun a => ?_)
      exact congrArg (fun b : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ =>
        (⟨1, b.compContinuousLinearMap (ContinuousLinearMap.proj a)⟩ : HomForm (PowerVector 1 2)))
        (hB v hv a).1.2
    have hinv : ∀ r, extChartAt (𝓡 1) p ((extChartAt (𝓡 1) p).symm (v r)) = v r := fun r =>
      (extChartAt (𝓡 1) p).right_inv (hB v hv r).2
    have hsq : inverseRoot f (fun r => (extChartAt (𝓡 1) p).symm (v r)) ^ 2 =
        ‖v 0 - v 1‖ ^ (-1 : ℝ) := by
      simp only [inverseRoot, hinv, (hB v hv _).1.1]
      rw [one_mul, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, abs_powerSign, one_mul, hpv, hsq,
      mul_right_comm, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_eq_abs]
  have h1 : IntegrableOn (fun v : PowerVector 1 2 => ‖v 0 - v 1‖ ^ (-1 : ℝ)) (B ∩ T) := by
    have h' := IntegrableOn.congr_fun (h.mono_set inter_subset_right).norm hcoef (hBm.inter hTm)
    exact (h'.const_mul |c * pairVolume id|⁻¹).congr
      (.of_forall fun v => inv_mul_cancel_left₀ hK _)
  have h2 := (integrableOn_dist_rpow_iff hr).1 (IntegrableOn.of_forall_sdiff_eq_zero h1 hBm
    fun v hv => ?_)
  · exact lt_irrefl _ h2
  · have hv0 : v 0 = v 1 := by
      by_contra hne
      refine hv.2 ⟨hv.1, fun r => (hB v hv.1 r).2, fun a b hab => ?_⟩
      have hab' : v a = v b :=
        (extChartAt (𝓡 1) p).symm.injOn (hB v hv.1 a).2 (hB v hv.1 b).2 hab
      fin_cases a <;> fin_cases b
      exacts [rfl, absurd hab' hne, absurd hab'.symm hne, rfl]
    rw [hv0, sub_self, norm_zero, Real.zero_rpow (by norm_num)]

variable {ι : Type} {aPart : Set N} {D : ℕ}

/-- The functional that integrates two fields against a form on pairs of points. -/
def twoFieldFunctional (oN : Manifold.Orientation (𝓡 1) N)
    (γ : (Fin 2 → N) → PowerVector 1 2 [⋀^Fin D]→L[ℝ] ℝ) :
    List (boundarySpace 1 N ι aPart).Point → LaurentSeries ℂ
  | [⟨Sum.inr c, α⟩, ⟨Sum.inr c', α'⟩] => HahnSeries.C
      (configurationIntegral (emptyOrientation 1) oN
        fun _ y (v : Fin (0 * (1 + 1) + 2 * 1) → ConfigurationVector 1 0 2) =>
          ((wedgeValue [⟨c.2.2, (show EuclideanSpace ℝ (Fin 1) [⋀^Fin c.2.2]→L[ℝ] ℝ from
              α.1 (y 0)).compContinuousLinearMap (ContinuousLinearMap.proj 0)⟩,
            ⟨c'.2.2, (show EuclideanSpace ℝ (Fin 1) [⋀^Fin c'.2.2]→L[ℝ] ℝ from
              α'.1 (y 1)).compContinuousLinearMap (ContinuousLinearMap.proj 1)⟩,
            ⟨D, γ y⟩] fun r => (v r).2 : ℝ) : ℂ))
  | _ => 0

/-- Its values are constants. -/
theorem exists_twoFieldFunctional_eq (oN : Manifold.Orientation (𝓡 1) N)
    (γ : (Fin 2 → N) → PowerVector 1 2 [⋀^Fin D]→L[ℝ] ℝ)
    (l : List (boundarySpace 1 N ι aPart).Point) :
    ∃ a, twoFieldFunctional oN γ l = HahnSeries.C a := by
  unfold twoFieldFunctional
  split
  exacts [⟨_, rfl⟩, ⟨0, (map_zero _).symm⟩]

/-- It sees lists of two fields only. -/
theorem twoFieldFunctional_of_length_ne (oN : Manifold.Orientation (𝓡 1) N)
    (γ : (Fin 2 → N) → PowerVector 1 2 [⋀^Fin D]→L[ℝ] ℝ)
    {l : List (boundarySpace 1 N ι aPart).Point} (hl : l.length ≠ 2) :
    twoFieldFunctional oN γ l = 0 := by
  unfold twoFieldFunctional
  split
  exacts [absurd rfl hl, rfl]

/-- Its value on two fields. -/
theorem twoFieldFunctional_ofFn (oN : Manifold.Orientation (𝓡 1) N)
    (γ : (Fin 2 → N) → PowerVector 1 2 [⋀^Fin D]→L[ℝ] ℝ) {b : Fin 2 → Bool} {i : Fin 2 → ι}
    {q : Fin 2 → Fin (1 + 1)} (β : ∀ a, KindForms 1 N aPart (oneLetter (b a) (i a) (q a))) :
    twoFieldFunctional oN γ (List.ofFn fun a => ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩) =
      HahnSeries.C (configurationIntegral (emptyOrientation 1) oN
        fun _ y (v : Fin (0 * (1 + 1) + 2 * 1) → ConfigurationVector 1 0 2) =>
          ((wedgeValue (fieldFactors (fun a => (β a).1) y ++ [⟨D, γ y⟩]) fun r => (v r).2 : ℝ) :
            ℂ)) := by
  simp only [List.ofFn_succ, List.ofFn_zero, fieldFactors]
  rfl

/-- **It has principal kernels in all degrees.** -/
theorem exists_isPrincipalKernel_twoFieldFunctional (hA : IsClopen aPart)
    {oN : Manifold.Orientation (𝓡 1) N} {γ : (Fin 2 → N) → PowerVector 1 2 [⋀^Fin D]→L[ℝ] ℝ}
    (hγ : (formTerm γ).IsSmooth)
    (hint : ∀ (q : Fin 2 → ℕ) (β : ∀ a, (y : N) → TangentSpace (𝓡 1) y [⋀^Fin (q a)]→L[ℝ] ℝ),
      (∀ a, IsSmoothForm (𝓡 1) (β a)) → IsConfigurationIntegrable (emptyOrientation 1) oN
        (fun _ y (v : Fin (0 * (1 + 1) + 2 * 1) → ConfigurationVector 1 0 2) =>
          ((wedgeValue (fieldFactors β y ++ [⟨D, γ y⟩]) fun r => (v r).2 : ℝ) : ℂ)))
    (b : Fin 2 → Bool) (i : Fin 2 → ι) (q : Fin 2 → Fin (1 + 1)) :
    IsPrincipalKernel aPart oN (twoFieldFunctional oN γ) b i q 0
      (combinedKernel (fun _ : Fin 1 => D) (fun _ => γ) aPart b (fun r => 1 - (q r : ℕ))
        fun _ => 1) := by
  refine isPrincipalKernel_combinedKernel_of_isSmooth hA (fun _ => hγ)
    (fun _ β => hint _ _ fun a => (β a).2.1) fun β _ => ?_
  rw [twoFieldFunctional_ofFn, Fin.sum_univ_one, one_mul]
  exact HahnSeries.coeff_single_same _ _

/-- The function times a product of forms at the two points. -/
def rootForm (f : SmoothBumpFunction (𝓡 1) p) (L : List (PlacedForm 1 2 N)) (D : ℕ)
    (y : Fin 2 → N) : PowerVector 1 2 [⋀^Fin D]→L[ℝ] ℝ :=
  inverseRoot f y • wedgeForm D (placedForms L y)

/-- It is smooth at distinct points. -/
theorem isSmooth_rootForm (f : SmoothBumpFunction (𝓡 1) p) {L : List (PlacedForm 1 2 N)}
    (hL : ∀ j ∈ L, IsSmoothForm (𝓡 1) j.2.2) (D : ℕ) : (formTerm (rootForm f L D)).IsSmooth := by
  intro c
  have h := (isLogForm_wedgeForm (L.map fun j => (⟨j.1, pointForm j.2.1 j.2.2⟩ :
    Σ d, (Fin 2 → N) → PowerVector 1 2 [⋀^Fin d]→L[ℝ] ℝ)) (fun f hf => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
      exact isLogForm_pointForm j.2.1 (hL j hj)) D).1 c
  simp only [List.map_map] at h
  refine ((contDiffOn_inverseRoot f c).smul h).congr fun u _ =>
    ContinuousAlternatingMap.ext fun w => ?_
  rfl

/-- It is integrable with fields. -/
theorem isConfigurationIntegrable_rootForm (oN : Manifold.Orientation (𝓡 1) N)
    (f : SmoothBumpFunction (𝓡 1) p) {L : List (PlacedForm 1 2 N)}
    (hL : ∀ j ∈ L, IsSmoothForm (𝓡 1) j.2.2) {D : ℕ} (hD : (L.map fun j => j.1).sum = D)
    (q : Fin 2 → ℕ) (β : ∀ a, (y : N) → TangentSpace (𝓡 1) y [⋀^Fin (q a)]→L[ℝ] ℝ)
    (hβ : ∀ a, IsSmoothForm (𝓡 1) (β a)) : IsConfigurationIntegrable (emptyOrientation 1) oN
      (fun _ y (v : Fin (0 * (1 + 1) + 2 * 1) → ConfigurationVector 1 0 2) =>
        ((wedgeValue (fieldFactors β y ++ [⟨D, rootForm f L D y⟩]) fun r => (v r).2 : ℝ) : ℂ)) := by
  have h := isConfigurationIntegrable_placedForms oN (fun _ => p) (isCompact_rootSupport f)
    (rootSupport_subset f) (fun y hy => mem_rootSupport f hy) (integrableOn_inverseRoot f)
    (L := List.ofFn (fun a => ⟨q a, a, β a⟩) ++ L) fun j hj => by
      rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hj
        exact hβ a
      · exact hL j hj
  convert h using 5 with _ y v
  have hdeg : degreeSum (placedForms L y) = D := by
    rw [placedForms, degreeSum_map, hD]
  rw [rootForm, ← List.append_nil [(⟨D, _⟩ : HomForm (PowerVector 1 2))], List.singleton_append,
    _root_.BVBFV.wedgeValue_smul, wedgeValue_append_wedgeForm _ hdeg]
  refine congrArg (fun l => _ * wedgeValue l _) ?_
  rw [placedForms, placedForms, List.map_append, List.map_ofFn]
  rfl

/-- The sign of Wick's rule for two fields of top degree on a curve. -/
theorem pairingSign_last : pairingSign 1 (fun _ : Fin 2 => false) (fun _ => Fin.last 1) = -1 := by
  have h0 : (Finset.univ.filter fun a : Fin 2 => 0 < a).card = 1 := rfl
  have h1 : (Finset.univ.filter fun a : Fin 2 => 1 < a).card = 0 := rfl
  simp [pairingSign, pairingParity, interleavingSign, Fin.sum_univ_two, h0, h1]
  norm_num

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- **The product of the kernels of a function and of an area form**, with the signs of Wick's
rule, is the product of the two forms up to a sign. -/
theorem sum_pairingSign_combinedKernel (γ : (Fin 2 → N) → PowerVector 1 2 [⋀^Fin 0]→L[ℝ] ℝ)
    (δ : (Fin 2 → N) → PowerVector 1 2 [⋀^Fin 2]→L[ℝ] ℝ) (x : Fin 0 → Empty) (y : Fin 2 → N)
    (w : Fin (0 * (1 + 1) + 2 * 1) → ConfigurationVector 1 0 2) :
    ∑ b : Fin 2 → Bool, ∑ q : Fin 2 → Fin (1 + 1), pairingSign 1 b q * kernelsProduct
      (combinedKernel (fun _ : Fin 1 => 0) (fun _ => γ) (∅ : Set N) b (fun r => 1 - (q r : ℕ))
        fun _ => 1)
      (combinedKernel (fun _ : Fin 1 => 2) (fun _ => δ) (∅ : Set N)ᶜ (fun a => !b a)
        (fun r => 1 - ((q r).rev : ℕ)) fun _ => 1) x y w =
      -((wedgeValue [(⟨0, γ y⟩ : HomForm (PowerVector 1 2)), ⟨2, δ y⟩]
        fun r => (w r).2 : ℝ) : ℂ) := by
  have hrev : ∀ q : Fin 2 → Fin (1 + 1), (fun r => 1 - ((q r).rev : ℕ)) = fun r => (q r : ℕ) :=
    fun q => funext fun r => by have := (q r).isLt; simp [Fin.val_rev]; omega
  have hzero : ∀ q : Fin 2 → Fin (1 + 1), q ≠ (fun _ => Fin.last 1) →
      wedgeValue [(⟨0, blockPart (fun r => 1 - (q r : ℕ)) (γ y)⟩ : HomForm (PowerVector 1 2)),
        ⟨2, blockPart (fun r => (q r : ℕ)) (δ y)⟩] (fun r => (w r).2) = 0 := fun q hq => by
    rw [blockPart_eq_zero_of_sum_ne, wedgeValue_eq_zero_of_mem (q := 0) (by simp)]
    intro h0
    refine hq (funext fun r => Fin.ext ?_)
    have := Finset.sum_eq_zero_iff.1 h0.symm r (Finset.mem_univ r)
    have := (q r).isLt
    simp only [Fin.val_last]
    omega
  have hprod : ∀ (b : Fin 2 → Bool) (q : Fin 2 → Fin (1 + 1)), kernelsProduct
      (combinedKernel (fun _ : Fin 1 => 0) (fun _ => γ) (∅ : Set N) b (fun r => 1 - (q r : ℕ))
        fun _ => 1)
      (combinedKernel (fun _ : Fin 1 => 2) (fun _ => δ) (∅ : Set N)ᶜ (fun a => !b a)
        (fun r => 1 - ((q r).rev : ℕ)) fun _ => 1) x y w = (partsIndicator (∅ : Set N) b y : ℂ) *
      ((wedgeValue [(⟨0, blockPart (fun r => 1 - (q r : ℕ)) (γ y)⟩ : HomForm (PowerVector 1 2)),
        ⟨2, blockPart (fun r => (q r : ℕ)) (δ y)⟩] (fun r => (w r).2) : ℝ) : ℂ) := fun b q => by
    rw [hrev, kernelsProduct_combinedKernel (∅ : Set N) b _ _ fun r => by
      have := (q r).isLt; omega]
    simp
  have hlast := (Fintype.sum_eq_single _ hzero).symm.trans
    (wedgeValue_pair_blockPart (γ y) (δ y) fun r => (w r).2)
  simp only [hprod]
  rw [Fintype.sum_eq_single (fun _ => false) fun b hb => ?_,
    Fintype.sum_eq_single (fun _ => Fin.last 1) fun q hq => ?_, hlast, pairingSign_last,
    partsIndicator_of_mem fun _ => notMem_empty _, Complex.ofReal_one, one_mul, neg_one_mul]
  · rw [hzero q hq, Complex.ofReal_zero, mul_zero, mul_zero]
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 hb
    rw [partsIndicator_of_notMem fun h => by simpa [Bool.eq_true_of_not_eq_false ha] using h a]
    simp

/-- **Two functionals with principal kernels and no pairing**: on every closed curve that is not
empty the product of some integrable kernels of two functionals of two fields is not integrable. -/
theorem exists_isPrincipalKernel_forall_not_isDegreePairing [Nonempty N] [Fintype ι] [Nonempty ι]
    (oN : Manifold.Orientation (𝓡 1) N) :
    ∃ (F : List (boundarySpace 1 N ι (∅ : Set N)).Point → LaurentSeries ℂ)
      (G : List (boundarySpace 1 N ι (∅ : Set N)ᶜ).Point → LaurentSeries ℂ),
      ((∀ l, ∃ a, F l = HahnSeries.C a) ∧ ∀ l, ∃ a, G l = HahnSeries.C a) ∧
      (∀ (k : ℕ) (b : Fin k → Bool) (i : Fin k → ι) (q : Fin k → Fin (1 + 1)),
        (∃ κ, IsPrincipalKernel (∅ : Set N) oN F b i q 0 κ) ∧
          ∃ κ, IsPrincipalKernel (∅ : Set N)ᶜ oN G b i q 0 κ) ∧
      ∀ z, ¬ IsDegreePairing (∅ : Set N) oN F G z := by
  obtain ⟨p⟩ := ‹Nonempty N›
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨θ, hθ, hθ1⟩ := exists_lineForm p
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction (𝓡 1) p) := inferInstance
  have hL0 : ∀ j ∈ ([] : List (PlacedForm 1 2 N)), IsSmoothForm (𝓡 1) j.2.2 := by simp
  have hL : ∀ j ∈ linePair θ, IsSmoothForm (𝓡 1) j.2.2 := fun j hj => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hj
    exact hθ
  set γ := rootForm f [] 0
  set δ := rootForm f (linePair θ) 2
  have hF := fun (b : Fin 2 → Bool) (i : Fin 2 → ι) q =>
    exists_isPrincipalKernel_twoFieldFunctional (aPart := (∅ : Set N)) isClopen_empty
      (isSmooth_rootForm f hL0 0)
      (fun q β hβ => isConfigurationIntegrable_rootForm oN f hL0 rfl q β hβ) b i q
  have hG := fun (b : Fin 2 → Bool) (i : Fin 2 → ι) q =>
    exists_isPrincipalKernel_twoFieldFunctional (aPart := (∅ : Set N)ᶜ) isClopen_empty.compl
      (isSmooth_rootForm f hL 2)
      (fun q β hβ => isConfigurationIntegrable_rootForm oN f hL (by simp) q β hβ) b i q
  refine ⟨twoFieldFunctional oN γ, twoFieldFunctional oN δ,
    ⟨exists_twoFieldFunctional_eq oN γ, exists_twoFieldFunctional_eq oN δ⟩, fun k b i q => ?_,
    fun z hz => ?_⟩
  · by_cases hk : k = 2
    · subst hk
      exact ⟨⟨_, hF b i q⟩, _, hG b i q⟩
    · exact ⟨⟨_, PrincipalKernel.isPrincipalKernel_zero fun β _ => by
          rw [twoFieldFunctional_of_length_ne oN γ (by simpa using hk), HahnSeries.coeff_zero]⟩, _,
        PrincipalKernel.isPrincipalKernel_zero fun β _ => by
          rw [twoFieldFunctional_of_length_ne oN δ (by simpa using hk), HahnSeries.coeff_zero]⟩
  obtain ⟨κ, κ', hk, hint, -⟩ := hz 2
  have key : ∀ (x : Fin 0 → Empty) {y : Fin 2 → N}
      (w : Fin (0 * (1 + 1) + 2 * 1) → ConfigurationVector 1 0 2), Injective y →
      ∑ b : Fin 2 → Bool, ∑ q : Fin 2 → Fin (1 + 1), pairingSign 1 b q *
          kernelsProduct (κ b (fun _ => i₀) q 0) (κ' b (fun _ => i₀) q 0) x y w =
        ((-1 * inverseRoot f y ^ 2 * wedgeValue (placedForms (linePair θ) y) fun r => (w r).2 : ℝ) :
          ℂ) := fun x y w hy => by
    refine (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ =>
      congrArg (_ * ·) (PrincipalKernel.kernelsProduct_eq_of_injective isClopen_empty
        (hk b _ q 0).1 (hF b _ q) (hk b _ q 0).2 (hG _ _ _) x hy w)).trans
      ((sum_pairingSign_combinedKernel γ δ x y w).trans ?_)
    have h1 : γ y ![] = inverseRoot f y := by
      show inverseRoot f y * wedgeForm 0 (placedForms [] y) ![] = _
      rw [wedgeForm_apply, placedForms, List.map_nil, wedgeValue_nil_no_vectors, mul_one]
    have h2 : wedgeValue [(⟨2, δ y⟩ : HomForm (PowerVector 1 2))] (fun r => (w r).2) =
        inverseRoot f y * wedgeValue (placedForms (linePair θ) y) fun r => (w r).2 := by
      have h := wedgeValue_append_wedgeForm (placedForms (linePair θ) y) (M := 2)
        (by rw [placedForms, degreeSum_map]; simp) [] fun r => (w r).2
      exact (_root_.BVBFV.wedgeValue_smul [] [] (inverseRoot f y) _ _).trans (congrArg (_ * ·) h)
    rw [wedgeValue_cons_scalar, h1, h2, ← Complex.ofReal_neg]
    congr 1
    ring
  exact not_isConfigurationIntegrable_inverseRoot_sq oN f hθ1 (c := -1) (by norm_num)
    ⟨(hint (fun _ => i₀) 0 0).1.congr fun x _ _ hy _ w => (key x w hy).symm,
      fun c e => IntegrableOn.congr_fun ((hint (fun _ => i₀) 0 0).2 c e)
        (fun u hu => congrArg (_ * ·) (key _ _ hu.2.2.2)) measurableSet_target⟩

end Singular

end QuantisationTheory.BVBFV

end
