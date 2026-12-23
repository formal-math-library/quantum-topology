/-
A shrinking round neck in a closed three-manifold.
-/
import Canon.Lemmas.Published5.ShrinkingCylinder
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Riemannian.RicciFlow
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# A shrinking neck in a closed manifold

The product of the two-sphere and the circle of length `T` is the quotient of `ℝ³` without the
origin by the dilation by `exp T`. Since dilations are isometries of the shrinking cylinder, this is
a Ricci flow on the product. Its necks are as long as one likes.

* `Published5.ShrinkingNeck.chart T a`: the coordinates of the product in which the distance from
  the origin lies between `exp a` and `exp (a + T)`.
* `Published5.ShrinkingNeck.metric T s`: the metric of the product at the time `s`.
* `Published5.exists_isRicciFlowOn_shrinkingCylinder`: a Ricci flow on a closed three-manifold with
  a neck of a given length that is the shrinking cylinder.
-/

open Filter Metric Set
open scoped ContDiff Manifold Topology
open Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Published5

open RicciSurgery

namespace ShrinkingNeck

/-- The polar coordinates `(v, t) ↦ exp t • v` of the punctured space. -/
noncomputable def polar : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
    (EuclideanSpace ℝ (Fin 3)) :=
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    (((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd _).symm).isOpenEmbedding).toOpenPartialHomeomorph

/-- The value of the polar coordinates. -/
theorem polar_apply (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    polar p = Real.exp p.2 • (p.1 : EuclideanSpace ℝ (Fin 3)) := by
  simp [polar]

/-- The polar coordinates reach every point but the origin. -/
theorem polar_target : polar.target = {0}ᶜ := by
  ext y
  simp [polar, range_comp]

/-- Every point but the origin is given by its polar coordinates. -/
theorem polar_symm_apply {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) : polar (polar.symm y) = y :=
  polar.right_inv (by rwa [polar_target])

/-- The second polar coordinate is the logarithm of the distance from the origin. -/
theorem exp_polar_symm {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    Real.exp (polar.symm y).2 = ‖y‖ := by
  conv_rhs => rw [← polar_symm_apply hy, polar_apply, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_eq_abs, Real.abs_exp]

/-- Dilations are translations in polar coordinates. -/
theorem polar_symm_smul (r : ℝ) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    polar.symm (Real.exp r • y) = ((polar.symm y).1, (polar.symm y).2 + r) := by
  have h : Real.exp r • y = polar ((polar.symm y).1, (polar.symm y).2 + r) := by
    rw [polar_apply, add_comm, Real.exp_add, mul_smul, ← polar_apply, polar_symm_apply hy]
  rw [h]
  exact polar.left_inv trivial

variable (T : ℝ) [Fact (0 < T)]

/-- The coordinates of the product of the sphere and the circle of length `T` in which the distance
from the origin lies between `exp a` and `exp (a + T)`. -/
noncomputable def chart (a : ℝ) :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T)
      (EuclideanSpace ℝ (Fin 3)) :=
  ((OpenPartialHomeomorph.refl _).prod (AddCircle.openPartialHomeomorphCoe T a)).symm.trans polar

/-- The target of the coordinates is a shell. -/
theorem chart_target (a : ℝ) :
    (chart T a).target = {y | Real.exp a < ‖y‖ ∧ ‖y‖ < Real.exp (a + T)} := by
  ext y
  have h : y ∈ (chart T a).target ↔ y ∈ polar.target ∧ (polar.symm y).2 ∈ Ioo a (a + T) := by
    simp [chart]
  rw [h, polar_target, mem_ofPred_eq]
  by_cases hy : y = 0
  · simp [hy, (Real.exp_pos a).le]
  · simp [← exp_polar_symm hy, hy]

/-- The coordinates cover the product. -/
theorem exists_mem_chart_source (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T) :
    ∃ a, x ∈ (chart T a).source := by
  obtain ⟨v, t⟩ := x
  induction t using QuotientAddGroup.induction_on with | H t => ?_
  have hT : 0 < T := Fact.out
  have h : ((T / 2 : ℝ) : AddCircle T) ≠ 0 := fun h => by
    rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨by linarith, by linarith⟩] at h
    linarith
  refine ⟨t - T / 2, ?_⟩
  simpa [chart, polar, eq_comm (a := (t : AddCircle T))] using h

variable {T} {a b s : ℝ} {y : EuclideanSpace ℝ (Fin 3)}

/-- No point of the product has the origin as its coordinates. -/
theorem ne_zero_of_mem_chart_target (hy : y ∈ (chart T a).target) : y ≠ 0 := by
  rw [chart_target] at hy
  exact norm_pos_iff.1 ((Real.exp_pos a).trans hy.1)

/-- Near each point the changes of coordinates are dilations. -/
theorem exists_eventually_eq_smul (hy : y ∈ (chart T a).target)
    (hy' : (chart T a).symm y ∈ (chart T b).source) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ z in 𝓝 y, chart T b ((chart T a).symm z) = c • z := by
  have hsymm (a : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
      (chart T a).symm z = ((polar.symm z).1, ((polar.symm z).2 : AddCircle T)) := rfl
  have hy0 := ne_zero_of_mem_chart_target hy
  obtain ⟨w, hw, h1⟩ : ∃ w ∈ (chart T b).target, (chart T b).symm w = (chart T a).symm y :=
    ⟨_, (chart T b).map_source hy', (chart T b).left_inv hy'⟩
  rw [hsymm, hsymm, Prod.mk.injEq] at h1
  set r := (polar.symm w).2 - (polar.symm y).2 with hr
  have hrw : Real.exp r • y = w := by
    rw [← polar_symm_apply (smul_ne_zero (Real.exp_pos r).ne' hy0), polar_symm_smul r hy0, hr,
      add_sub_cancel, ← h1.1, polar_symm_apply (ne_zero_of_mem_chart_target hw)]
  refine ⟨Real.exp r, (Real.exp_pos r).ne', ?_⟩
  filter_upwards [isOpen_ne.mem_nhds hy0, (continuous_const_smul (Real.exp r)).continuousAt
    ((chart T b).open_target.mem_nhds (hrw.symm ▸ hw))] with z hz hz'
  have h2 : (chart T a).symm z = (chart T b).symm (Real.exp r • z) := by
    rw [hsymm, hsymm, polar_symm_smul r hz, hr]
    simp [h1.2]
  rw [h2, (chart T b).right_inv hz']

/-- The product of the sphere and the circle with the atlas of these coordinates. -/
noncomputable local instance : ChartedSpace (EuclideanSpace ℝ (Fin 3))
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T) :=
  LocalModels.chartedSpace (chart T) (exists_mem_chart_source T)

local instance : IsManifold (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T) :=
  LocalModels.isManifold_chartedSpace _ _ fun a b y hy => by
    obtain ⟨c, -, hc⟩ := exists_eventually_eq_smul (a := a) (b := b) hy.1 hy.2
    exact ((contDiff_const_smul c).contDiffAt.congr_of_eventuallyEq hc).contDiffWithinAt

/-- The changes of coordinates are isometries of the shrinking cylinder. -/
theorem isLocalMetric (hs : s ≤ 0) : LocalModels.IsLocalMetric
    (X := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T) fun _ => shrinkingCylinder s where
  contDiffOn := by
    rintro _ ⟨a, rfl⟩
    exact (isMetricOn_shrinkingCylinder hs).contDiffOn.mono fun y => ne_zero_of_mem_chart_target
  symm _ _ y _ := (isMetricOn_shrinkingCylinder hs).symm y
  pos := by
    rintro _ ⟨a, rfl⟩ y hy
    exact (isMetricOn_shrinkingCylinder hs).pos y (ne_zero_of_mem_chart_target hy)
  compat := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ x hx hx' u v
    obtain ⟨c, hc, h⟩ := exists_eventually_eq_smul (b := b) ((chart T a).map_source hx)
      (by rwa [(chart T a).left_inv hx])
    have h1 := h.self_of_nhds
    rw [(chart T a).left_inv hx] at h1
    have h2 : fderiv ℝ (chart T b ∘ (chart T a).symm) (chart T a x) =
        c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (EventuallyEq.fderiv_eq h).trans (c • ContinuousLinearMap.id ℝ _).fderiv
    rw [h1, h2]
    exact (shrinkingCylinder_smul hc s _ u v).symm

variable (T) in
/-- The shrinking cylinder on the product of the sphere and the circle of length `T`, at the time
`s`. It stays the same after the time `0`. -/
noncomputable def metric (s : ℝ) :
    RiemannianMetric 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T) :=
  LocalModels.metric (isLocalMetric (T := T) (min_le_right s 0))

/-- In the coordinates the metric is the shrinking cylinder. -/
theorem chartMetric_metric (hs : s ≤ 0) (hy : y ∈ (chart T a).target) :
    chartMetric (metric T s).inner (chart T a) y = shrinkingCylinder s y := by
  rw [metric, (isLocalMetric (min_le_right s 0)).chartMetric_metric (mem_range_self a) hy,
    min_eq_left hs]

/-- The metrics are a Ricci flow. -/
theorem isRicciFlowOn : IsRicciFlowOn (metric T) (Icc (-1) 0) where
  ordConnected := ordConnected_Icc
  nontrivial := nontrivial_of_mem_mem_ne (left_mem_Icc.2 (by norm_num))
    (right_mem_Icc.2 (by norm_num)) (by norm_num)
  contDiffOn_chartMetric := by
    rintro _ ⟨a, rfl⟩
    exact (contDiffOn_shrinkingCylinder.mono (prod_mono (subset_univ _) fun y =>
      ne_zero_of_mem_chart_target)).congr fun p hp => chartMetric_metric hp.1.2 hp.2
  derivWithin_inner t ht x v w := by
    obtain ⟨a, ha⟩ := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
    have hy := (chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source (mem_chart_source _ x)
    have hy0 : chartAt (EuclideanSpace ℝ (Fin 3)) x x ≠ 0 :=
      ne_zero_of_mem_chart_target (a := a) (by rwa [ha])
    have hi : ∀ r ∈ Icc (-1) 0, (metric T r).inner x v w =
        shrinkingCylinder r (chartAt (EuclideanSpace ℝ (Fin 3)) x x) v w := fun r hr => by
      show shrinkingCylinder (min r 0) _ v w = _
      rw [min_eq_left hr.2]
    have hric : ricciTensor (metric T t) x v w =
        ricci (shrinkingCylinder t) (chartAt (EuclideanSpace ℝ (Fin 3)) x x) v w :=
      Neck.ricci_congr (isMetricOn_chartMetric _ (chart_mem_atlas _ x))
        (isMetricOn_shrinkingCylinder ht.2) hy hy0 (Filter.eventually_of_mem
          ((chartAt (EuclideanSpace ℝ (Fin 3)) x).open_target.mem_nhds hy) fun z hz => by
            rw [← ha] at hz ⊢
            exact chartMetric_metric ht.2 hz) v w
    rw [hric, derivWithin_congr hi (hi t ht)]
    exact (hasDerivAt_shrinkingCylinder ht.2 hy0 v w).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num) t ht)

/-- **A shrinking neck in a closed manifold:** for every `ℓ > 1` there is a Ricci flow on a closed
three-manifold that is, in suitable coordinates with values in the shell between the radii `ℓ⁻¹` and
`ℓ`, the shrinking cylinder. -/
theorem _root_.Published5.exists_isRicciFlowOn_shrinkingCylinder {ℓ : ℝ} (hℓ : 1 < ℓ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (g : ℝ → RiemannianMetric 3 M), IsRicciFlowOn g (Icc (-1) 0) ∧
        ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, e.target = ball 0 ℓ \ closedBall 0 ℓ⁻¹ ∧
          ∀ s ∈ Icc (-1) 0, ∀ y ∈ e.target,
            chartMetric (g s).inner e y = shrinkingCylinder s y := by
  have hlog := Real.log_pos hℓ
  have : Fact (0 < 2 * Real.log ℓ) := ⟨by positivity⟩
  refine ⟨_, _, inferInstance, inferInstance, _, inferInstance, metric (2 * Real.log ℓ),
    isRicciFlowOn, chart (2 * Real.log ℓ) (-Real.log ℓ), IsManifold.subset_maximalAtlas ⟨_, rfl⟩,
    ?_, fun s hs y => chartMetric_metric hs.2⟩
  rw [chart_target, Real.exp_neg, Real.exp_log (by linarith),
    show -Real.log ℓ + 2 * Real.log ℓ = Real.log ℓ by ring, Real.exp_log (by linarith)]
  ext y
  simp [and_comm]

end ShrinkingNeck

end Published5
