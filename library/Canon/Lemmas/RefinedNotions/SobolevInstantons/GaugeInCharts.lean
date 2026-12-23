/-
Gauge transformations over the orbifold of a bifold with ends, in its charts.
-/
import Canon.Lemmas.RefinedNotions.SobolevInstantons.ChartLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormComponents

/-!
# Limits of gauge transformations over a bifold with ends

The gauge transformations over the orbifold of a bifold with ends are unit quaternions in the charts
of the bifold.  If smooth ones converge near each point, and the transforms of a smooth connection
tend to a form there, so do the quaternions and the connections in the charts.

## Main results

* `RefinedNotions.exists_isUnitSection_read`: smooth gauge transformations in the charts.
* `RefinedNotions.tendsto_read`, `RefinedNotions.exists_norm_le_read`: one-forms in the charts.
* `RefinedNotions.exists_isLimitSectionAt`: limits of gauge transformations.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.Excision.ParallelFrame (conjTurn spinCLM)
open FurtherProofs.InstantonKnot (formMap)
open GaugeAnalysis.ConvexCharts (inv_spec)
open FurtherProofs.InstantonKnot.Official (formValue_apply mem_baseChart quaternionTurn)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace RefinedNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ) {B C : FrameOneForm A}

/-- The values of a unit section at the chosen points. -/
theorem quaternionTurn_turnChosen {q : A.Index → Coord 4 → ℍ[ℝ]} (hq : IsUnitSection P q)
    {i : A.Index} {x : Coord 4} (hx : x ∈ A.domain i) :
    quaternionTurn (turnChosen P i x) (q i x) = toGauge q (A.chart i x) := by
  obtain ⟨U, h, hh, hU, hx', hhx⟩ := exists_isFrameChange_toChosen P hx
  rw [← hhx, hq.turn_of_isFrameChange hh hU, hx']
  rfl

/-- **Smooth gauge transformations** over the orbifold are unit sections. -/
theorem exists_isUnitSection_read {u : Bifold A → ℍ[ℝ]} (hu : u ∈ m.bundle.gaugeGroup)
    (hC : P.IsConnection C) : ∃ (q : A.Index → Coord 4 → ℍ[ℝ]) (B : FrameOneForm A),
      IsUnitSection P q ∧ P.IsConnection B ∧ Carries (fun i x => conjTurn (q i x)) C B ∧
        (∀ x, toGauge q x = m.turn x (u x)⁻¹) ∧
          m.read (B - m.form) = m.bundle.gaugeTransform u (m.read (C - m.form)) := by
  have hu' := QuaternionBundle.inv_mem_gaugeGroup hu
  have hs := m.isBundleMap.symm m.isIsometry.isPositive
  obtain ⟨q, hq, hqu⟩ := exists_isUnitSection_of_mem_gaugeGroup g ho hA m.isConnection
    (u := fun x => m.turn x (u x)⁻¹) ⟨MetricBundle.isSmooth_iff.2 fun x =>
      hs.isSmoothAt_comp (mem_univ x) (hu'.1.isSmoothAt x), fun x => by simp [hu.2 x]⟩
  have hB := isConnection_carriedForm hq.isBundleIso hC
  have hc := carries_carriedForm (B := C) hq.isBundleIso
  have h1 := hq.gaugeTransform_toGauge g ho hA m.isConnection hC hB hc
  refine ⟨q, _, hq, hB, hc, congrFun hqu, ?_⟩
  set B' := carriedForm (fun i x => conjTurn (q i x)) C
  have hg := hq.toGauge_mem_gaugeGroup g ho hA m.isConnection
  have h2 : m.bundle.gaugeTransform (fun x => (u x)⁻¹) (m.read (B' - m.form)) =
      m.read (C - m.form) := by
    have h3 : (fun x => (u x)⁻¹) = fun x => (m.turn x).symm (toGauge q x) := funext fun x => by
      rw [hqu, LinearIsometryEquiv.symm_apply_apply]
    rw [h3]
    funext x
    have h4 := m.isBundleMap.gaugeTransform_eq (A := toForm g hA (B' - m.form)) (mem_univ x)
      (hg.1.isDiffAt x) (QuaternionBundle.ne_zero_of_mem_gaugeGroup hg x)
    simp only [Pi.zero_apply, add_zero, OpenPartialHomeomorph.refl_apply, h1] at h4
    exact h4
  have h3 : ((fun x => (u x)⁻¹) * u) = 1 :=
    funext fun x => inv_mul_cancel₀ (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x)
  rw [← h2, ← QuaternionBundle.gaugeTransform_mul hu' hu, h3, QuaternionBundle.gaugeTransform_one]

/-- Pointwise limits of one-forms over the orbifold. -/
theorem tendsto_read {φ : ℕ → FrameOneForm A}
    (h : ∀ i, ∀ x ∈ A.domain i, Tendsto (fun k => φ k i x) atTop (𝓝 (B i x))) (x : Bifold A) :
    Tendsto (fun k => m.read (φ k) x) atTop (𝓝 (m.read B x)) := by
  refine ((formMap (m.matrix x) ((m.turn x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).continuous.tendsto _).comp ?_
  refine ((PiLp.continuous_toLp 2 fun _ : Fin 4 => ℍ[ℝ]).tendsto _).comp
    (tendsto_pi_nhds.2 fun j => (spinCLM.continuous.tendsto _).comp ?_)
  simp only [formValue_apply]
  refine tendsto_finsetSum _ fun μ _ => Tendsto.const_smul ?_ _
  exact tendsto_pi_nhds.1 (h _ _ (inv_spec (mem_baseChart (I := 𝓘(ℝ, Coord 4)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (lift x : Over A))).1) μ

/-- One-forms on the bifold are bounded by their values over the orbifold. -/
theorem exists_norm_le_read {i : A.Index} {x : Coord 4} (hx : x ∈ A.domain i) :
    ∃ O ∈ 𝓝 x, ∃ K : ℝ, ∀ b, P.IsOneForm b → ∀ y ∈ O,
      ‖b i y‖ ≤ K * ‖m.read b (A.chart i y : Bifold A)‖ := by
  obtain ⟨Φ, k, U, L, L', hU, hxU, -, -, hL, -, h⟩ := (m.isReadAt_read hx).exists_isOpen 0
  have h1 : ContinuousAt (fun y => ‖L y‖) x :=
    (hL.continuousOn.continuousAt (hU.mem_nhds hxU)).norm
  refine ⟨_, inter_mem (hU.mem_nhds hxU) (h1.eventually_lt continuousAt_const
    (lt_add_one _)), ‖L x‖ + 1, fun b hb y hy => ?_⟩
  obtain ⟨h2, h3⟩ := h y hy.1
  have h4 : b i y = L y (m.bundle.forms.cover.read k (m.read b ∘ proj) (Φ y)) := (h3 ⟨b, hb⟩).1
  rw [h4]
  refine ((L y).le_opNorm _).trans (mul_le_mul (le_of_lt hy.2) (le_of_eq ?_) (norm_nonneg _)
    (by positivity))
  exact (LinearIsometryEquiv.norm_map _ _).trans (congrArg (fun p => ‖m.read b p‖) h2)

/-- **Limits of gauge transformations** over the orbifold are limits of unit sections. -/
theorem exists_isLimitSectionAt (hC : P.IsConnection C) {φ : ℕ → FrameOneForm A}
    (hφ : ∀ k, P.IsOneForm (φ k))
    (hφB : ∀ i, ∀ x ∈ A.domain i, Tendsto (fun k => φ k i x) atTop (𝓝 ((B - C) i x)))
    {v : Bifold A → ℍ[ℝ]} (hv : ∀ x, ∃ u : ℕ → Bifold A → ℍ[ℝ], (∀ k, u k ∈ m.bundle.gaugeGroup) ∧
      ∃ O ∈ 𝓝 x, TendstoUniformlyOn u v atTop O ∧
        TendstoUniformlyOn (fun k => m.bundle.gaugeTransform (u k) (m.read (C - m.form)))
          (m.read (B - m.form)) atTop O) :
    ∃ q, ∀ x, IsLimitSectionAt P C B q x := by
  refine ⟨fun i x => (quaternionTurn (turnChosen P i x)).symm
    (m.turn (A.chart i x) (v (A.chart i x))⁻¹), fun x => ?_⟩
  obtain ⟨u, hu, O, hO, h1, h2⟩ := hv x
  choose p D hp hD hpD hpu hDu using fun k => exists_isUnitSection_read m (hu k) hC
  refine ⟨p, D, hp, hpD, fun i z hz hzx => ?_⟩
  subst hzx
  obtain ⟨O', hO', K, hK⟩ := exists_norm_le_read m hz
  have hc : A.chart i ⁻¹' O ∈ 𝓝 z := (A.continuousOn_chart i).continuousAt
    ((A.isOpen_domain i).mem_nhds hz) hO
  have hn {x : Bifold A} (hx : x ∈ O) : ‖v x‖ = 1 := tendsto_nhds_unique (h1.tendsto_at hx).norm
    (by simp only [(hu _).2]; exact tendsto_const_nhds)
  have hr (k : ℕ) (x : Bifold A) : m.read (B - D k) x = m.read (B - m.form) x -
      m.bundle.gaugeTransform (u k) (m.read (C - m.form)) x := by
    rw [← hDu, ← sub_sub_sub_cancel_right B (D k) m.form]
    simp [BifoldEnds.Model.read, toForm_sub]
  refine ⟨_, inter_mem hO' (inter_mem ((A.isOpen_domain i).mem_nhds hz) hc), ?_, ?_⟩
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 ε hε] with k hk y hy
    refine (le_of_eq ?_).trans_lt (hk _ hy.2.2)
    have h3 : p k i y = (quaternionTurn (turnChosen P i y)).symm
        (m.turn (A.chart i y) (u k (A.chart i y))⁻¹) :=
      (LinearIsometryEquiv.symm_apply_apply _ _).symm.trans (congrArg _
        ((quaternionTurn_turnChosen (hp k) hy.2.1).trans (hpu k _)))
    have h4 (a b : ℍ[ℝ]) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : dist a⁻¹ b⁻¹ = dist a b := by
      rw [dist_inv_inv₀ (norm_ne_zero_iff.1 (by simp [ha])) (norm_ne_zero_iff.1 (by simp [hb])), ha,
        hb, one_mul, div_one]
    exact (congrArg _ h3).trans ((LinearIsometryEquiv.dist_map _ _ _).trans
      ((LinearIsometryEquiv.dist_map _ _ _).trans (h4 _ _ (hn hy.2.2) ((hu k).2 _))))
  · have h3 (k : ℕ) {y : Coord 4} (hy : y ∈ O') (hyi : y ∈ A.domain i) : ‖B i y - D k i y‖ ≤
        K * ‖m.read (B - m.form) (A.chart i y : Bifold A) -
          m.bundle.gaugeTransform (u k) (m.read (C - m.form)) (A.chart i y : Bifold A)‖ := by
      have h4 (j : A.Index) (x : Coord 4) (hx : x ∈ A.domain j) :
          Tendsto (fun n => (φ n + (C - D k)) j x) atTop (𝓝 ((B - D k) j x)) :=
        (congrArg 𝓝 (sub_add_sub_cancel (B j x) (C j x) (D k j x))).le.trans' <|
          (hφB j x hx).add_const ((C - D k) j x)
      refine (le_of_tendsto_of_tendsto' (h4 i y hyi).norm (((tendsto_read m h4 _).norm).const_mul K)
        fun n => hK _ (isOneForm_add (hφ n) (isOneForm_sub hC (hD k))) y hy).trans_eq ?_
      exact congrArg (fun p => K * ‖p‖) (hr k _)
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h2 (ε / (|K| + 1)) (by positivity)]
      with k hk y hy
    have h4 := hk _ hy.2.2
    rw [dist_eq_norm] at h4 ⊢
    refine (h3 k hy.1 hy.2.1).trans_lt (((le_abs_self _).trans_eq (abs_mul _ _)).trans_lt ?_)
    rw [lt_div_iff₀ (by positivity)] at h4
    rw [abs_norm]
    linarith [norm_nonneg (m.read (B - m.form) (A.chart i y : Bifold A) -
      m.bundle.gaugeTransform (u k) (m.read (C - m.form)) (A.chart i y : Bifold A))]

end RefinedNotions
