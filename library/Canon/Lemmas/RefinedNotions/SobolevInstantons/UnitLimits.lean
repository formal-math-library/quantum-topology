/-
Gauge transformations of class `L²₂` over orbifolds as uniform limits.
-/
import Canon.Lemmas.RefinedNotions.SobolevInstantons.SmoothLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.NearIdentity
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Defect
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Partition
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.DefectForm
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.GaugeClass

/-!
# Weak gauge transformations as uniform limits

A weak gauge transformation over an orbifold of dimension four which carries a smooth connection to
a continuous one of class `L²₄` is near each point a uniform limit of smooth gauge transformations,
and the connections to which these carry the given one have the limit that one expects.

## Main result

* `RefinedNotions.exists_gauge_tendsto`: the limits.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.Orbifold FurtherProofs.Orbifold.QuaternionBundle
open FurtherProofs.InstantonKnot.QuaternionBundle (norm_le_mul_norm)

noncomputable section

namespace RefinedNotions

/-- A bound which holds almost everywhere on an open set. -/
private theorem le_of_ae_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    [μ.IsOpenPosMeasure] {O : Set X} (hO : IsOpen O) {f : X → ℝ} (hf : ContinuousOn f O) {c : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ O → f x ≤ c) {x : X} (hx : x ∈ O) : f x ≤ c := by
  by_contra hc
  have h1 : IsOpen (O ∩ f ⁻¹' Ioi c) := hf.isOpen_inter_preimage hO isOpen_Ioi
  refine (h1.measure_pos μ ⟨x, hx, not_le.1 hc⟩).ne' (measure_mono_null (fun y hy => ?_)
    (ae_iff.1 h))
  exact fun h2 => not_lt.2 (h2 hy.1) hy.2

/-- No convex combination of one and of a quaternion of length near one is zero if this is not near
minus one. -/
private theorem combination_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : ℍ[ℝ]}
    (hq : |‖q‖ - 1| ≤ 1 / 8) (hq' : 5 / 8 ≤ ‖1 + q‖) : (1 - t) • (1 : ℍ[ℝ]) + t • q ≠ 0 := by
  intro h
  have h1 : t • q = -((1 - t) • (1 : ℍ[ℝ])) := eq_neg_of_add_eq_zero_right h
  have h2 : t * ‖q‖ = 1 - t := by
    have := congrArg norm h1
    rwa [norm_neg, norm_smul, norm_smul, norm_one, mul_one, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.2 ht.2)] at this
  have h3 : t * ‖1 + q‖ = |2 * t - 1| := by
    have : t • (1 + q) = (2 * t - 1) • (1 : ℍ[ℝ]) := by
      rw [smul_add, h1]
      module
    have := congrArg norm this
    rwa [norm_smul, norm_smul, norm_one, mul_one, Real.norm_of_nonneg ht.1, Real.norm_eq_abs]
      at this
  rw [abs_le] at hq
  have h4 : 8 / 17 ≤ t := by nlinarith
  have h5 : t ≤ 8 / 15 := by nlinarith
  have h6 : |2 * t - 1| ≤ 1 / 15 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}

/-- A continuous section is bounded near each point. -/
private theorem IsContinuousSection.exists_norm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {f : X → V}
    (hf : IsContinuousSection F f) (x : X) : ∃ C, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C := by
  obtain ⟨w, hw, O, hO, h⟩ := hf x
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 h 1 one_pos).exists
  refine ⟨‖w k x‖ + 2, ?_⟩
  filter_upwards [hO, (hw k).continuous_norm.continuousAt.eventually_lt_const
    (lt_add_one ‖w k x‖)] with y hy h1
  have h2 := hk y hy
  rw [dist_eq_norm] at h2
  linarith [norm_sub_norm_le (f y) (w k y)]

/-- The defects of two forms. -/
private theorem norm_defect_sub_le (A B B' : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (f : X → ℍ[ℝ])
    (x : X) : ‖F.defect A B f x - F.defect A B' f x‖ ≤ ‖f x‖ * ‖B' x - B x‖ := by
  refine norm_le_mul_norm (norm_nonneg _) fun i => ?_
  rw [PiLp.sub_apply, defect_apply, defect_apply, sub_sub_sub_cancel_left, ← mul_sub, norm_mul,
    PiLp.sub_apply]

/-- The defect of a section which is close to one that carries `A` to `B`. -/
private theorem norm_defect_le {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : X → ℍ[ℝ]} {x : X}
    {q : ℍ[ℝ]} {b : PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : ∀ i, b i = q * B x i - A x i * q) :
    ‖F.defect A B f x‖ ≤ ‖F.gradient f x - b‖ + ‖f x - q‖ * ‖A x‖ + ‖f x - q‖ * ‖B x‖ := by
  set P : PiLp 2 fun _ : Fin n => ℍ[ℝ] := WithLp.toLp 2 fun i => A x i * (f x - q)
  set Q : PiLp 2 fun _ : Fin n => ℍ[ℝ] := WithLp.toLp 2 fun i => (f x - q) * B x i
  have h1 : F.defect A B f x = F.gradient f x - b + P - Q := PiLp.ext fun i => by
    simp only [defect_apply, PiLp.sub_apply, PiLp.add_apply, MetricBundle.gradient_apply, h, P, Q]
    noncomm_ring
  rw [h1]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · exact norm_le_mul_norm (norm_nonneg _) fun i => (norm_mul _ _).trans_le (mul_comm _ _).le
  · exact norm_le_mul_norm (norm_nonneg _) fun i => (norm_mul _ _).le

variable [I.Boundaryless] [T2Space X]

/-- Sections of length near one which are close to each other near a point agree there, after
division by their length, with gauge transformations. -/
private theorem exists_gaugeGroup_eq {w : ℕ → X → ℍ[ℝ]} (hw : ∀ k, F.IsSmooth (w k)) {x : X}
    {O : Set X} (hO : O ∈ 𝓝 x) (h1 : ∀ k, ∀ y ∈ O, |‖w k y‖ - 1| ≤ 1 / 8)
    (h2 : ∀ k, ∀ y ∈ O, ‖w k y - w 0 y‖ ≤ 1 / 8) : ∃ O' ⊆ O, IsOpen O' ∧ x ∈ O' ∧
      ∃ u : ℕ → X → ℍ[ℝ], (∀ k, u k ∈ F.gaugeGroup) ∧
        ∀ k, ∀ y ∈ O', u k y = ‖w k y‖⁻¹ • w k y := by
  obtain ⟨s, hs, hsx⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 1 ≤ ‖1 + s • w 0 x‖ := by
    by_contra! h
    have h3 := h 1 (.inl rfl)
    have h4 := h (-1) (.inr rfl)
    rw [one_smul] at h3
    rw [neg_one_smul, ← sub_eq_add_neg] at h4
    have h5 := parallelogram_law_with_norm ℝ (1 : ℍ[ℝ]) (w 0 x)
    rw [norm_one] at h5
    nlinarith [norm_nonneg (1 + w 0 x), norm_nonneg (1 - w 0 x), norm_nonneg (w 0 x)]
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsn : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hc : Continuous fun y => ‖1 + s • w 0 y‖ :=
    (isSmooth_one.add ((hw 0).const_smul s)).continuous_norm
  set t : Set X := interior O ∩ {y | 3 / 4 < ‖1 + s • w 0 y‖}
  have ht : IsOpen t := isOpen_interior.inter (isOpen_lt continuous_const hc)
  have hxt : x ∈ t := ⟨mem_interior_iff_mem_nhds.2 hO, by
    show 3 / 4 < ‖1 + s • w 0 x‖
    linarith⟩
  obtain ⟨χ, hχ, hχ1, hχ0, hχ01⟩ := exists_isSmoothFunction_one_nhds I (isClosed_singleton (x := x))
    (singleton_subset_iff.2 (ht.interior_eq.symm ▸ hxt))
  rw [nhdsSet_singleton] at hχ1
  set p : ℕ → X → ℍ[ℝ] := fun k y => (1 - χ y) • 1 + χ y • s • w k y
  have hp0 (k : ℕ) (y : X) : p k y ≠ 0 := by
    by_cases hy : y ∈ t
    · have h3 := h2 k y (interior_subset hy.1)
      refine combination_ne_zero (hχ01 y) ?_ ?_
      · rw [norm_smul, hsn, one_mul]
        exact h1 k y (interior_subset hy.1)
      · have h4 : ‖1 + s • w 0 y‖ ≤ ‖1 + s • w k y‖ + ‖w k y - w 0 y‖ := by
          have h5 : 1 + s • w 0 y = (1 + s • w k y) - s • (w k y - w 0 y) := by module
          rw [h5]
          refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_smul, hsn, one_mul]
        linarith [show 3 / 4 < ‖1 + s • w 0 y‖ from hy.2]
    · simp [p, hχ0 y hy]
  have hχ' : IsSmoothFunction I fun y => 1 - χ y := contMDiff_const.sub hχ
  have hp (k : ℕ) : F.IsSmooth (p k) :=
    (isSmooth_one.smul hχ').add (((hw k).const_smul s).smul hχ)
  refine ⟨interior (O ∩ {y | χ y = 1}), interior_subset.trans inter_subset_left, isOpen_interior,
    mem_interior_iff_mem_nhds.2 (inter_mem hO hχ1), fun k y => s • ‖p k y‖⁻¹ • p k y, fun k =>
      ⟨MetricBundle.IsSmooth.const_smul (MetricBundle.isSmooth_iff.2 fun y =>
        (isSmoothAt_inv_norm_smul ((hp k).isSmoothAt y) (hp0 k y)).2) s, fun y => ?_⟩,
      fun k y hy => ?_⟩
  · rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hp0 k y)),
      hsn, mul_one]
  · have h3 : χ y = 1 := (interior_subset hy).2
    have h4 : p k y = s • w k y := by simp [p, h3]
    show s • ‖p k y‖⁻¹ • p k y = _
    rw [h4, norm_smul, hsn, one_mul, smul_comm s, smul_smul s, hss, one_smul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {A A' : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {g : X → ℍ[ℝ]}

/-- **Weak gauge transformations** from a smooth connection to a continuous one of class `L²₄` are
near each point uniform limits of smooth ones, and so are the connections. -/
theorem exists_gauge_tendsto (hE : finrank ℝ E = 4) (hA : F.IsConnection A)
    (hA' : F.forms.MemLoc 4 A') (hA0 : ∀ x i, (A' x i).re = 0)
    (hc : IsContinuousSection F.forms A') (hg : F.IsWeakGauge A A' g) :
    ∃ v : X → ℍ[ℝ], ∀ x, ∃ u : ℕ → X → ℍ[ℝ], (∀ k, u k ∈ F.gaugeGroup) ∧ ∃ O ∈ 𝓝 x,
      TendstoUniformlyOn u v atTop O ∧
        TendstoUniformlyOn (fun k => F.gaugeTransform (u k) A) A' atTop O := by
  obtain ⟨v, b, hv, hb, h⟩ := exists_tendstoUniformlyOn (F := F.toMetricBundle)
    ((hg.memLoc hE hA.1 hA').of_le (by omega)) hg.isLocalJet
  refine ⟨v, fun x => ?_⟩
  obtain ⟨w, hw, O, hO, hwv, hwb⟩ := h x
  obtain ⟨a, ha, O₂, hO₂, haA⟩ := hc x
  obtain ⟨C, hC⟩ := hc.exists_norm_le x
  have hCA := hA.1.continuous_norm.continuousAt.eventually_lt_const (lt_add_one ‖A x‖)
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, ‖A y‖ ≤ M ∧ ‖A' y‖ ≤ M := by
    refine ⟨max C (‖A x‖ + 1), le_max_of_le_right (by positivity), ?_⟩
    filter_upwards [hC, hCA] with y h1 h2 using
      ⟨h2.le.trans (le_max_right _ _), h1.trans (le_max_left _ _)⟩
  obtain ⟨O₀, hO₀, hO₀o, hx⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hO hO₂) hM)
  -- the bounds of one section
  have key {η : ℝ} {k : ℕ} (hη : η ≤ 1)
      (hk : ∀ y ∈ O, dist (v y) (w k y) < η ∧ dist (b y) (F.gradient (w k) y) < η) :
      (∀ y ∈ O₀, |‖w k y‖ - 1| ≤ η) ∧ ∀ y ∈ O₀, ‖F.defect A A' (w k) y‖ ≤ (1 + 2 * M) * η := by
    have h1 (y) (hy : y ∈ O₀) : |‖w k y‖ - 1| ≤ η := by
      refine le_of_ae_le (μ := T.volume) (f := fun y => |‖w k y‖ - 1|) hO₀o
        (((hw k).continuous_norm.sub continuous_const).abs.continuousOn) ?_ hy
      filter_upwards [hv] with y h1 hy
      rw [← hg.norm_eq_one y, h1]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [norm_sub_rev, ← dist_eq_norm]
      exact (hk y (hO₀ hy).1.1).1.le
    refine ⟨h1, fun y hy => ?_⟩
    refine le_of_ae_le (μ := T.volume) (f := fun y => ‖F.defect A A' (w k) y‖) hO₀o ?_ ?_ hy
    · refine TendstoUniformlyOn.continuousOn (F := fun j y => ‖F.defect A (a j) (w k) y‖)
        (p := atTop) (Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_)
        (Eventually.frequently (Eventually.of_forall fun j =>
          (isSmooth_defect hA.1 (ha j) (hw k)).continuous_norm.continuousOn))
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 haA (δ / 2) (half_pos hδ)] with j hj y hy
      have h2 := hj y (hO₀ hy).1.2
      have h3 := abs_le.1 (h1 y hy)
      rw [dist_eq_norm] at h2
      rw [Real.dist_eq]
      refine (abs_norm_sub_norm_le _ _).trans_lt ((norm_defect_sub_le _ _ _ _ _).trans_lt ?_)
      rw [norm_sub_rev]
      nlinarith [norm_nonneg (A' y - a j y), norm_nonneg (w k y)]
    · filter_upwards [hv, hb] with y h2 h3 hy
      obtain ⟨h4, h5⟩ := hk y (hO₀ hy).1.1
      obtain ⟨h6, h7⟩ := (hO₀ hy).2
      refine (norm_defect_le (q := v y) (b := b y) fun i => ?_).trans ?_
      · rw [← h3, ← h2]
      · rw [dist_eq_norm, norm_sub_rev] at h4 h5
        nlinarith [norm_nonneg (A y), norm_nonneg (A' y), norm_nonneg (w k y - v y)]
  have hev {η : ℝ} (hη : 0 < η) := (Metric.tendstoUniformlyOn_iff.1 hwv η hη).and
    (Metric.tendstoUniformlyOn_iff.1 hwb η hη)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hev (show (0 : ℝ) < 1 / 16 by norm_num))
  have h16 (k : ℕ) := hk₀ (k + k₀) (Nat.le_add_left _ _)
  obtain ⟨O', hO'O, hO'o, hxO', u, hu, huw⟩ := exists_gaugeGroup_eq (F := F)
    (w := fun k => w (k + k₀)) (fun k => hw _) (hO₀o.mem_nhds hx)
    (fun k y hy => ((key (by norm_num) fun y hy => ⟨(h16 k).1 y hy, (h16 k).2 y hy⟩).1 y hy).trans
      (by norm_num)) fun k y hy => by
        have h1 := (h16 k).1 y (hO₀ hy).1.1
        have h2 := (h16 0).1 y (hO₀ hy).1.1
        rw [← dist_eq_norm]
        linarith [dist_triangle_left (w (k + k₀) y) (w (0 + k₀) y) (v y)]
  -- the bounds far out in the sequence
  have htail {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : ∀ᶠ k in atTop, ∀ y ∈ O',
      (dist (v y) (w (k + k₀) y) < η ∧ |‖w (k + k₀) y‖ - 1| ≤ η) ∧
        ‖F.defect A A' (w (k + k₀)) y‖ ≤ (1 + 2 * M) * η := by
    filter_upwards [(tendsto_add_atTop_nat k₀).eventually (hev hη)] with k hk y hy
    have h1 := key (hη1.trans (by norm_num)) fun y hy => ⟨hk.1 y hy, hk.2 y hy⟩
    exact ⟨⟨hk.1 y (hO₀ (hO'O hy)).1.1, h1.1 y (hO'O hy)⟩, h1.2 y (hO'O hy)⟩
  refine ⟨u, hu, O', hO'o.mem_nhds hxO', Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_,
    Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_⟩
  · filter_upwards [htail (lt_min (half_pos hδ) one_half_pos) (min_le_right _ _)] with k hk y hy
    obtain ⟨⟨h1, h2⟩, -⟩ := hk y hy
    have h3 := min_le_left (δ / 2) (1 / 2)
    have h4 : 0 < ‖w (k + k₀) y‖ := by
      have := abs_le.1 h2
      linarith [min_le_right (δ / 2) (1 / 2)]
    have h5 : dist (w (k + k₀) y) (u k y) = |‖w (k + k₀) y‖ - 1| := by
      have h6 : w (k + k₀) y - u k y = (‖w (k + k₀) y‖ - 1) • ‖w (k + k₀) y‖⁻¹ • w (k + k₀) y := by
        rw [huw k y hy, sub_smul, one_smul, smul_smul, mul_inv_cancel₀ h4.ne', one_smul]
      rw [dist_eq_norm, h6, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4.ne',
        mul_one, Real.norm_eq_abs]
    linarith [dist_triangle (v y) (w (k + k₀) y) (u k y)]
  · have hM' : 0 < 1 + 2 * M := by linarith
    have hη : 0 < min (δ / (4 * (1 + 2 * M))) (1 / 2) := lt_min (by positivity) one_half_pos
    filter_upwards [htail hη (min_le_right _ _)] with k hk y hy
    obtain ⟨⟨-, h2⟩, h3⟩ := hk y hy
    have h4 : 1 / 2 ≤ ‖w (k + k₀) y‖ := by
      have := abs_le.1 h2
      linarith [min_le_right (δ / (4 * (1 + 2 * M))) (1 / 2)]
    have h5 : F.defect A A' (u k) y =
        F.defect A A' (fun y => ‖w (k + k₀) y‖⁻¹ • w (k + k₀) y) y := PiLp.ext fun i => by
      rw [defect_apply, defect_apply, huw k y hy, MetricBundle.deriv_congr_of_eventuallyEq
        (eventually_of_mem (hO'o.mem_nhds hy) (huw k))]
    rw [dist_comm, dist_eq_norm, norm_gaugeTransform_sub ((hu k).2 y), h5]
    refine (norm_defect_inv_norm_smul_le ((hw _).isSmoothAt y)
      (norm_pos_iff.1 (one_half_pos.trans_le h4)) (hA.2 y) (hA0 y)).trans_lt ?_
    have h6 : ‖w (k + k₀) y‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (one_half_pos.trans_le h4) two_pos]
      norm_num at h4 ⊢
      exact h4
    have h7 : (1 + 2 * M) * min (δ / (4 * (1 + 2 * M))) (1 / 2) ≤ δ / 4 := by
      refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hM'.le).trans_eq ?_
      field_simp
    refine (mul_le_mul h6 (h3.trans h7) (norm_nonneg _) two_pos.le).trans_lt ?_
    linarith

end RefinedNotions
