/-
Invariant balls in the domain of an orbifold chart.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.Contractible
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Chart
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Invariant balls in a chart

The sum of the norms of the translates of a vector is an invariant homogeneous size on the domain
of a chart, and its small closed balls are invariant compact subsets of the domain.  Their images
are the balls of the orbifold around the centre, whose spheres are the images of the spheres.

## Main definitions

* `StableMappingClass.Recon.chartSize`, `chartBall`, `openChartBall`, `chartSphere`.

## Main results

* `exists_chartBall_subset`: small balls lie in a neighbourhood of the centre;
* `isCompact_preimage_of_subset_chartBall`, `chartSphere_eq`.
-/

open Set Topology Metric
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {d : ℕ}

/-- Small balls of a normed space contract linearly. -/
theorem isLocallyContractibleAt_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : IsLocallyContractibleAt x := by
  intro N hN hxN
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hN x hxN
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, hball,
    ⟨fun a => (1 - (a.1 : ℝ)) • ((a.2 : E) - x) + x, by fun_prop⟩, x, fun a => hball ?_,
    fun y => by simp, fun y => by simp⟩
  have hy : ‖(a.2 : E) - x‖ < r := mem_ball_iff_norm.1 a.2.2
  rw [mem_ball_iff_norm]
  simp only [ContinuousMap.coe_mk, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 a.1.2.2)]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by linarith [a.1.2.1])) hy

variable {P : Type u} [TopologicalSpace P] (c : OrbifoldChart d P)

/-- The invariant size of a vector. -/
def chartSize (v : Fin d → ℂ) : ℝ :=
  ∑ γ ∈ @Finset.univ c.G (Fintype.ofFinite c.G), ‖c.act γ v‖

/-- The invariant size is continuous. -/
theorem continuous_chartSize : Continuous (chartSize c) := by
  let := Fintype.ofFinite c.G
  exact continuous_finsetSum _ fun γ _ => (c.act γ).continuous.norm

/-- The size is invariant. -/
theorem chartSize_act (γ : c.G) (v : Fin d → ℂ) : chartSize c (c.act γ v) = chartSize c v := by
  let := Fintype.ofFinite c.G
  refine Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun δ => ?_
  show ‖c.act δ (c.act γ v)‖ = ‖c.act (δ * γ) v‖
  rw [map_mul]
  rfl

/-- The norm is at most the size. -/
theorem norm_le_chartSize (v : Fin d → ℂ) : ‖v‖ ≤ chartSize c v := by
  let := Fintype.ofFinite c.G
  refine le_trans (le_of_eq ?_)
    (Finset.single_le_sum (f := fun γ => ‖c.act γ v‖) (fun γ _ => norm_nonneg _)
      (Finset.mem_univ (1 : c.G)))
  rw [map_one]
  rfl

/-- The size vanishes only at the origin. -/
theorem ne_zero_of_chartSize_pos {v : Fin d → ℂ} (h : 0 < chartSize c v) : v ≠ 0 := by
  rintro rfl
  simp [chartSize] at h

/-- The size is homogeneous. -/
theorem chartSize_smul {t : ℝ} (ht : 0 ≤ t) (v : Fin d → ℂ) :
    chartSize c (t • v) = t * chartSize c v := by
  have := Fintype.ofFinite c.G
  simp only [chartSize, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [show c.act γ (t • v) = t • c.act γ v from
      (c.act γ).toLinearEquiv.toLinearMap.map_smul_of_tower t v, norm_smul,
    Real.norm_of_nonneg ht]

/-- A set of size at most `r`. -/
def chartBall (r : ℝ) : Set P :=
  c.toFun '' {v | chartSize c v ≤ r}

/-- A set of size less than `r`. -/
def openChartBall (r : ℝ) : Set P :=
  c.toFun '' {v | chartSize c v < r}

/-- A set of size equal to `r`. -/
def chartSphere (r : ℝ) : Set P :=
  c.toFun '' {v | chartSize c v = r}

/-- The domain contains the ball of size `r`. -/
def IsSmallRadius (r : ℝ) : Prop :=
  {v | chartSize c v ≤ r} ⊆ c.source

variable {c} {r : ℝ}

/-- The closed balls upstairs are compact. -/
theorem isCompact_chartSize_le (r : ℝ) : IsCompact {v | chartSize c v ≤ r} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_le (continuous_chartSize c) continuous_const)
    (Metric.isBounded_closedBall.subset fun v hv =>
      mem_closedBall_zero_iff.2 ((norm_le_chartSize c v).trans hv))

/-- A ball is compact. -/
theorem isCompact_chartBall (hr : IsSmallRadius c r) : IsCompact (chartBall c r) :=
  (isCompact_chartSize_le r).image_of_continuousOn (c.continuousOn.mono hr)

/-- An open ball is open. -/
theorem isOpen_openChartBall (hr : IsSmallRadius c r) : IsOpen (openChartBall c r) :=
  c.isOpen_image _ (fun _ hv => hr (show chartSize c _ ≤ r from le_of_lt (a := chartSize c _) hv))
    (isOpen_lt (continuous_chartSize c) continuous_const)

/-- The centre lies in the balls of positive radius. -/
theorem center_mem_openChartBall (h : 0 < r) : c.toFun 0 ∈ openChartBall c r :=
  ⟨0, by simp [chartSize, h], rfl⟩

/-- An open ball lies in the ball. -/
theorem openChartBall_subset (r : ℝ) : openChartBall c r ⊆ chartBall c r :=
  image_mono fun _ hv => le_of_lt (a := chartSize c _) hv

/-- Points of a ball have all their preimages in the ball upstairs. -/
theorem chartSize_le_of_mem_chartBall (hr : IsSmallRadius c r) {v : Fin d → ℂ} (hv : v ∈ c.source)
    (h : c.toFun v ∈ chartBall c r) : chartSize c v ≤ r := by
  obtain ⟨w, hw, hwv⟩ := h
  obtain ⟨γ, rfl⟩ := (c.eq_iff w (hr hw) v hv).1 hwv
  rw [chartSize_act]
  exact hw

/-- Points of a sphere have all their preimages in the sphere upstairs. -/
theorem chartSize_eq_of_mem_chartSphere (hr : IsSmallRadius c r) {v : Fin d → ℂ}
    (hv : v ∈ c.source) (h : c.toFun v ∈ chartSphere c r) : chartSize c v = r := by
  obtain ⟨w, hw, hwv⟩ := h
  obtain ⟨γ, rfl⟩ := (c.eq_iff w (hr (le_of_eq hw :)) v hv).1 hwv
  rw [chartSize_act]
  exact hw

/-- The sphere is the ball without the open ball. -/
theorem chartSphere_eq (hr : IsSmallRadius c r) :
    chartSphere c r = chartBall c r \ openChartBall c r := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨v, le_of_eq hv, rfl⟩, fun ⟨w, hw, hwv⟩ => ?_⟩
    obtain ⟨γ, rfl⟩ := (c.eq_iff w
      (hr (show chartSize c w ≤ r from le_of_lt (a := chartSize c w) hw)) v
      (hr (le_of_eq hv :))).1 hwv
    rw [mem_ofPred_eq, chartSize_act] at hv
    exact (ne_of_lt (a := chartSize c w) hw) hv
  · rintro _ ⟨⟨v, hv, rfl⟩, hlt⟩
    exact ⟨v, le_antisymm hv (not_lt.1 fun h => hlt ⟨v, h, rfl⟩), rfl⟩

/-- A compact part of a ball has compact preimage in the domain. -/
theorem isCompact_preimage_of_subset_chartBall [T2Space P] (hr : IsSmallRadius c r) {K : Set P}
    (hK : IsCompact K) (hKr : K ⊆ chartBall c r) : IsCompact (c.map ⁻¹' K) := by
  rw [Subtype.isCompact_iff]
  refine (isCompact_chartSize_le (c := c) r).of_isClosed_subset ?_ ?_
  · have h : Subtype.val '' (c.map ⁻¹' K) = {v | chartSize c v ≤ r} ∩ c.toFun ⁻¹' K := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨chartSize_le_of_mem_chartBall hr w.2 (hKr hw), hw⟩
      · exact fun hv => ⟨⟨v, hr hv.1⟩, hv.2, rfl⟩
    rw [h]
    exact (c.continuousOn.mono hr).preimage_isClosed_of_isClosed
      (isCompact_chartSize_le r).isClosed hK.isClosed
  · rintro _ ⟨w, hw, rfl⟩
    exact chartSize_le_of_mem_chartBall hr w.2 (hKr hw)

/-- A ball lies in the range of the chart map. -/
theorem chartBall_subset_range (hr : IsSmallRadius c r) :
    chartBall c r ⊆ range c.map := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨⟨v, hr hv⟩, rfl⟩

/-- **Small balls.**  In every neighbourhood of the centre lies a ball. -/
theorem exists_chartBall_subset {O : Set P} (hO : IsOpen O) (h0 : c.toFun 0 ∈ O) :
    ∃ r > 0, IsSmallRadius c r ∧ chartBall c r ⊆ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (c.isOpen_over hO) 0 ⟨c.zero_mem, h0⟩
  have hmem : ∀ v, chartSize c v ≤ ε / 2 → v ∈ c.source ∩ c.toFun ⁻¹' O := fun v hv =>
    hball (mem_ball_zero_iff.2 (by linarith [norm_le_chartSize c v]))
  refine ⟨ε / 2, half_pos hε, fun v hv => (hmem v hv).1, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (hmem v hv).2

end StableMappingClass.Recon
