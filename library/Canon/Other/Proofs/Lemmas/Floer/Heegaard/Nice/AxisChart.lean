import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.Grid

/-!
# Crossing charts from local charts

A positive chart in which two curve families are the axes near a point gives a crossing chart at
that point: a small square about the origin is stretched onto the plane. So a system of curves
stays transverse at a crossing near which it is not changed.

## Main results

* `Canon.Floer.Heegaard.IsPositiveChart.trans`: a positive chart followed by one of the plane;
* `Canon.Floer.Heegaard.isPositiveChart_of_det_pos`: the charts of the plane with positive Jacobian;
* `Canon.Floer.Heegaard.CurveSystem.exists_crossingChart`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

open Examples (E2)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : ManifoldOrientation (𝓡 2) S}

/-- A smooth chart of the plane with smooth inverse and positive Jacobian is positive. -/
theorem isPositiveChart_of_det_pos {f : OpenPartialHomeomorph E2 E2}
    (hf : ContDiffOn ℝ ∞ f f.source) (hf' : ContDiffOn ℝ ∞ f.symm f.target)
    (hd : ∀ v ∈ f.source, 0 < (fderiv ℝ f v).det) :
    IsPositiveChart (standardOrientation 2) f := by
  refine ⟨f.mem_maximalAtlas_of_contMDiffOn hf.contMDiffOn hf'.contMDiffOn, fun v hv => ?_⟩
  show PreservesOrientation (mfderiv (𝓡 2) (𝓡 2) f v).toLinearMap _ _
  rw [mfderiv_eq_fderiv]
  exact (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 2)).2 (hd v hv)

/-- A positive chart followed by a positive chart of the plane is positive. -/
theorem IsPositiveChart.trans {c : OpenPartialHomeomorph S E2} (hc : IsPositiveChart o c)
    {f : OpenPartialHomeomorph E2 E2} (hf : IsPositiveChart (standardOrientation 2) f) :
    IsPositiveChart o (c ≫ₕ f) := by
  refine ⟨(c ≫ₕ f).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hf.1).comp
        ((contMDiffOn_of_mem_maximalAtlas hc.1).mono inter_subset_left) fun z hz => hz.2)
      ((contMDiffOn_symm_of_mem_maximalAtlas hc.1).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hf.1).mono inter_subset_left) fun z hz => hz.2),
    fun z hz => ?_⟩
  show PreservesOrientation (mfderiv (𝓡 2) (𝓡 2) (f ∘ c) z).toLinearMap _ _
  erw [mfderiv_comp z ((contMDiffAt_of_mem_maximalAtlas hf.1 hz.2).mdifferentiableAt (by simp))
    ((contMDiffAt_of_mem_maximalAtlas hc.1 hz.1).mdifferentiableAt (by simp))]
  exact (hc.2 _ hz.1).comp (hf.2 _ hz.2)

/-- The interval `(-r, r)` stretched increasingly onto the line, keeping zero. -/
def intervalStretch (r : ℝ) (hr : 0 < r) : OpenPartialHomeomorph ℝ ℝ :=
  (Homeomorph.mulLeft₀ r⁻¹ (inv_ne_zero hr.ne')).toOpenPartialHomeomorph ≫ₕ Examples.lineChart 0

theorem mem_source_intervalStretch {r : ℝ} {hr : 0 < r} {t : ℝ} :
    t ∈ (intervalStretch r hr).source ↔ |t| < r := by
  simp only [intervalStretch, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage,
    Examples.mem_source_lineChart]
  show ((0 : ℕ) : ℝ) - 1 < r⁻¹ * t ∧ r⁻¹ * t < ((0 : ℕ) : ℝ) + 1 ↔ _
  rw [Nat.cast_zero, zero_sub, zero_add, abs_lt, inv_mul_eq_div, lt_div_iff₀ hr, div_lt_iff₀ hr]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem isPositiveChart_square (r : ℝ) (hr : 0 < r) :
    IsPositiveChart (standardOrientation 2)
      (Examples.boxChart (intervalStretch r hr) (intervalStretch r hr)) := by
  have h1 : ContDiffOn ℝ ∞ (intervalStretch r hr) (intervalStretch r hr).source :=
    (Examples.contDiffOn_lineChart 0).comp
      (contDiff_const.mul contDiff_id).contDiffOn fun _ h => h.2
  have h2 : ContDiffOn ℝ ∞ (intervalStretch r hr).symm (intervalStretch r hr).target :=
    (contDiff_const.mul contDiff_id).comp_contDiffOn
      ((Examples.contDiffOn_lineChart_symm 0).mono inter_subset_left)
  have h3 : ∀ t ∈ (intervalStretch r hr).source, ∃ a, 0 < a ∧
      HasDerivAt (intervalStretch r hr) a t := fun t ht => by
    obtain ⟨a, ha, hd⟩ := Examples.hasDerivAt_lineChart ht.2
    exact ⟨a * (r⁻¹ * 1), by positivity, hd.comp t ((hasDerivAt_id t).const_mul r⁻¹)⟩
  exact Examples.isPositiveChart_boxChart h1 h1 h2 h2 h3 h3

namespace CurveSystem

variable {m k : ℕ} {H : CurveSystem S m k}

/-- A positive chart in which, near a point, the curves are the axes gives a crossing chart at
the point, defined inside it and with coordinates of the same signs. -/
theorem exists_crossingChart {c : OpenPartialHomeomorph S E2} (hc : IsPositiveChart o c) {p : S}
    (hp : p ∈ c.source) (h0 : c p = 0)
    (hA : ∀ᶠ z in 𝓝 p, z ∈ H.alphaUnion ↔ c z 1 = 0)
    (hB : ∀ᶠ z in 𝓝 p, z ∈ H.betaUnion ↔ c z 0 = 0) :
    ∃ d : H.CrossingChart o p, ∀ z ∈ d.chart.source, z ∈ c.source ∧
      ∀ i, (0 < d.chart z i ↔ 0 < c z i) ∧ (d.chart z i < 0 ↔ c z i < 0) := by
  have hlim : Tendsto c.symm (𝓝 0) (𝓝 p) := by
    have := c.continuousAt_symm (h0 ▸ c.map_source hp)
    rwa [ContinuousAt, ← h0, c.left_inv hp, h0] at this
  have ht : ∀ᶠ v in 𝓝 (0 : E2), v ∈ c.target := c.open_target.mem_nhds (h0 ▸ c.map_source hp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (ht.and (hlim.eventually (hA.and hB)))
  set f := Examples.boxChart (intervalStretch (ε / 2) (half_pos hε))
    (intervalStretch (ε / 2) (half_pos hε))
  have hsrc : ∀ v ∈ f.source, v ∈ ball (0 : E2) ε := fun v hv => by
    have h0 := abs_lt.1 (mem_source_intervalStretch.1 hv.1)
    have h1 := abs_lt.1 (mem_source_intervalStretch.1 hv.2)
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' hε,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith
  have hz : ∀ {r : ℝ} {hr : 0 < r} {t : ℝ}, t ∈ (intervalStretch r hr).source →
      (0 < intervalStretch r hr t ↔ 0 < t) ∧ (intervalStretch r hr t < 0 ↔ t < 0) ∧
        (intervalStretch r hr t = 0 ↔ t = 0) := fun {r hr t} ht => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (mem_source_intervalStretch.1 ht)
    have hp := Real.pi_pos
    have hr' : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
    have hv : intervalStretch r hr t = Real.tan (Real.pi / 2 * (r⁻¹ * t)) := by
      show Examples.lineChart 0 (r⁻¹ * t) = _
      rw [Examples.lineChart_apply, Nat.cast_zero, sub_zero]
    rcases lt_trichotomy t 0 with h | rfl | h
    · have : intervalStretch r hr t < 0 := hv ▸ Real.tan_neg_of_neg_of_pi_div_two_lt
        (mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (inv_pos.2 hr) h))
        (by nlinarith [mul_lt_mul_of_pos_left h1 (inv_pos.2 hr)])
      exact ⟨by simp [h.not_gt, this.not_gt], by simp [h, this], by simp [h.ne, this.ne]⟩
    · simp [hv]
    · have : 0 < intervalStretch r hr t := hv ▸ Real.tan_pos_of_pos_of_lt_pi_div_two
        (by positivity) (by nlinarith [mul_lt_mul_of_pos_left h2 (inv_pos.2 hr)])
      exact ⟨by simp [h, this], by simp [h.not_gt, this.not_gt], by simp [h.ne', this.ne']⟩
  refine ⟨⟨c ≫ₕ f, hc.trans (isPositiveChart_square _ _), ⟨hp, ?_⟩, ?_, ?_, fun z hz' => ?_,
    fun z hz' => ?_⟩, fun z hz' => ⟨hz'.1, Fin.forall_fin_two.2
      ⟨⟨(hz hz'.2.1).1, (hz hz'.2.1).2.1⟩, ⟨(hz hz'.2.2).1, (hz hz'.2.2).2.1⟩⟩⟩⟩
  · show c p ∈ f.source
    rw [h0]
    exact ⟨mem_source_intervalStretch.2 (by simp [hε]),
      mem_source_intervalStretch.2 (by simp [hε])⟩
  · show f (c p) = 0
    rw [h0]
    ext i
    fin_cases i <;> simp [f, Examples.boxChart_apply, intervalStretch, Examples.lineChart_apply]
  · refine eq_univ_of_forall fun v => ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ?_⟩
    refine (hball _ (hsrc _ (f.map_target ?_))).1
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · have := (hball _ (hsrc _ hz'.2)).2.1
    rw [OpenPartialHomeomorph.symm_symm, c.left_inv hz'.1] at this
    rw [this]
    show c z 1 = 0 ↔ f (c z) 1 = 0
    simpa [f, Examples.boxChart_apply] using (hz hz'.2.2).2.2.symm
  · have := (hball _ (hsrc _ hz'.2)).2.2
    rw [OpenPartialHomeomorph.symm_symm, c.left_inv hz'.1] at this
    rw [this]
    show c z 0 = 0 ↔ f (c z) 0 = 0
    simpa [f, Examples.boxChart_apply] using (hz hz'.2.1).2.2.symm

/-- A crossing chart exists at a point near which the curves are the axes of a positive chart. -/
theorem nonempty_crossingChart {c : OpenPartialHomeomorph S E2} (hc : IsPositiveChart o c) {p : S}
    (hp : p ∈ c.source) (h0 : c p = 0)
    (hA : ∀ᶠ z in 𝓝 p, z ∈ H.alphaUnion ↔ c z 1 = 0)
    (hB : ∀ᶠ z in 𝓝 p, z ∈ H.betaUnion ↔ c z 0 = 0) :
    Nonempty (H.CrossingChart o p) :=
  let ⟨d, _⟩ := exists_crossingChart hc hp h0 hA hB
  ⟨d⟩

end CurveSystem

end Canon.Floer.Heegaard

end
