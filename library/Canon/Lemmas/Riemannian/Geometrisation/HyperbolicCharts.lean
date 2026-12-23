/-
Uniform charts of almost hyperbolic metrics about base points of definite volume.
-/
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBallBound
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.Geometrisation.InjectivityCharts
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison
import Canon.Lemmas.Riemannian.VolumeComparison.Volume

/-!
# Charts of almost hyperbolic metrics

A metric of curvature near `-1` with small derivatives of the curvature on a large ball about a
point whose unit ball has definite volume has balls of definite volume at all points of a smaller
ball, by relative volume comparison, and hence charts of uniform size and geometry there.

* `Geometrisation.derivSq_zero_le_of_curvatureMemOn`: `|Rm|² ≤ 9216` where the sectional curvatures are within `[-2, 0]`.
* `Geometrisation.exists_uniformCharts_of_isHyperbolicNear`: the charts.
-/

open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Geometrisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Where the sectional curvatures lie in `[-2, 0]`, `|Rm|² ≤ 9216`. -/
theorem derivSq_zero_le_of_curvatureMemOn {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {S : Set M} (h : CurvatureMemOn g S (Icc (-2) 0))
    {y : M} (hy : y ∈ S) : Riemannian.Global.derivSq g 0 y ≤ 9216 := by
  have hm := Riemannian.Global.isMetricOn_chartG g y
  have hp := Riemannian.Global.chartPt_mem (n := 3) y
  have hK := h y hy _ (chart_mem_atlas _ y) (mem_chart_source _ y)
  have hX := (Riemannian.HamiltonIvey.forall_le_sectionalCurvature_iff hm hp (ν := -2)).1
    fun u v huv => (hK u v huv).1
  obtain ⟨b, -, hbo⟩ := Riemannian.HamiltonIvey.exists_orthogonal_basis_last hm hp
    (v := EuclideanSpace.single 0 1) (by simp)
  have hbs := Riemannian.HamiltonIvey.scal_eq_two_mul_sum hm hp b hbo
  have hlo := Riemannian.HamiltonIvey.scal_ge_of_defect_le hm hp hX
  have hli : ∀ i j, i ≠ j → LinearIndependent ℝ ![b i, b j] := fun i j hij => by
    have := b.linearIndependent.comp ![i, j] (fun a c hac => by
      fin_cases a <;> fin_cases c <;> simp_all)
    rwa [show b ∘ ![i, j] = ![b i, b j] by funext a; fin_cases a <;> rfl] at this
  have hK' : ∀ i j, i ≠ j → Riemannian.sectionalCurvature (Riemannian.Global.chartG g y)
      (Riemannian.Global.chartPt y) (b i) (b j) ≤ 0 := fun i j hij => (hK _ _ (hli i j hij)).2
  have h01 := hK' 0 1 (by decide)
  have h02 := hK' 0 2 (by decide)
  have h12 := hK' 1 2 (by decide)
  have hb := Riemannian.HamiltonIvey.curvatureNormSq_le_of_defect_le hm hp (by norm_num) hX
  rw [Riemannian.Coord.curvatureNormSq_eq_derivSq_zero hm hp] at hb
  refine hb.trans (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show |Riemannian.Coord.scal (Riemannian.Global.chartG g y) (Riemannian.Global.chartPt y)| +
      -2 * -2 ≤ 16 from ?_) 2) (by norm_num)) (by norm_num))
  have h12' : |Riemannian.Coord.scal (Riemannian.Global.chartG g y)
      (Riemannian.Global.chartPt y)| ≤ 12 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Charts of uniform geometry for almost hyperbolic metrics.** -/
theorem exists_uniformCharts_of_isHyperbolicNear
    (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (x : ℕ → M) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {θ : ℝ} (hθ : 0 < θ)
    (hvol : ∀ n, θ ≤ (Riemannian.volumeMeasure (g n)).real (Riemannian.ball (g n) (x n) 1))
    (hhyp : ∀ n, IsHyperbolicNear (g n) (φ n) (x n)) :
    ∃ (χ : ℕ → M → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M) (ρ : ℕ → ℝ),
      (∀ i p, (χ i p).symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) ∧ (∀ m, 0 < ρ m) ∧
      (∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Riemannian.ball (g i) (x i) m,
        Metric.ball 0 (ρ m) ⊆ (χ i p).source ∧ χ i p 0 = p) ∧
      (∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Riemannian.ball (g i) (x i) m,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (ρ m), ∀ v,
          4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric (g i).inner (χ i p).symm y v v) ∧
      ∀ m k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ Riemannian.ball (g i) (x i) m,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (ρ m),
          ‖iteratedFDeriv ℝ k (chartMetric (g i).inner (χ i p).symm) y‖ ≤ C := by
  classical
  obtain ⟨c₀, hc₀, hchart⟩ := Riemannian.exists_normalChart 3
  set r : ℝ := min 1 (c₀ / 9216)
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr4 : 9216 * r ^ 4 ≤ c₀ := by
    have h1 : r ^ 4 ≤ r := pow_le_of_le_one hr.le hr1 (by norm_num)
    have h2 : r ≤ c₀ / 9216 := min_le_right _ _
    rw [le_div_iff₀ (by norm_num)] at h2
    linarith
  -- the volume of the small balls at distance less than `m`
  set v : ℕ → ℝ := fun m => θ * (r / 8 / (3 * Real.exp (2 * 2 * ((m : ℝ) + 1) ^ 2) * (m + 1))) ^ 3
  have hv : ∀ m, 0 < v m := fun m => by positivity
  have hsec : ∀ i, CurvatureMemOn (g i) (Riemannian.ball (g i) (x i) (φ i + 1)) (Icc (-2) 0) :=
    fun i y hy e he hye u w huw => by
      obtain ⟨h1, h2⟩ := (hhyp i).1 y hy e he hye u w huw
      have : (1 : ℝ) / (φ i + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (φ i)]
      exact ⟨by linarith, by linarith⟩
  have hnear : ∀ {m i : ℕ} {p : M}, 4 * m + 4 ≤ φ i → p ∈ Riemannian.ball (g i) (x i) m →
      ∀ {b : ℝ}, 0 ≤ b → b ≤ 3 * ((m : ℝ) + 1) →
        Riemannian.ball (g i) p b ⊆ Riemannian.ball (g i) (x i) (φ i + 1) :=
    fun {m i p} hi hp b hb hb' => (Riemannian.ball_subset_ball_add (g i) hp
      (Nat.cast_nonneg m) hb).trans (Riemannian.ball_subset_ball (g i) (x i) (by
        have : (4 * (m : ℝ) + 4) ≤ φ i := by exact_mod_cast hi
        linarith))
  have hvolp : ∀ m : ℕ, ∀ i, 4 * m + 4 ≤ φ i → ∀ p ∈ Riemannian.ball (g i) (x i) m,
      ENNReal.ofReal (v m) ≤
        Riemannian.volumeMeasure (g i) (Riemannian.ball (g i) p (r / 8)) := by
    intro m i hi p hp
    have := Riemannian.isFiniteMeasure_volumeMeasure (g i)
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have ht : r / 8 / ((m : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hm]; linarith [Nat.cast_nonneg (α := ℝ) m]⟩
    have hmain := Riemannian.volume_real_ball_le_of_sectional_ge (g i) (p := p) (k := 2)
      (R := (m : ℝ) + 1) (by norm_num) (fun e he z hz hzm u w huw => by
        have h := (hsec i _ (hnear hi hp (by positivity) (by linarith) hzm) e he (e.map_target hz)
          u w huw).1
        rwa [e.right_inv hz] at h) ht
    rw [div_mul_cancel₀ _ hm.ne'] at hmain
    have hsub : (Riemannian.volumeMeasure (g i)).real (Riemannian.ball (g i) (x i) 1) ≤
        (Riemannian.volumeMeasure (g i)).real (Riemannian.ball (g i) p ((m : ℝ) + 1)) :=
      measureReal_mono (Riemannian.ball_subset_ball_add (g i)
        ((Riemannian.mem_ball_comm (g i)).1 hp) (Nat.cast_nonneg m) zero_le_one)
        (measure_ne_top _ _)
    have hle := ((hvol i).trans hsub).trans hmain
    refine (ENNReal.ofReal_le_ofReal ?_).trans (ofReal_measureReal (measure_ne_top _ _)).le
    set E := 3 * Real.exp (2 * 2 * ((m : ℝ) + 1) ^ 2)
    have hE : 0 < E := by positivity
    calc v m = θ * (r / 8 / (E * ((m : ℝ) + 1))) ^ 3 := rfl
      _ ≤ (E / (r / 8 / ((m : ℝ) + 1))) ^ 3 *
          (Riemannian.volumeMeasure (g i)).real (Riemannian.ball (g i) p (r / 8)) *
            (r / 8 / (E * ((m : ℝ) + 1))) ^ 3 := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = _ := by field_simp
  -- the derivatives of every order, for all metrics of the sequence at once
  have hB : ∀ k, ∃ B : ℝ, 1 ≤ B ∧ ∀ i < k, ∀ y, Riemannian.Global.derivSq (g i) k y ≤ B := by
    intro k
    choose b hb using fun i : ℕ => (isCompact_range
      (Riemannian.Global.contMDiff_derivSq (g := g i) k).continuous).bddAbove
    obtain ⟨B, hB⟩ := ((Set.finite_Iio k).image b).bddAbove
    exact ⟨max 1 B, le_max_left _ _, fun i hi y =>
      ((hb i ⟨y, rfl⟩).trans (hB ⟨i, hi, rfl⟩)).trans (le_max_right _ _)⟩
  choose B hB1 hB using hB
  let D : ℕ → ℝ := fun k => if k = 0 then 9216 else B k
  have hD : D 0 * r ^ 4 ≤ c₀ := by simpa [D] using hr4
  choose ι' hι' hιr' c' hfun' using fun m => hchart r D (v m) hr (hv m) hD
  have hR : ∀ m i, 4 * m + 4 ≤ φ i → ∀ p ∈ Riemannian.ball (g i) (x i) m, ∀ (k : ℕ) (y : M),
      y ∈ Riemannian.ball (g i) p r → Riemannian.Global.derivSq (g i) k y ≤ D k := by
    intro m i hi p hp k y hy
    have hy' := hnear hi hp hr.le (by linarith [Nat.cast_nonneg (α := ℝ) m]) hy
    rcases k.eq_zero_or_pos with rfl | hk0
    · simpa [D] using derivSq_zero_le_of_curvatureMemOn (hsec i) hy'
    simp only [D, hk0.ne', if_false]
    rcases le_or_gt k (φ i) with hk | hk
    · refine ((hhyp i).2 y hy' k hk0 hk).trans (le_trans ?_ (hB1 k))
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (φ i)]
    · exact hB k i (lt_of_le_of_lt (hφ.le_apply) hk) y
  have hstep : ∀ i p, ∃ χ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M,
      χ.symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
      ∀ m : ℕ, (∀ j < m, p ∉ Riemannian.ball (g i) (x i) (j : ℕ)) → 4 * m + 4 ≤ φ i →
        p ∈ Riemannian.ball (g i) (x i) m →
        χ.source = Metric.ball 0 (ι' m) ∧ χ 0 = p ∧
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (ι' m),
          (∀ w, 1 / 2 * ‖w‖ ^ 2 ≤ chartMetric (g i).inner χ.symm y w w) ∧
          ∀ k, ‖iteratedFDeriv ℝ k (chartMetric (g i).inner χ.symm) y‖ ≤ c' m k := by
    intro i p
    by_cases h : ∃ m : ℕ, 4 * m + 4 ≤ φ i ∧ p ∈ Riemannian.ball (g i) (x i) m
    · obtain ⟨h1, h2⟩ := Nat.find_spec h
      obtain ⟨χ, hχ, hs, h0, -, hb⟩ := hfun' (Nat.find h) M (g i) p
        (Riemannian.isCompact_setOf_riemannianEDist_le (g i)
          (Riemannian.IsComplete.of_compactSpace (g i)) p r)
        (fun k y hy => hR _ i h1 p h2 k y hy) (hvolp _ i h1 p h2)
      refine ⟨χ, hχ, fun m hmin hm hp => ?_⟩
      obtain rfl : m = Nat.find h := le_antisymm
        (le_of_not_gt fun hlt => hmin _ hlt h2) (Nat.find_min' h ⟨hm, hp⟩)
      exact ⟨hs, h0, fun y hy => ⟨fun w => ((hb y hy).1 w).1, (hb y hy).2⟩⟩
    · exact ⟨(chartAt (EuclideanSpace ℝ (Fin 3)) p).symm, by
        simpa using IsManifold.chart_mem_maximalAtlas p, fun m _ hm hp => (h ⟨m, hm, hp⟩).elim⟩
  choose χ hχ hdata using hstep
  -- the constants of all levels up to `m`
  let ρ : ℕ → ℝ := fun m => (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one ι'
  let Cb : ℕ → ℕ → ℝ := fun m k =>
    (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun j => c' j k
  have key : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Riemannian.ball (g i) (x i) m,
      Metric.ball 0 (ρ m) ⊆ (χ i p).source ∧ χ i p 0 = p ∧
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (ρ m),
        (∀ w, 1 / 2 * ‖w‖ ^ 2 ≤ chartMetric (g i).inner (χ i p).symm y w w) ∧
        ∀ k, ‖iteratedFDeriv ℝ k (chartMetric (g i).inner (χ i p).symm) y‖ ≤ Cb m k := by
    intro m
    filter_upwards [eventually_ge_atTop (4 * m + 4)] with i hi p hp
    have h : ∃ j : ℕ, p ∈ Riemannian.ball (g i) (x i) (j : ℕ) := ⟨m, hp⟩
    have hjm : Nat.find h ≤ m := Nat.find_min' h hp
    have hmem : Nat.find h ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    obtain ⟨hs, h0, hb⟩ := hdata i p (Nat.find h) (fun j hj => Nat.find_min h hj)
      ((show 4 * Nat.find h + 4 ≤ 4 * m + 4 by omega).trans (hi.trans hφ.le_apply)) (Nat.find_spec h)
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (ρ m) ⊆
        Metric.ball 0 (ι' (Nat.find h)) :=
      Metric.ball_subset_ball (Finset.inf'_le _ hmem)
    exact ⟨hs ▸ hsub, h0, fun y hy => ⟨(hb y (hsub hy)).1,
      fun k => ((hb y (hsub hy)).2 k).trans (Finset.le_sup' (fun j => c' j k) hmem)⟩⟩
  refine ⟨χ, ρ, hχ, fun m => (Finset.lt_inf'_iff _).2 fun j _ => hι' j, fun m => ?_, fun m => ?_,
    fun m k => ⟨Cb m k, ?_⟩⟩ <;> filter_upwards [key m] with i h p hp
  · exact ⟨(h p hp).1, (h p hp).2.1⟩
  · exact fun y hy w => le_trans (by nlinarith [sq_nonneg ‖w‖]) (((h p hp).2.2 y hy).1 w)
  · exact fun y hy => ((h p hp).2.2 y hy).2 k

end Geometrisation
