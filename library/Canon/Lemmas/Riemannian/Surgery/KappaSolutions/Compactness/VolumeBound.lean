/-
Large volume bounds the curvature of a kappa solution.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedVolume
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CurvatureBound
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Large volume bounds the curvature

If a ball of radius `r` in a slice of a kappa solution has volume at least `w rⁿ`, then `R r²` is
bounded at its centre, and at bounded distance on the scale `r`, by a constant that depends only
on `w`, the dimension and `κ`.  Otherwise point picking gives blow-ups with `R ≤ 4` on larger and
larger balls, whose limit is a kappa solution with positive asymptotic volume ratio.  The
existence of such limits and the absence of such solutions are hypotheses.

## Main results

* `Riemannian.KappaSolutions.HasBlowUpLimits`, `HasZeroVolumeRatio`: the two hypotheses.
* `Riemannian.KappaSolutions.exists_scal_mul_sq_le`: the bound at the centre.
* `Riemannian.KappaSolutions.exists_scal_mul_sq_le_of_mem_ball`: the bound at bounded distance.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Riemannian.KappaSolutions

/-- Pointed kappa solutions with scalar curvature one at the base points and at most four on
balls of radii tending to infinity at the time zero have a subsequence whose slices at the time
zero converge to the slice of a kappa solution. -/
def HasBlowUpLimits (n : ℕ) (κ : ℝ) : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
    [∀ i, ConnectedSpace (M i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M i => TangentSpace (𝓡 n) x)) (x : ∀ i, M i) (A : ℕ → ℝ),
    Tendsto A atTop atTop → (∀ i, IsKappaSolution κ (g i)) →
    (∀ i, Global.scal (g i 0) (x i) = 1) →
    (∀ i, ∀ y ∈ ball (g i 0) (x i) (A i), Global.scal (g i 0) y ≤ 4) →
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ConnectedSpace H) (_ : ProperSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) H) (_ : IsManifold (𝓡 n) ∞ H)
      (_ : MeasurableSpace H) (_ : BorelSpace H)
      (h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : H => TangentSpace (𝓡 n) x)) (p : H) (F : ∀ i, H → M (φ i)),
      StrictMono φ ∧ IsKappaSolution κ h ∧
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨(h 0).toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b)) ∧
      IsPointedLimit atTop (fun i => g (φ i) 0) (fun i => x (φ i)) (h 0) p F

/-- No kappa solution has positive asymptotic volume ratio at the time zero. -/
def HasZeroVolumeRatio (n : ℕ) (κ : ℝ) : Prop :=
  ∀ (H : Type) [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
    [MeasurableSpace H] [BorelSpace H]
    (h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x)), IsKappaSolution κ h →
    ∀ (p : H) (θ : ℝ), 0 < θ →
      ∃ r > 0, Riemannian.volumeMeasure (h 0) (ball (h 0) p r) < ENNReal.ofReal (θ * r ^ n)

variable {n : ℕ} {κ : ℝ}

section Picking

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- A ball of large volume and large curvature at its centre yields, after rescaling, a solution
with `R = 1` at a base point, `R ≤ 4` on a large ball and large balls about the base point. -/
theorem IsKappaSolution.exists_blowUp (h : IsKappaSolution κ g) {w A : ℝ} (hA : 0 < A) {x : M}
    {r : ℝ} (hr : 0 < r)
    (hvol : ENNReal.ofReal (w * r ^ n) ≤ Riemannian.volumeMeasure (g 0) (ball (g 0) x r))
    (hR : (2 * A) ^ 2 < Global.scal (g 0) x * r ^ 2) :
    ∃ (g' : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)) (y : M),
      IsKappaSolution κ g' ∧ Global.scal (g' 0) y = 1 ∧
      (∀ z ∈ ball (g' 0) y A, Global.scal (g' 0) z ≤ 4) ∧
      ∀ s ∈ Ioc 0 A, ENNReal.ofReal (w / 2 ^ n * s ^ n) ≤
        Riemannian.volumeMeasure (g' 0) (ball (g' 0) y (2 * s)) := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace (g 0)
  let _ : MetricSpace M := m.replaceTopology hm.symm
  have hball := ball_eq_metricBall (g := g 0) hd
  obtain ⟨y, hy, hys, hpick⟩ : ∃ y, 0 < Global.scal (g 0) y ∧
      (∀ s ∈ Ioc 0 (A / √(Global.scal (g 0) y)), ENNReal.ofReal (w / 2 ^ n * s ^ n) ≤
        Riemannian.volumeMeasure (g 0) (Metric.closedBall y s)) ∧
      ∀ z, dist z y ≤ A / √(Global.scal (g 0) y) →
        Global.scal (g 0) z ≤ 4 * Global.scal (g 0) y := by
    by_contra! hcon
    refine hR.not_ge (h.scal_mul_sq_le_of_picking le_rfl hd hA
      (fun y hy hys => hcon y hy hys) hr (hvol.trans (measure_mono ?_)))
    rw [hball]
    exact Metric.ball_subset_closedBall
  set Q := Global.scal (g 0) y
  have hQ : 0 < √Q := Real.sqrt_pos.2 hy
  have h0 : scaleMetric (g ((0 : ℝ) / Q)) Q = scaleMetric (g 0) Q := by rw [zero_div]
  refine ⟨fun t => scaleMetric (g (t / Q)) Q, y, h.rescale hy, ?_, fun z hz => ?_, fun s hs => ?_⟩
  · show Global.scal (scaleMetric (g (0 / Q)) Q) y = 1
    rw [h0, Global.scal_scaleMetric hy, inv_mul_cancel₀ hy.ne']
  · simp only [h0] at hz ⊢
    rw [show A = √Q * (A / √Q) by field_simp, ball_scaleMetric hy, hball] at hz
    rw [Global.scal_scaleMetric hy, inv_mul_le_iff₀ hy, mul_comm]
    exact hpick z (Metric.mem_ball.1 hz).le
  · simp only [h0]
    obtain ⟨s', rfl⟩ : ∃ s', s = √Q * s' := ⟨s / √Q, by field_simp⟩
    have hs' : 0 < s' := pos_of_mul_pos_right hs.1 hQ.le
    rw [show 2 * (√Q * s') = √Q * (2 * s') by ring, ball_scaleMetric hy,
      volumeMeasure_scaleMetric hy, Measure.smul_apply, smul_eq_mul, mul_pow,
      show w / 2 ^ n * (√Q ^ n * s' ^ n) = √Q ^ n * (w / 2 ^ n * s' ^ n) by ring,
      ENNReal.ofReal_mul (by positivity)]
    gcongr
    refine (hys s' ⟨hs', (le_div_iff₀' hQ).2 hs.2⟩).trans (measure_mono ?_)
    rw [hball]
    exact Metric.closedBall_subset_ball (by linarith)

end Picking

/-- **Large volume bounds the curvature at the centre.** -/
theorem exists_scal_mul_sq_le (hlim : HasBlowUpLimits.{u} n κ) (havr : HasZeroVolumeRatio n κ)
    {w : ℝ} (hw : 0 < w) :
    ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)), IsKappaSolution κ g →
      ∀ t ≤ 0, ∀ (x : M) (r : ℝ), 0 < r →
        ENNReal.ofReal (w * r ^ n) ≤ Riemannian.volumeMeasure (g t) (ball (g t) x r) →
        Global.scal (g t) x * r ^ 2 ≤ C := by
  by_contra! hcon
  have hpick : ∀ i : ℕ, ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)) (y : M),
      IsKappaSolution κ g ∧ Global.scal (g 0) y = 1 ∧
      (∀ z ∈ ball (g 0) y (i + 1), Global.scal (g 0) z ≤ 4) ∧
      ∀ s ∈ Ioc (0 : ℝ) (i + 1), ENNReal.ofReal (w / 2 ^ n * s ^ n) ≤
        Riemannian.volumeMeasure (g 0) (ball (g 0) y (2 * s)) := fun i => by
    obtain ⟨M, _, _, _, _, _, _, _, g, hg, t, ht, x, r, hr, hvol, hR⟩ :=
      hcon ((2 * ((i : ℝ) + 1)) ^ 2)
    obtain ⟨g', y, hg', h1, h2, h3⟩ := (hg.comp_add ht).exists_blowUp (A := (i : ℝ) + 1) (by positivity) hr
      (w := w) (x := x) (by simpa using hvol) (by simpa using hR)
    exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, g', y, hg', h1, h2, h3⟩
  choose M iT iH iC iCh iM iMe iB g y hg h1 h2 h3 using hpick
  obtain ⟨φ, H, _, _, _, _, _, _, _, h, p, F, hφ, hh, hd, hF⟩ := @hlim M iT iH iC iCh iM iMe iB g y
    (fun i => i + 1) (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop) hg h1 h2
  -- the limit has positive volume ratio
  obtain ⟨r, hr, hlt⟩ := havr H h hh p (w / (2 ^ n * (2 ^ n * 8 ^ n))) (by positivity)
  have hev : ∀ᶠ i in atTop, ENNReal.ofReal (w / 2 ^ n * (r / 8) ^ n) ≤
      Riemannian.volumeMeasure (g (φ i) 0) (ball (g (φ i) 0) (y (φ i)) (2 * (r / 8))) := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop ⌈r / 8⌉₊)] with i hi
    exact h3 (φ i) _ ⟨by positivity,
      (Nat.le_ceil _).trans ((Nat.cast_le.2 hi).trans (le_add_of_nonneg_right zero_le_one))⟩
  have hle := (hF.ofReal_le_volumeMeasure hd hev).trans
    (mul_le_mul' le_rfl (measure_mono (μ := Riemannian.volumeMeasure (h 0))
      (Metric.closedBall_subset_ball (show 2 * (2 * (r / 8)) < r by linarith))))
  rw [← ball_eq_metricBall hd p r] at hle
  refine hlt.not_ge ((ENNReal.mul_le_mul_iff_right (pow_ne_zero n
    (ENNReal.ofReal_pos.2 zero_lt_two).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).1
      (le_trans (le_of_eq ?_) hle))
  rw [← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_pow]
  field_simp

/-- **Large volume bounds the curvature at bounded distance.** -/
theorem exists_scal_mul_sq_le_of_mem_ball (hlim : HasBlowUpLimits.{u} n κ)
    (havr : HasZeroVolumeRatio n κ) {w : ℝ} (hw : 0 < w) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)), IsKappaSolution κ g →
      ∀ t ≤ 0, ∀ (x : M) (r : ℝ), 0 < r →
        ENNReal.ofReal (w * r ^ n) ≤ Riemannian.volumeMeasure (g t) (ball (g t) x r) →
        ∀ y ∈ ball (g t) x (D * r), Global.scal (g t) y * r ^ 2 ≤ C := by
  have hC : ∀ v : ℝ, ∃ C : ℝ, 0 < v →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)), IsKappaSolution κ g →
      ∀ t ≤ 0, ∀ (x : M) (r : ℝ), 0 < r →
        ENNReal.ofReal (v * r ^ n) ≤ Riemannian.volumeMeasure (g t) (ball (g t) x r) →
        Global.scal (g t) x * r ^ 2 ≤ C := fun v => by
    by_cases hv : 0 < v
    · obtain ⟨C, hC⟩ := exists_scal_mul_sq_le hlim havr hv
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose C hC using hC
  refine ⟨max (C (w / (1 + D) ^ n / 2 ^ n) / 4) 0, ?_⟩
  intro M _ _ _ _ _ _ _ g hg t ht x r hr hvol y hy
  obtain ⟨m, hm, hd⟩ := exists_metricSpace (g t)
  let _ : MetricSpace M := m.replaceTopology hm.symm
  have hball := ball_eq_metricBall (g := g t) hd
  rw [hball] at hy
  refine mul_sq_le_of_dist_le
    (fun o => (hg.nonneg t ht).pow_mul_volumeMeasure_closedBall_le (hg.isComplete t ht) hd o)
    (C := fun v => C (v / 2 ^ n) / 4) (R := Global.scal (g t)) (fun v hv x r hr hvol => ?_)
    hw hr hD (hvol.trans ?_) (Metric.mem_ball.1 hy).le
  · have := hC (v / 2 ^ n) (by positivity) M g hg t ht x (2 * r) (by positivity) ?_
    · linarith
    rw [show v / 2 ^ n * (2 * r) ^ n = v * r ^ n by rw [mul_pow]; field_simp]
    refine hvol.trans (measure_mono ?_)
    rw [hball]
    exact Metric.closedBall_subset_ball (by linarith)
  · rw [hball]
    exact measure_mono Metric.ball_subset_closedBall

end Riemannian.KappaSolutions
