/-
The blow-up at infinity of a kappa solution of positive asymptotic volume ratio.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowUpAtInfinity.Line
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.VolumeBound

/-!
# Blow-ups at infinity at positive volume ratio

* `Riemannian.KappaSolutions.HasNonnegSectionalCurvature.le_volumeMeasure_closedBall`: a lower
  bound for the volume ratios about one point is one, up to `2 ^ n`, about every point.
* `Riemannian.KappaSolutions.IsKappaSolution.exists_line_limit`: if at the time zero `R d(o, ·)²`
  is unbounded and the volume ratios about `o` are bounded below, some kappa solution contains a
  line at the time zero and has volume ratios bounded below, given that blow-up limits exist.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Riemannian.KappaSolutions

variable {n : ℕ} {κ θ : ℝ}

/-- **Volume ratios about every point.** -/
theorem HasNonnegSectionalCurvature.le_volumeMeasure_closedBall {M : Type*} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]
    [BorelSpace M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    (hK : HasNonnegSectionalCurvature g) (hg : IsComplete g)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    {o : M} (hvol : ∀ r : ℝ, 0 < r → ENNReal.ofReal (θ * r ^ n) ≤
      Riemannian.volumeMeasure g (Metric.closedBall o r))
    (y : M) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (θ / 2 ^ n * r ^ n) ≤ Riemannian.volumeMeasure g (Metric.closedBall y r) := by
  set L := 2 * max (dist o y) r with hL
  have hrL : r ≤ L := by linarith [le_max_right (dist o y) r]
  have hL0 : 0 < L := hr.trans_le hrL
  have h1 := hK.pow_mul_volumeMeasure_closedBall_le hg hd y (r / L)
    ⟨div_pos hr hL0, (div_le_one hL0).2 hrL⟩ L
  rw [div_mul_cancel₀ r hL0.ne'] at h1
  refine le_trans ?_ h1
  calc ENNReal.ofReal (θ / 2 ^ n * r ^ n)
      = ENNReal.ofReal (r / L) ^ n * ENNReal.ofReal (θ * (L / 2) ^ n) := by
        rw [← ENNReal.ofReal_pow (div_nonneg hr.le hL0.le), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_pow, div_pow]
        field_simp
    _ ≤ _ := by
        gcongr
        refine (hvol _ (half_pos hL0)).trans (measure_mono (Metric.closedBall_subset_closedBall' ?_))
        linarith [le_max_left (dist o y) r]

/-- **The blow-up at infinity contains a line.** -/
theorem IsKappaSolution.exists_line_limit {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    (hlim : HasBlowUpLimits.{u} n κ) (h : IsKappaSolution κ g) {o : M} (hθ : 0 < θ)
    (hvol : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (θ * r ^ n) ≤ Riemannian.volumeMeasure (g 0) (ball (g 0) o r))
    (hunb : ¬∃ A, ∀ x r, 0 ≤ r →
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g 0).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) o x = ENNReal.ofReal r) →
        Global.scal (g 0) x * r ^ 2 ≤ A) :
    ∃ (H : Type) (_ : MetricSpace H) (_ : ConnectedSpace H) (_ : ProperSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) H) (_ : IsManifold (𝓡 n) ∞ H)
      (_ : MeasurableSpace H) (_ : BorelSpace H)
      (h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : H => TangentSpace (𝓡 n) x)) (p : H) (θ' : ℝ),
      IsKappaSolution κ h ∧
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨(h 0).toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b)) ∧
      (∃ σ : ℝ → H, Isometry σ) ∧ 0 < θ' ∧
      ∀ r : ℝ, 0 < r →
        ENNReal.ofReal (θ' * r ^ n) ≤ Riemannian.volumeMeasure (h 0) (Metric.closedBall p r) := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace (g 0)
  let _ : MetricSpace M := m.replaceTopology hm.symm
  have := properSpace_of_isComplete (g 0) (h.isComplete 0 le_rfl) hd
  have hball := ball_eq_metricBall (g := g 0) hd
  have hunb' : ∀ L : ℝ, ∃ x, L ≤ Global.scal (g 0) x * dist x o ^ 2 := by
    by_contra! hcon
    obtain ⟨L, hL⟩ := hcon
    refine hunb ⟨L, fun x r hr hx => ?_⟩
    rw [hd, ENNReal.ofReal_eq_ofReal_iff dist_nonneg hr] at hx
    rw [← hx, dist_comm]
    exact (hL x).le
  obtain ⟨y, hQ, hfar, hscale, hle⟩ :=
    exists_picking_sequence (Global.contMDiff_scal (g 0)).continuous o hunb'
  set Q : ℕ → ℝ := fun k => Global.scal (g 0) (y k)
  set g' : ℕ → ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) := fun k t => scaleMetric (g (t / Q k)) (Q k)
  have hg0 : ∀ k, g' k 0 = scaleMetric (g 0) (Q k) := fun k => by simp [g']
  have hsq : ∀ k, 0 < √(Q k) := fun k => Real.sqrt_pos.2 (hQ k)
  have hscal : ∀ k z, Global.scal (g' k 0) z = (Q k)⁻¹ * Global.scal (g 0) z := fun k z => by
    rw [hg0, Global.scal_scaleMetric (hQ k)]
  have hball' : ∀ k z s, ball (g' k 0) z s = Metric.ball z (s / √(Q k)) := fun k z s => by
    rw [hg0, show s = √(Q k) * (s / √(Q k)) from (mul_div_cancel₀ s (hsq k).ne').symm,
      ball_scaleMetric (hQ k), hball, mul_div_cancel_left₀ _ (hsq k).ne']
  obtain ⟨φ, H, i1, i2, i3, i4, i5, i6, i7, hH, p, F, hφ, hsol, hdH, hF⟩ := hlim (fun _ => M) g' y
    (fun k => (k : ℝ)) tendsto_natCast_atTop_atTop (fun k => h.rescale (hQ k))
    (fun k => (hscal k (y k)).trans (inv_mul_cancel₀ (hQ k).ne'))
    fun k z hz => by
      rw [hball', Metric.mem_ball, lt_div_iff₀ (hsq k)] at hz
      rw [hscal, inv_mul_le_iff₀ (hQ k), mul_comm]
      exact hle k z (by rw [mul_comm]; exact hz.le)
  simp only [hg0] at hF
  obtain ⟨σ, hσ, -⟩ := (h.nonneg 0 le_rfl).exists_line_of_isPointedLimit (h.isComplete 0 le_rfl)
    hd hdH (fun i => hQ (φ i)) hF o (hfar.comp hφ.tendsto_atTop) (hscale.comp hφ.tendsto_atTop)
  refine ⟨H, i1, i2, i3, i4, i5, i6, i7, hH, p, θ / (2 ^ n * 4 ^ n * 2 ^ n), hsol, hdH, ⟨σ, hσ⟩,
    by positivity, fun r hr => ?_⟩
  -- the volume ratios of the rescaled metrics
  have hv : ∀ᶠ i in atTop, ENNReal.ofReal (θ / 2 ^ n * (r / 4) ^ n) ≤
      Riemannian.volumeMeasure (scaleMetric (g 0) (Q (φ i)))
        (ball (scaleMetric (g 0) (Q (φ i))) (y (φ i)) (r / 2)) := by
    refine Eventually.of_forall fun i => ?_
    have hs := hsq (φ i)
    rw [show r / 2 = √(Q (φ i)) * (r / 2 / √(Q (φ i))) by field_simp, ball_scaleMetric (hQ _),
      hball, volumeMeasure_scaleMetric (hQ _), Measure.smul_apply, smul_eq_mul,
      show r / 4 = √(Q (φ i)) * (r / 4 / √(Q (φ i))) by field_simp, mul_pow,
      show θ / 2 ^ n * (√(Q (φ i)) ^ n * (r / 4 / √(Q (φ i))) ^ n) =
        √(Q (φ i)) ^ n * (θ / 2 ^ n * (r / 4 / √(Q (φ i))) ^ n) by ring,
      ENNReal.ofReal_mul (by positivity)]
    gcongr
    refine ((h.nonneg 0 le_rfl).le_volumeMeasure_closedBall (h.isComplete 0 le_rfl) hd
      (fun s hs => (hvol s hs).trans (measure_mono (by rw [hball]; exact
        Metric.ball_subset_closedBall))) (y (φ i)) (by positivity)).trans (measure_mono ?_)
    exact Metric.closedBall_subset_ball (div_lt_div_of_pos_right (by linarith) hs)
  have hlim' := hF.ofReal_le_volumeMeasure hdH hv
  rw [show 2 * (r / 2) = r by ring] at hlim'
  refine (ENNReal.mul_le_mul_iff_right (pow_ne_zero n
    (ENNReal.ofReal_pos.2 zero_lt_two).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).1
      ((le_of_eq ?_).trans hlim')
  rw [← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_pow]
  field_simp

end Riemannian.KappaSolutions
