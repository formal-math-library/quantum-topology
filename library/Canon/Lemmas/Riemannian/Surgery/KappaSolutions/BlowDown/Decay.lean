/-
Quadratic decay of the curvature of a kappa solution is fast decay.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedDistance
import Canon.Lemmas.Riemannian.Surgery.Harnack.KappaSolution
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.AsymptoticCone.Identity
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowDown.ChartLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowDown.FastDecay
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowDown.UniformChart

/-!
# No quadratic decay at positive asymptotic volume ratio

If `R d² ≤ A` on a kappa solution of dimension three at the time `0`, then `R d²` tends to zero:
otherwise the blow-downs in charts about far points with `R d² ≥ η` would have a limit whose last
metric is the Hessian of half the squared distance to the vertex, and no cone arises at the last
time.  Decay this fast is impossible at a positive asymptotic volume ratio.

* `Riemannian.KappaSolutions.IsKappaSolution.exists_scal_mul_sq_le`: the fast decay.
* `Riemannian.KappaSolutions.IsKappaSolution.false_of_quadratic_decay`: the conclusion.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace KappaSolutions

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {o : M}

/-- **Bounded `R d²` tends to zero.** -/
theorem IsKappaSolution.exists_scal_mul_sq_le (h : IsKappaSolution κ g)
    {A : ℝ} (hdec : ∀ x r, 0 ≤ r → (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
        ⟨(g 0).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) o x = ENNReal.ofReal r) →
        Global.scal (g 0) x * r ^ 2 ≤ A) :
    ∀ η > 0, ∃ R₀ : ℝ, ∀ x r, (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
        ⟨(g 0).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) o x = ENNReal.ofReal r) → R₀ ≤ r →
        Global.scal (g 0) x * r ^ 2 ≤ η := by
  by_contra! hneg
  obtain ⟨η, hη, hbad⟩ := hneg
  choose x r hxr hrk hηk using fun k : ℕ => hbad ((k : ℝ) + 1)
  have hr : ∀ k, 0 < r k := fun k => lt_of_lt_of_le (by positivity) (hrk k)
  set s : ℕ → ℝ := fun k => r k / 4
  have hs : ∀ k, 0 < s k := fun k => div_pos (hr k) (by norm_num)
  set c : ℕ → ℝ := fun k => (s k ^ 2)⁻¹
  have hc : ∀ k, 0 < c k := fun k => inv_pos.2 (pow_pos (hs k) 2)
  have hsqrt : ∀ k, √(c k) = (s k)⁻¹ := fun k => by
    rw [Real.sqrt_inv, Real.sqrt_sq (hs k).le]
  obtain ⟨m, hm, hd⟩ := exists_metricSpace (g 0)
  subst hm
  let _ := properSpace_of_isComplete (g 0) (h.isComplete 0 le_rfl) hd
  have hX := (h.nonneg 0 le_rfl).isNonnegCurved (h.isComplete 0 le_rfl) hd
  have hox : ∀ k, dist o (x k) = r k := fun k => by
    have := (hd o (x k)).symm.trans (hxr k)
    rwa [ENNReal.ofReal_eq_ofReal_iff dist_nonneg (hr k).le] at this
  set A' := max A 0
  obtain ⟨ρ, ρ', C, D, hρ', hρρ, hρ4, hchart⟩ :=
    exists_uniform_normal_chart (A := A' / 4) (κ := κ) (by positivity) h.kappa_pos
  have h0c : ∀ k, scaleMetric (g (0 / c k)) (c k) = scaleMetric (g 0) (c k) := fun k => by
    rw [zero_div]
  -- the blown down distances
  have hdist : ∀ (k : ℕ) (a b : M),
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
        ⟨(scaleMetric (g (0 / c k)) (c k)).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b / s k)) := fun k a b => by
    have key : ∀ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), g' = scaleMetric (g 0) (c k) →
        (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g'.toRiemannianMetric⟩
        Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (√(c k) * dist a b)) := by
      rintro g' rfl
      exact edist_scaleMetric (hc k) dist_nonneg (hd a b)
    have := key _ (h0c k)
    rwa [hsqrt, inv_mul_eq_div] at this
  have hscal : ∀ k y, Global.scal (scaleMetric (g (0 / c k)) (c k)) y =
      s k ^ 2 * Global.scal (g 0) y := fun k y => by
    rw [h0c, Global.scal_scaleMetric (hc k)]
    simp [c]
  have hA : ∀ k, ∀ y ∈ ball (scaleMetric (g (0 / c k)) (c k)) (x k) 2,
      Global.scal (scaleMetric (g (0 / c k)) (c k)) y ≤ A' / 4 := fun k y hy => by
    rw [ball, mem_ofPred_eq, hdist, ENNReal.ofReal_lt_ofReal_iff two_pos,
      div_lt_iff₀ (hs k)] at hy
    have h1 : r k / 2 ≤ dist o y := by
      have := dist_triangle o y (x k)
      rw [hox, dist_comm y (x k)] at this
      simp only [s] at hy
      linarith
    rw [hscal]
    have h2 : Global.scal (g 0) y * (r k / 2) ^ 2 ≤ A' :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hr k]) h1 2)
        ((h.nonneg 0 le_rfl).scal_nonneg y)).trans ((hdec y _ dist_nonneg (hd o y)).trans (le_max_left _ _))
    simp only [s]
    nlinarith [h2]
  choose χ hflow hlo hb hR hpos hcentre hχ0 hlip hseg using fun k =>
    hchart (h.rescale (hc k)) (x k) (hA k)
  set G : ℕ → ℝ → Coord.Space 3 → Coord.Form 3 :=
    fun k t => chartMetric (scaleMetric (g (t / c k)) (c k)).inner (χ k).symm
  set F : ℕ → Coord.Space 3 → ℝ := fun k y => (dist o (χ k y) / s k) ^ 2 / 2
  have hclose : ∀ k, ∀ y ∈ Metric.ball (0 : Coord.Space 3) ρ,
      ∀ z ∈ Metric.ball (0 : Coord.Space 3) ρ, dist (χ k y) (χ k z) / s k ≤ 2 * dist y z :=
    fun k y hy z hz => by
      have := hlip k y hy z hz
      simp only [hdist] at this
      rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  have hrad : ∀ k, ∀ y ∈ Metric.ball (0 : Coord.Space 3) ρ,
      3 ≤ dist o (χ k y) / s k ∧ dist o (χ k y) / s k ≤ 5 := fun k y hy => by
    have h0 : (0 : Coord.Space 3) ∈ Metric.ball (0 : Coord.Space 3) ρ :=
      Metric.mem_ball_self (hρ'.trans_le hρρ)
    have h1 := hclose k y hy 0 h0
    rw [hχ0, div_le_iff₀ (hs k)] at h1
    have h2 : dist y 0 ≤ 1 / 4 := (Metric.mem_ball.1 hy).le.trans hρ4
    have h3 : dist (χ k y) (x k) ≤ s k := h1.trans (by nlinarith [hs k])
    have h4 := dist_triangle o (χ k y) (x k)
    have h5 := dist_triangle o (x k) (χ k y)
    rw [hox] at h4 h5
    rw [dist_comm (x k)] at h5
    rw [le_div_iff₀ (hs k), div_le_iff₀ (hs k)]
    simp only [s] at h3 ⊢
    constructor <;> linarith
  refine Coord.not_eventually_le_scal_of_nearly_quadratic (G := G) (F := F) (L := 10) (B := 13)
    hρ' hρρ (show 0 < η / 16 by positivity) hflow hlo hb
    (fun j => ⟨D j, fun k => hR k j⟩) hpos (fun k y hy z hz => ?_) (fun k y hy => ?_)
    (fun ε hε => ?_) (Eventually.of_forall fun k => ?_)
  · -- Lipschitz
    have hy' := Metric.ball_subset_ball hρρ hy
    have hz' := Metric.ball_subset_ball hρρ hz
    obtain ⟨u1, u2⟩ := hrad k y hy'
    obtain ⟨w1, w2⟩ := hrad k z hz'
    have h1 : |dist o (χ k y) / s k - dist o (χ k z) / s k| ≤ 2 * dist y z := by
      rw [← sub_div, abs_div, abs_of_pos (hs k)]
      refine le_trans (div_le_div_of_nonneg_right ?_ (hs k).le) (hclose k y hy' z hz')
      rw [dist_comm o, dist_comm o]
      exact abs_dist_sub_le _ _ _
    calc |F k y - F k z| = |dist o (χ k y) / s k - dist o (χ k z) / s k| *
          ((dist o (χ k y) / s k + dist o (χ k z) / s k) / 2) := by
          rw [← abs_of_nonneg (show 0 ≤ (dist o (χ k y) / s k + dist o (χ k z) / s k) / 2 by
            linarith), ← abs_mul]
          congr 1
          simp only [F]
          ring
      _ ≤ 2 * dist y z * 5 := mul_le_mul h1 (by linarith) (by linarith) (by positivity)
      _ = 10 * dist y z := by ring
  · obtain ⟨u1, u2⟩ := hrad k y (Metric.ball_subset_ball hρρ hy)
    rw [abs_of_nonneg (by positivity)]
    show (dist o (χ k y) / s k) ^ 2 / 2 ≤ 13
    nlinarith
  · -- the law of cosines along the geodesics, which are segments
    obtain ⟨Λ, -, hΛ⟩ := hX.exists_forall_abs_sq_dist_sub_le o hε 6
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * Λ)]
      with k hk γ J hγ hJp hJ t ht
    have hsΛ : Λ ≤ s k := by
      simp only [s]
      linarith [hrk k]
    set σ := √(G k 0 (γ 0) (deriv γ 0) (deriv γ 0))
    have hd' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        dist (χ k (γ u)) (χ k (γ w)) = |u - w| * (σ * s k) := by
      have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, u < w →
          dist (χ k (γ u)) (χ k (γ w)) = (w - u) * (σ * s k) := fun u hu w hw huw => by
        have := hseg k γ J hγ hJp hJ u hu w hw huw
        simp only [hdist] at this
        rw [ENNReal.ofReal_eq_ofReal_iff (div_nonneg dist_nonneg (hs k).le)
          (mul_nonneg (by linarith) (Real.sqrt_nonneg _)), div_eq_iff (hs k).ne'] at this
        rw [this]
        simp only [σ, G]
        ring
      intro u hu w hw
      rcases lt_trichotomy u w with hlt | rfl | hlt
      · rw [key u hu w hw hlt, abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
      · simp
      · rw [dist_comm, key w hw u hu hlt, abs_of_pos (sub_pos.2 hlt)]
    have h01 : dist (χ k (γ 0)) (χ k (γ 1)) = σ * s k := by
      rw [hd' 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)]
      simp
    have hseg' : _root_.LocalModels.IsSeg (fun u => χ k (γ u)) (χ k (γ 0)) (χ k (γ 1)) :=
      ⟨rfl, rfl, fun u hu w hw => by rw [h01]; exact hd' u hu w hw⟩
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, dist o (χ k (γ u)) ≤ 6 * s k := fun u hu => by
      have := (hrad k _ (Metric.ball_subset_ball hρρ (hγ.mem u (hJ hu)))).2
      rw [div_le_iff₀ (hs k)] at this
      linarith [hs k]
    have hΛ' := hΛ (s k) hsΛ _ _ _ hseg' (hmem 0 (left_mem_Icc.2 zero_le_one))
      (hmem 1 (right_mem_Icc.2 zero_le_one)) t ht
    rw [h01] at hΛ'
    have hσ : G k 0 (γ 0) (deriv γ 0) (deriv γ 0) = σ ^ 2 := by
      refine (Real.sq_sqrt ?_).symm
      have := hlo k (γ 0) (Metric.ball_subset_ball hρρ (hγ.mem 0 (hJ (left_mem_Icc.2 zero_le_one))))
        (deriv γ 0)
      exact le_trans (by positivity) this
    rw [hσ, show F k (γ t) - ((1 - t) * F k (γ 0) + t * F k (γ 1) - t * (1 - t) / 2 * σ ^ 2) =
      (dist o (χ k (γ t)) ^ 2 - ((1 - t) * dist o (χ k (γ 0)) ^ 2 +
        t * dist o (χ k (γ 1)) ^ 2 - t * (1 - t) * (σ * s k) ^ 2)) / (2 * s k ^ 2) from by
        simp only [F]
        field_simp [(hs k).ne'], abs_div, abs_of_pos (show 0 < 2 * s k ^ 2 by positivity [hs k]),
      div_le_iff₀ (by positivity [hs k])]
    linarith [hΛ', mul_nonneg hε.le (sq_nonneg (s k))]
  · show η / 16 ≤ Coord.scal (chartMetric (scaleMetric (g (0 / c k)) (c k)).inner (χ k).symm) 0
    rw [hcentre k, hscal]
    simp only [s]
    linarith [hηk k]

/-- **No quadratic decay at positive asymptotic volume ratio.** -/
theorem IsKappaSolution.false_of_quadratic_decay (h : IsKappaSolution κ g) {θ : ℝ} (hθ : 0 < θ)
    (hvol : ∀ r : ℝ, 0 < r → ENNReal.ofReal (θ * r ^ 3) ≤
      Riemannian.volumeMeasure (g 0) (ball (g 0) o r))
    {A : ℝ} (hdec : ∀ x r, 0 ≤ r → (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
        ⟨(g 0).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) o x = ENNReal.ofReal r) →
        Global.scal (g 0) x * r ^ 2 ≤ A) : False :=
  h.false_of_fast_decay hθ hvol
    (h.exists_scal_mul_sq_le hdec)

end KappaSolutions

end Riemannian
