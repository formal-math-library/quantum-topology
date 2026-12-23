/-
Scale-invariant bounds for the early slices of a compact kappa solution on a surface.
-/
import Canon.Lemmas.Riemannian.Coordinate.Surface
import Canon.Lemmas.Riemannian.Geodesic.IndexForm
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSlices.Harnack

/-!
# The slices of a compact kappa solution on a surface

* `Riemannian.Global.riemannianEDist_le_of_le_scal`: a complete surface with `R ≥ k > 0` has
  diameter at most `√(24 / k)`.
* `Riemannian.KappaSolutions.exists_separated_points`: in a connected metric space a point has
  many points near it that are far from each other, unless the space is small.
* `Riemannian.KappaSolutions.IsKappaSolution.exists_surface_bounds`: if the total curvature `c`
  does not depend on time, so that the area grows by `c` backwards, then at times `t ≤ -2` the
  products `R · area` lie between positive constants and `diam² ≤ C · area`.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Global

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- **Myers' bound for surfaces**: a complete surface with scalar curvature at least `k > 0` has
diameter at most `√(24 / k)`. -/
theorem riemannianEDist_le_of_le_scal
    {g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)} (hg : IsComplete g) {k : ℝ} (hk : 0 < k)
    (h : ∀ z, k ≤ scal g z) (x y : M) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 2) x y ≤ ENNReal.ofReal (√(24 / k)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨m, -, hd⟩ := Riemannian.exists_metricSpace g
  set L := (Manifold.riemannianEDist (𝓡 2) x y).toReal
  have hL : Manifold.riemannianEDist (𝓡 2) x y = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal (hd x y ▸ ENNReal.ofReal_ne_top)).symm
  rw [hL]
  rcases (ENNReal.toReal_nonneg : 0 ≤ L).eq_or_lt with h0 | h0
  · exact ENNReal.ofReal_le_ofReal (h0.symm.trans_le (Real.sqrt_nonneg _))
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  obtain ⟨γ, δ, hδ, hγ0, hγL, hγ, hmin⟩ := exists_minimal_geodesic g h0 hL
    (isCompact_setOf_riemannianEDist_le g hg x L)
  have hmem : ∀ s ∈ Icc 0 L, s ∈ Ioo (-δ) (L + δ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hric : ∀ s ∈ Icc 0 L, (((2 : ℕ) : ℝ) - 1) * (k / 2) ≤ ricciAlong g γ s := fun s hs => by
    set e := chartAt (EuclideanSpace ℝ (Fin 2)) (γ s)
    have he : e ∈ atlas (EuclideanSpace ℝ (Fin 2)) M := chart_mem_atlas _ (γ s)
    have hgeo := hγ s (hmem s hs)
    obtain ⟨-, -, -, -, J, hsJ, hm, hJ⟩ := hgeo.1.exists_chart he (mem_chart_source _ _)
    rw [ricciAlong_eq he hm hJ hsJ,
      Coord.ricci_eq_half_scal_mul (isMetricOn_chartMetric g he) (e.map_source (hm hsJ)),
      hgeo.2 e he (mem_chart_source _ _), ← scal_eq g he (mem_chart_source _ _)]
    norm_num
    linarith [h (γ s)]
  have h12 := sq_length_le_of_le_ricciAlong (le_refl 2) h0 (fun s hs => hγ s (hmem s hs))
    (by rw [hγ0, hγL]; exact hL) hric
  rw [le_div_iff₀ hk]
  linarith

end Global

namespace KappaSolutions

/-- Unless a connected space lies within `2 r N` of the point `x`, there are `N` points near
`x` whose distances from each other are at least `2 r`. -/
theorem exists_separated_points {X : Type*} [MetricSpace X] [PreconnectedSpace X] {x y : X}
    {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (h : 2 * r * N ≤ dist x y) :
    ∃ p : Fin N → X, (∀ i, dist x (p i) ≤ 2 * r * N) ∧
      Pairwise fun i j => 2 * r ≤ dist (p i) (p j) := by
  have hp : ∀ i : Fin N, ∃ z, dist x z = 2 * r * (i : ℕ) := fun i => by
    have hi : 2 * r * ((i : ℕ) : ℝ) ≤ dist x y := le_trans (by gcongr; exact i.2.le) h
    obtain ⟨z, hz⟩ := intermediate_value_univ x y (continuous_const.dist continuous_id)
      (show 2 * r * ((i : ℕ) : ℝ) ∈ Icc (dist x x) (dist x y) from
        ⟨(dist_self x).trans_le (by positivity), hi⟩)
    exact ⟨z, hz⟩
  choose p hp using hp
  refine ⟨p, fun i => (hp i).trans_le (by gcongr; exact i.2.le), fun i j hij => ?_⟩
  wlog hlt : (i : ℕ) < j generalizing i j
  · rw [dist_comm]
    exact this j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) fun e => hij (Fin.ext e.symm))
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
  have h2 := dist_triangle x (p i) (p j)
  rw [hp i, hp j] at h2
  nlinarith

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}

/-- Either every point is near a point of curvature at least `r⁻²`, or the slice is small. -/
theorem IsKappaSolution.exists_scal_ge_or_small (h : IsKappaSolution κ g) {s r : ℝ} (hs : s ≤ 0)
    (hr : 0 < r) {N : ℕ}
    (hN : (Riemannian.volumeMeasure (g s) univ).toReal < κ * r ^ 2 * N) (x : M) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨(g s).toRiemannianMetric⟩
    (∃ z, Manifold.riemannianEDist (𝓡 2) x z ≤ ENNReal.ofReal ((2 * N + 1) * r) ∧
        (r ^ 2)⁻¹ ≤ Global.scal (g s) z) ∨
      ∀ y, Manifold.riemannianEDist (𝓡 2) x y ≤ ENNReal.ofReal ((2 * N + 1) * r) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨(g s).toRiemannianMetric⟩
  obtain ⟨m, hm, hd⟩ := Riemannian.exists_metricSpace (g s)
  by_contra hcon
  simp only [not_or, not_exists, not_and, not_le, not_forall] at hcon
  obtain ⟨hlow, y, hy⟩ := hcon
  rw [hd, ENNReal.ofReal_lt_ofReal_iff'] at hy
  subst hm
  obtain ⟨p, hpx, hpp⟩ := exists_separated_points (x := x) (y := y) hr.le N
    (le_trans (by nlinarith) hy.1.le)
  have hball : ∀ i, Riemannian.ball (g s) (p i) r = Metric.ball (p i) r := fun i =>
    ball_eq_metricBall hd (p i) r
  have hvol : ∀ i, ENNReal.ofReal (κ * r ^ 2) ≤
      Riemannian.volumeMeasure (g s) (Metric.ball (p i) r) := fun i => by
    rw [← hball i]
    refine h.noncollapsed s hs (p i) r hr fun z hz => ?_
    rw [hball i, Metric.mem_ball'] at hz
    rw [Global.curvatureNorm_eq_abs_scal, abs_of_nonneg ((h.nonneg s hs).scal_nonneg z)]
    refine (hlow z ?_).le
    rw [hd]
    exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle x (p i) z, hpx i])
  have hsum : ENNReal.ofReal (κ * r ^ 2 * N) ≤ Riemannian.volumeMeasure (g s) univ :=
    calc ENNReal.ofReal (κ * r ^ 2 * N)
        = ∑ _i : Fin N, ENNReal.ofReal (κ * r ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul' (Nat.cast_nonneg N), ENNReal.ofReal_natCast, mul_comm]
      _ ≤ ∑ i, Riemannian.volumeMeasure (g s) (Metric.ball (p i) r) :=
          Finset.sum_le_sum fun i _ => hvol i
      _ ≤ _ := sum_measure_le_measure_univ (fun i _ => Metric.isOpen_ball.measurableSet.nullMeasurableSet)
          fun i _ j _ hij => (Metric.ball_disjoint_ball (by linarith [hpp hij])).aedisjoint
  have := isFiniteMeasure_volumeMeasure (g s)
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at hsum
  linarith

/-- **Scale-invariant bounds for the early slices.** If the total curvature of a compact kappa
solution on a surface is the constant `c`, so that the area grows by `c` backwards, then `R · area`
is bounded above and below at times `t ≤ -2`, and the diameter is at most a multiple of the square
root of the area. -/
theorem IsKappaSolution.exists_surface_bounds (h : IsKappaSolution κ g)
    {c : ℝ} (hc : 0 < c)
    (hint : ∀ t ≤ 0, ∫ x, Global.scal (g t) x ∂Riemannian.volumeMeasure (g t) = c)
    (harea : ∀ t ≤ 0, (Riemannian.volumeMeasure (g t) univ).toReal =
      (Riemannian.volumeMeasure (g 0) univ).toReal + c * -t) :
    ∃ δ C, 0 < δ ∧ 0 < C ∧ ∀ t ≤ (-2 : ℝ), ∀ x,
      δ ≤ Global.scal (g t) x * (Riemannian.volumeMeasure (g t) univ).toReal ∧
      Global.scal (g t) x * (Riemannian.volumeMeasure (g t) univ).toReal ≤ C ∧
      ∀ y, letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) :=
          ⟨(g t).toRiemannianMetric⟩
        Manifold.riemannianEDist (𝓡 2) x y ≤
          ENNReal.ofReal (C * √((Riemannian.volumeMeasure (g t) univ).toReal)) := by
  set A := (Riemannian.volumeMeasure (g 0) univ).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hκ := h.kappa_pos
  set N := ⌊(A + 2 * c) / κ⌋₊ + 1
  have hN : A + 2 * c < κ * N := by
    have := Nat.lt_floor_add_one ((A + 2 * c) / κ)
    rw [div_lt_iff₀ hκ] at this
    push_cast [N]
    linarith
  set L₀ : ℝ := 2 * N + 1
  have hL₀ : 0 < L₀ := by positivity
  set k := Real.exp (-(L₀ ^ 2 / 4))
  have hk : 0 < k := Real.exp_pos _
  -- the diameter
  set C₁ := max (2 * L₀) (√(24 / k))
  have hC₁ : 0 < C₁ := lt_max_of_lt_left (by positivity)
  have hdiam : ∀ u ≤ (-1 : ℝ), ∀ x y : M,
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨(g u).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 2) x y ≤ ENNReal.ofReal (C₁ * √(-u)) := fun u hu x y => by
    set r := √(-u)
    have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
    have hr2 : r ^ 2 = -u := Real.sq_sqrt (by linarith)
    have hN' : (Riemannian.volumeMeasure (g (2 * u)) univ).toReal < κ * r ^ 2 * N := by
      rw [harea _ (by linarith), hr2]
      nlinarith
    by_cases hall : ∀ z : M, ∃ w, (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) :=
          ⟨(g (2 * u)).toRiemannianMetric⟩
        Manifold.riemannianEDist (𝓡 2) z w ≤ ENNReal.ofReal (L₀ * r)) ∧
        (r ^ 2)⁻¹ ≤ Global.scal (g (2 * u)) w
    · have hlow : ∀ z, k / r ^ 2 ≤ Global.scal (g u) z := fun z => by
        obtain ⟨w, hzw, hw⟩ := hall z
        let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) :=
          ⟨(g (2 * u)).toRiemannianMetric⟩
        have hH' := h.scal_le_mul_exp (by norm_num) (show 2 * u < u by linarith) (by linarith)
          (by positivity : 0 ≤ L₀ * r) (z := w) (x := z)
          (Manifold.riemannianEDist_comm.trans_le hzw)
        rw [show (L₀ * r) ^ 2 / (4 * (u - 2 * u)) = L₀ ^ 2 / 4 by
          rw [mul_pow, hr2, show 4 * (u - 2 * u) = 4 * -u by ring, ← div_div,
            mul_div_right_comm, mul_div_cancel_right₀ _ (by linarith : -u ≠ 0)]] at hH'
        have := mul_le_mul_of_nonneg_right (hw.trans hH') hk.le
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
          inv_mul_eq_div] at this
        exact this
      refine (Global.riemannianEDist_le_of_le_scal (h.isComplete u (by linarith)) (by positivity)
        hlow x y).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_div_eq_mul_div, mul_comm (24 : ℝ), mul_div_assoc,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, mul_comm r]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
    · obtain ⟨z, hz⟩ := not_forall.1 hall
      have hsmall := (h.exists_scal_ge_or_small (show 2 * u ≤ 0 by linarith) hr hN' z).resolve_left
        fun ⟨w, hw⟩ => hz ⟨w, hw⟩
      refine (h.edist_le (show 2 * u ≤ u by linarith) (by linarith) x y).trans ?_
      let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) :=
        ⟨(g (2 * u)).toRiemannianMetric⟩
      refine (Manifold.riemannianEDist_triangle (y := z)).trans ?_
      refine (add_le_add (Manifold.riemannianEDist_comm.trans_le (hsmall x)) (hsmall y)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (le_trans (le_of_eq (by simp only [L₀]; ring)) (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le))
  -- averages of the curvature
  have havg : ∀ t ≤ 0, (∃ z, c ≤ Global.scal (g t) z * (A + c * -t)) ∧
      ∃ z, Global.scal (g t) z * (A + c * -t) ≤ c := fun t ht => by
    have hcont := (Global.contMDiff_scal (g t)).continuous
    have := isFiniteMeasure_volumeMeasure (g t)
    obtain ⟨zM, -, hzM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
    obtain ⟨zm, -, hzm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
    have hi := Global.integrable_of_continuous (g t) hcont
    refine ⟨⟨zM, ?_⟩, ⟨zm, ?_⟩⟩
    · have := integral_mono hi (integrable_const _) fun z => hzM (mem_univ z)
      rwa [integral_const, smul_eq_mul, measureReal_def, hint t ht, harea t ht, mul_comm] at this
    · have := integral_mono (integrable_const _) hi fun z => hzm (mem_univ z)
      rwa [integral_const, smul_eq_mul, measureReal_def, hint t ht, harea t ht, mul_comm] at this
  set E := Real.exp (C₁ ^ 2 / 2)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨c ^ 2 / ((A + 2 * c) * E), max (2 * E * (A + c)) (C₁ / √c), by positivity,
    lt_max_of_lt_left (by positivity), fun t ht x => ?_⟩
  rw [harea t (by linarith)]
  refine ⟨?_, ?_, fun y => ?_⟩
  · -- the bound from below, from the average at twice the time
    obtain ⟨z, hz⟩ := (havg (2 * t) (by linarith)).1
    have hH' := h.scal_le_mul_exp (by norm_num) (show 2 * t < t by linarith) (by linarith)
      (by positivity) (z := z) (x := x) (hdiam (2 * t) (by linarith) z x)
    rw [show (C₁ * √(-(2 * t))) ^ 2 / (4 * (t - 2 * t)) = C₁ ^ 2 / 2 by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have : t ≠ 0 := by linarith
      field_simp
      ring] at hH'
    have hR := (h.nonneg t (by linarith)).scal_nonneg x
    have h1 : c ≤ Global.scal (g t) x * E * (A + c * -(2 * t)) :=
      hz.trans (mul_le_mul_of_nonneg_right hH' (by nlinarith))
    have h2 : A + c * -(2 * t) ≤ (A + 2 * c) * -t := by nlinarith
    have h3 : c ≤ Global.scal (g t) x * E * ((A + 2 * c) * -t) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h4 : c * -t ≤ A + c * -t := le_add_of_nonneg_left hA
    rw [div_le_iff₀ (by positivity)]
    calc c ^ 2 = c * c := sq c
      _ ≤ c * (Global.scal (g t) x * E * ((A + 2 * c) * -t)) :=
          mul_le_mul_of_nonneg_left h3 hc.le
      _ = Global.scal (g t) x * (c * -t) * ((A + 2 * c) * E) := by ring
      _ ≤ _ := by gcongr
  · -- the bound from above, from the average at half the time
    obtain ⟨z, hz⟩ := (havg (t / 2) (by linarith)).2
    have hH' := h.scal_le_mul_exp (by norm_num) (show t < t / 2 by linarith) (by linarith)
      (by positivity) (z := x) (x := z) (hdiam t (by linarith) x z)
    rw [show (C₁ * √(-t)) ^ 2 / (4 * (t / 2 - t)) = C₁ ^ 2 / 2 by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have : t ≠ 0 := by linarith
      field_simp
      ring] at hH'
    refine le_trans ?_ (le_max_left _ _)
    have hR := (h.nonneg (t / 2) (by linarith)).scal_nonneg z
    have h1 : Global.scal (g (t / 2)) z * (c * -(t / 2)) ≤ c :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) hR).trans hz
    have h2 : Global.scal (g (t / 2)) z * -t ≤ 2 := by nlinarith
    calc Global.scal (g t) x * (A + c * -t)
        ≤ Global.scal (g (t / 2)) z * E * ((A + c) * -t) := by
          refine mul_le_mul hH' (by nlinarith) (by nlinarith) (by positivity)
      _ = Global.scal (g (t / 2)) z * -t * (E * (A + c)) := by ring
      _ ≤ 2 * (E * (A + c)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  · refine (hdiam t (by linarith) x y).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.sqrt_div' _ hc.le]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC₁.le
    rw [le_div_iff₀ hc]
    linarith

end KappaSolutions

end Riemannian
