/-
The radius of a ball on the scale of its curvature.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry

/-!
# Balls on the scale of a function

Let `f` be a continuous function on a connected Riemannian manifold, for instance the scalar
curvature, and `y` a point where it is positive. Then the ball of radius at most `f(y)^{-1/2}` about
`y` on which the supremum of `f` is the inverse square of the radius exists, if these balls are
relatively compact (`Published3.Riemannian.exists_sSup_image_ball_eq`).
-/

open Bundle Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Published3.Riemannian

open _root_.Riemannian (ball ball_eq_metricBall exists_metricSpace)

variable {n : ℕ}

/-- In a connected Riemannian manifold every point at distance at most `r` from `y` lies in the
closure of the open ball of radius `r` about `y`. -/
private theorem closedBall_subset_closure_ball {M : Type*} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y)) (y : M) {r : ℝ}
    (hr : 0 < r) : Metric.closedBall y r ⊆ closure (Metric.ball y r) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  intro z hz
  refine Metric.mem_closure_iff.2 fun η hη => ?_
  obtain hlt | hle := lt_or_ge (dist z y) r
  · exact ⟨z, hlt, by rwa [dist_self]⟩
  set s := r - min (η / 2) (r / 2) with hs
  have hs0 : 0 < s := by linarith [min_le_right (η / 2) (r / 2)]
  have hsr : s < r := by linarith [lt_min (half_pos hη) (half_pos hr)]
  have hlen : Manifold.riemannianEDist (𝓡 n) y z < ENNReal.ofReal (r + η / 2) := by
    rw [hd, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      ((Metric.mem_closedBall.1 hz).trans_lt (by linarith))
  obtain ⟨γ, h0, h1, hγ, hlt⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlen
  have hc : ContinuousOn γ (Icc 0 1) := hγ.continuousOn
  obtain ⟨t, ht, hts : dist (γ t) y = s⟩ := intermediate_value_Icc (f := fun t => dist (γ t) y)
    zero_le_one (by fun_prop)
    (show s ∈ Icc (dist (γ 0) y) (dist (γ 1) y) by
      rw [h0, h1, dist_self]
      exact ⟨hs0.le, hsr.le.trans hle⟩)
  refine ⟨γ t, by rwa [Metric.mem_ball, hts], ?_⟩
  have ha : ENNReal.ofReal s ≤ Manifold.pathELength (𝓡 n) γ 0 t := by
    rw [← hts, dist_comm, ← hd]
    exact Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) h0 rfl ht.1
  have hb : ENNReal.ofReal (dist (γ t) z) ≤ Manifold.pathELength (𝓡 n) γ t 1 := by
    rw [← hd]
    exact Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_left ht.1)) rfl h1 ht.2
  have hab := (add_le_add ha hb).trans_lt ((Manifold.pathELength_add ht.1 ht.2).trans_lt hlt)
  rw [← ENNReal.ofReal_add hs0.le dist_nonneg, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hab
  rw [dist_comm]
  linarith [min_le_left (η / 2) (r / 2)]

/-- Let `f` be a continuous function on a connected Riemannian manifold and `y` a point with
`r₁⁻² ≤ f(y)` such that the ball of radius `r₁` about `y` is relatively compact. Then there is a
ball of radius `r ≤ r₁` about `y` on which the supremum of `f` is `r⁻²`. -/
theorem exists_sSup_image_ball_eq {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {f : M → ℝ} (hf : Continuous f) {y : M} {r₁ : ℝ}
    (h₁ : 0 < r₁) (hc : IsCompact (closure (ball g y r₁))) (hy : (r₁ ^ 2)⁻¹ ≤ f y) :
    ∃ r ∈ Ioc 0 r₁, sSup (f '' ball g y r) = (r ^ 2)⁻¹ := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace g
  subst hm
  simp only [ball_eq_metricBall hd] at hc ⊢
  obtain ⟨B, hB⟩ := hc.bddAbove_image hf.continuousOn
  replace hB : ∀ z ∈ Metric.ball y r₁, f z ≤ B := fun z hz =>
    hB (mem_image_of_mem f (subset_closure hz))
  have hB0 : 0 < B := (inv_pos.2 (pow_pos h₁ 2)).trans_le
    (hy.trans (hB y (Metric.mem_ball_self h₁)))
  -- the radius is the largest one for which the function is at most the inverse square
  let A : Set ℝ := {r ∈ Ioc 0 r₁ | ∀ z ∈ Metric.ball y r, f z ≤ (r ^ 2)⁻¹}
  have hA₁ : ∀ a ∈ A, a ≤ r₁ := fun a ha => ha.1.2
  have hA₀ : min r₁ (√B)⁻¹ ∈ A := by
    refine ⟨⟨lt_min h₁ (by positivity), min_le_left _ _⟩, fun z hz => ?_⟩
    refine (hB z (Metric.ball_subset_ball (min_le_left _ _) hz)).trans ?_
    rw [le_inv_comm₀ hB0 (by positivity)]
    refine (pow_le_pow_left₀ (by positivity) (min_le_right r₁ (√B)⁻¹) 2).trans_eq ?_
    rw [inv_pow, Real.sq_sqrt hB0.le]
  set r := sSup A with hr
  have hbdd : BddAbove A := ⟨r₁, hA₁⟩
  have hr0 : 0 < r := hA₀.1.1.trans_le (le_csSup hbdd hA₀)
  have hr₁ : r ≤ r₁ := csSup_le ⟨_, hA₀⟩ hA₁
  have hle : ∀ z ∈ Metric.ball y r, f z ≤ (r ^ 2)⁻¹ := fun z hz => by
    by_contra! hlt
    have hfz : 0 < f z := (inv_pos.2 (pow_pos hr0 2)).trans hlt
    have h2 : (√(f z))⁻¹ < r := by
      rw [inv_lt_comm₀ (by positivity) hr0, Real.lt_sqrt (by positivity), inv_pow]
      exact hlt
    obtain ⟨a, ha, hlt'⟩ := exists_lt_of_lt_csSup ⟨_, hA₀⟩ (max_lt (Metric.mem_ball.1 hz) h2)
    have h3 := ha.2 z ((le_max_left _ _).trans_lt hlt')
    have h4 := (le_max_right _ _).trans_lt hlt'
    rw [inv_lt_comm₀ (by positivity) ha.1.1, Real.lt_sqrt (inv_pos.2 ha.1.1).le, inv_pow] at h4
    exact h4.not_ge h3
  have hne : (f '' Metric.ball y r).Nonempty := ⟨f y, y, Metric.mem_ball_self hr0, rfl⟩
  refine ⟨r, ⟨hr0, hr₁⟩, le_antisymm (csSup_le hne ?_) (le_of_not_gt fun hlt => ?_)⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hle z hz
  obtain ⟨L, hL, hL'⟩ := exists_between hlt
  have hclosed : ∀ z ∈ Metric.closedBall y r, f z < L := fun z hz => by
    refine lt_of_le_of_lt ?_ hL
    refine closure_minimal (s := Metric.ball y r) (fun w hw => ?_)
      (isClosed_le hf continuous_const) (closedBall_subset_closure_ball hd y hr0 hz)
    exact le_csSup ⟨_, forall_mem_image.2 hle⟩ (mem_image_of_mem f hw)
  have hlt₁ : r < r₁ := hr₁.lt_of_ne fun h => by
    rw [h] at hclosed hL'
    exact (hclosed y (Metric.mem_closedBall_self h₁.le)).not_ge (hL'.le.trans hy)
  -- the function is at most `L` on a larger ball
  obtain ⟨δ, hδ, hδL⟩ : ∃ δ > r, ∀ z ∈ closure (Metric.ball y r₁), dist z y < δ → f z < L := by
    have hK : IsCompact (closure (Metric.ball y r₁) ∩ {z | L ≤ f z}) :=
      hc.inter_right (isClosed_le continuous_const hf)
    rcases (closure (Metric.ball y r₁) ∩ {z | L ≤ f z}).eq_empty_or_nonempty with h | h
    · exact ⟨r + 1, by linarith, fun z hz _ => not_le.1 fun hz' => h.le ⟨hz, hz'⟩⟩
    · obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn h (f := fun z => dist z y) (by fun_prop)
      refine ⟨dist w y, not_le.1 fun h' => (hclosed w h').not_ge hw.2, fun z hz hz' => ?_⟩
      exact not_le.1 fun hz'' => hz'.not_ge (hmin ⟨hz, hz''⟩)
  have hlim : ∀ᶠ a in 𝓝 r, L < (a ^ 2)⁻¹ :=
    ((continuousAt_id.pow 2).inv₀ (pow_pos hr0 2).ne').eventually_const_lt hL'
  obtain ⟨a, ha, hra⟩ := ((hlim.and (gt_mem_nhds (lt_min hδ hlt₁))).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi r))).exists
  refine (le_csSup hbdd
    ⟨⟨hr0.trans hra, (ha.2.trans_le (min_le_right _ _)).le⟩, fun z hz => ?_⟩).not_gt hra
  exact (hδL z (subset_closure (Metric.ball_subset_ball (ha.2.trans_le (min_le_right _ _)).le hz))
    (lt_trans hz (ha.2.trans_le (min_le_left _ _)))).le.trans ha.1.le

end Published3.Riemannian
