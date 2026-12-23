/-
A metric comparison on an annulus bounds the area inside.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.Conformal
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.Trap
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.BallVolumeUpper

/-!
# The area inside an annulus of comparable metrics

Let two complete metrics of non-negative curvature on a surface have balls of area at least
`θ s²`.  If the second is at most `L` times the first on the annulus `r / 2 ≤ d ≤ 2 r` about `p`,
then its area of the ball of radius `r` is at most `C L r²` with `C` depending on `θ` only: that
circle has boundedly many points near all others, every segment from inside to far points comes
near one of them, so there are no long tubes inside.

* `Riemannian.exists_finset_near_of_separated_le`: packing.
* `Riemannian.KappaSolutions.HasNonnegSectionalCurvature.volumeMeasure_sublevel_le`: the area
  of a compact sublevel set.
* `Riemannian.KappaSolutions.exists_volumeMeasure_closedBall_le_of_inner_le`: the bound.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

/-- **Packing.** If the balls of radius `δ` about points of `S` have measure at least `v` and lie in
a set of measure at most `V`, then at most `V / v` points of `S` come within `2 δ` of all others. -/
theorem exists_finset_near_of_separated_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {S B : Set X} {δ v V : ℝ} (hδ : 0 < δ) (hv : 0 < v)
    (hV : 0 ≤ V) (hsub : ∀ x ∈ S, Metric.ball x δ ⊆ B) (hB : μ B ≤ ENNReal.ofReal V)
    (hlow : ∀ x ∈ S, ENNReal.ofReal v ≤ μ (Metric.ball x δ)) :
    ∃ W : Finset X, ↑W ⊆ S ∧ (W.card : ℝ) * v ≤ V ∧ ∀ x ∈ S, ∃ w ∈ W, dist x w < 2 * δ := by
  classical
  set P : ℕ → Prop := fun k => ∃ W : Finset X, ↑W ⊆ S ∧ W.card = k ∧
    (W : Set X).Pairwise fun a b => 2 * δ ≤ dist a b
  have hcard : ∀ W : Finset X, ↑W ⊆ S → (W : Set X).Pairwise (fun a b => 2 * δ ≤ dist a b) →
      (W.card : ℝ) * v ≤ V := fun W hWS hsep => by
    have hdisj : (W : Set X).PairwiseDisjoint fun w => Metric.ball w δ := fun a ha b hb hab =>
      Metric.ball_disjoint_ball (by linarith [hsep ha hb hab])
    have h : ∑ w ∈ W, ENNReal.ofReal v ≤ ENNReal.ofReal V :=
      (Finset.sum_le_sum fun w hw => hlow w (hWS hw)).trans
        ((measure_biUnion_finset hdisj fun w _ => Metric.isOpen_ball.measurableSet).symm.trans_le
          ((measure_mono (iUnion₂_subset fun w hw => hsub w (hWS hw))).trans hB))
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hV).1 h
  set N := ⌊V / v⌋₊
  have hN : ∀ k, P k → k ≤ N := fun k ⟨W, hWS, hk, hsep⟩ => by
    rw [← hk]
    exact Nat.le_floor ((le_div_iff₀ hv).2 (hcard W hWS hsep))
  have h0 : P 0 := ⟨∅, by simp, rfl, by simp⟩
  obtain ⟨W, hWS, hk, hsep⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) h0
  refine ⟨W, hWS, hcard W hWS hsep, fun x hx => ?_⟩
  by_contra! hfar
  have hxW : x ∉ W := fun h => absurd (hfar x h) (by rw [dist_self]; linarith)
  have hP : P (Nat.findGreatest P N + 1) := ⟨insert x W, by
    rw [Finset.coe_insert]
    exact insert_subset hx hWS, by rw [Finset.card_insert_of_notMem hxW, hk], by
    rw [Finset.coe_insert]
    exact hsep.insert fun b hb _ => ⟨hfar b hb, by rw [dist_comm]; exact hfar b hb⟩⟩
  have := Nat.le_findGreatest (hN _ hP) hP
  omega

namespace KappaSolutions

/-- **The area of a compact sublevel set without long tubes.** If the curvature is non-negative,
balls have area at least `θ s²`, and each point of the level `r` of a continuous `f` is within `δ`
of one of the points `W`, then the area of the compact set `f ≤ r` is at most a multiple of `δ²`
depending on `θ` and the number of these points. -/
theorem HasNonnegSectionalCurvature.volumeMeasure_sublevel_le {M : Type*} [TopologicalSpace M]
    [T2Space M] [PreconnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M] [BorelSpace M]
    {g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)}
    (hK : HasNonnegSectionalCurvature g) (hg : IsComplete g) {θ δ r : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hlow : ∀ (x : M) (s : ℝ), 0 < s →
      ENNReal.ofReal (θ * s ^ 2) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x s))
    {f : M → ℝ} (hf : Continuous f) (hB : IsCompact {x | f x ≤ r}) (W : Finset M)
    (hW : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
      ∀ x, f x = r → ∃ w ∈ W, Manifold.riemannianEDist (𝓡 2) w x ≤ ENNReal.ofReal δ) :
    Riemannian.volumeMeasure g {x | f x ≤ r} ≤
      ENNReal.ofReal (W.card * (euclideanBallBound 2 *
        ((9 * euclideanBallBound 2 * W.card / θ + 2) * δ) ^ 2)) := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace g
  subst hm
  have := properSpace_of_isComplete g hg hd
  have hX := hK.isNonnegCurved hg hd
  set E := euclideanBallBound 2
  have hE : 0 ≤ E := euclideanBallBound_nonneg 2
  set R := (9 * E * W.card / θ + 2) * δ
  have hR : 0 < R := by positivity
  obtain ⟨b, hb0, hbt, hb⟩ :=
    exists_volumeMeasure_eq_mul_hausdorffMeasure g fun x y => by rw [edist_dist, hd]
  obtain ⟨β, hβ, rfl⟩ : ∃ β : ℝ, 0 < β ∧ b = ENNReal.ofReal β :=
    ⟨b.toReal, ENNReal.toReal_pos hb0 hbt, (ENNReal.ofReal_toReal hbt).symm⟩
  simp only [Nat.cast_ofNat] at hb
  have hdiv : ∀ c : ℝ, ENNReal.ofReal (c / β) = (ENNReal.ofReal β)⁻¹ * ENNReal.ofReal c :=
    fun c => by rw [ENNReal.ofReal_div_of_pos hβ, ENNReal.div_eq_inv_mul]
  have hμ : ∀ A, μH[(2 : ℝ)] A = (ENNReal.ofReal β)⁻¹ * Riemannian.volumeMeasure g A := fun A => by
    rw [hb, ← mul_assoc, ENNReal.inv_mul_cancel hb0 hbt, one_mul]
  have hsub : {x | f x ≤ r} ⊆ ⋃ w ∈ W, Metric.closedBall w R := fun z hz => by
    obtain ⟨ρ, hρ⟩ := hB.isBounded.subset_closedBall z
    obtain ⟨i, hi⟩ := hX.exists_dist_le_of_segments_meet (θ := θ / β) (a := E / β) (δ := δ) (ρ := ρ)
      (fun x s hs => by
        rw [hμ, div_mul_eq_mul_div, hdiv]
        exact mul_le_mul' le_rfl (volumeMeasure_closedBall_le_of_isNonnegCurved g hd hX x hs))
      (fun x s hs => by
        rw [hμ, div_mul_eq_mul_div, hdiv]
        refine mul_le_mul' le_rfl ((hlow x s hs).trans (measure_mono ?_))
        rw [ball_eq_metricBall hd]
        exact Metric.ball_subset_closedBall)
      (div_pos hθ hβ) (div_nonneg hE hβ.le) hδ (fun w : W => (w : M)) (z := z) (fun y hy => by
        obtain ⟨γ, hγ⟩ := hX.exists_seg z y
        have hyB : r < f y := not_le.1 fun h =>
          hy.not_ge (by rw [dist_comm]; exact Metric.mem_closedBall.1 (hρ h))
        have hγc : ContinuousOn γ (Icc 0 1) := (LipschitzOnWith.of_dist_le_mul
          (K := ⟨dist z y, dist_nonneg⟩) fun s hs t ht => by
            rw [hγ.2.2 s hs t ht, Real.dist_eq, mul_comm]; rfl).continuousOn
        obtain ⟨t, ht, htr⟩ := intermediate_value_Icc zero_le_one (hf.comp_continuousOn hγc)
          (show r ∈ Icc (f (γ 0)) (f (γ 1)) from
            ⟨by rw [hγ.1]; exact hz, by rw [hγ.2.1]; exact hyB.le⟩)
        obtain ⟨w, hw, hwd⟩ := hW _ htr
        rw [hd, ENNReal.ofReal_le_ofReal_iff hδ.le] at hwd
        exact ⟨γ, hγ, t, ht, ⟨w, hw⟩, (dist_comm _ _).trans_le hwd⟩)
    refine mem_iUnion₂.2 ⟨i, i.2, Metric.mem_closedBall.2 (hi.trans (le_of_eq ?_))⟩
    rw [Fintype.card_coe, show 9 * (E / β) * (W.card : ℝ) / (θ / β) = 9 * E * W.card / θ by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_div_div_cancel_right₀ hβ.ne']]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun w _ =>
      volumeMeasure_closedBall_le_of_isNonnegCurved g hd hX w hR).trans_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- **The area inside an annulus of comparable metrics.** -/
theorem exists_volumeMeasure_closedBall_le_of_inner_le [PreconnectedSpace M]
    {g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)}
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 2) x y = ENNReal.ofReal (dist x y))
    (hg : IsComplete g) (hK : HasNonnegSectionalCurvature g) {θ : ℝ} (hθ : 0 < θ)
    (hlow : ∀ (x : M) (s : ℝ), 0 < s →
      ENNReal.ofReal (θ * s ^ 2) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x s)) :
    ∃ C, 0 ≤ C ∧ ∀ g' : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x), IsComplete g' → HasNonnegSectionalCurvature g' →
      (∀ (x : M) (s : ℝ), 0 < s →
        ENNReal.ofReal (θ * s ^ 2) ≤ Riemannian.volumeMeasure g' (Riemannian.ball g' x s)) →
      ∀ (p : M) (r L : ℝ), 0 < r → 0 < L →
      (∀ w, r / 2 ≤ dist p w → dist p w ≤ 2 * r →
        ∀ v : TangentSpace (𝓡 2) w, g'.inner w v v ≤ L * g.inner w v v) →
      Riemannian.volumeMeasure g' (Metric.closedBall p r) ≤ ENNReal.ofReal (C * L * r ^ 2) := by
  set E := euclideanBallBound 2
  have hE : 0 ≤ E := euclideanBallBound_nonneg 2
  set N := 64 * E / θ
  have hN : 0 ≤ N := by positivity
  refine ⟨N * (E * (9 * E * N / θ + 2) ^ 2) / 4, by positivity,
    fun g' hg' hK' hlow' p r L hr hL hann => ?_⟩
  have := properSpace_of_isComplete g hg hd
  obtain ⟨W, hWS, hWcard, hW⟩ := exists_finset_near_of_separated_le
    (μ := Riemannian.volumeMeasure g) (S := Metric.sphere p r)
    (B := Metric.closedBall p (2 * r)) (δ := r / 4) (v := θ * (r / 4) ^ 2)
    (V := E * (2 * r) ^ 2) (by linarith) (by positivity) (by positivity)
    (fun x hx y hy => by
      rw [Metric.mem_sphere] at hx
      rw [Metric.mem_ball] at hy
      rw [Metric.mem_closedBall]
      linarith [dist_triangle y x p])
    (volumeMeasure_closedBall_le_of_isNonnegCurved g hd (hK.isNonnegCurved hg hd) p (by linarith))
    (fun x _ => by rw [← ball_eq_metricBall hd]; exact hlow x _ (by linarith))
  have hWN : (W.card : ℝ) ≤ N := by
    rw [le_div_iff₀ hθ]
    refine le_of_mul_le_mul_right ?_ (show 0 < r ^ 2 / 16 by positivity)
    linarith
  set δ := √L * (r / 2) with hδ'
  have hδ : 0 < δ := mul_pos (Real.sqrt_pos.2 hL) (by linarith)
  -- the circle is within `δ` of the points for `g'`
  have hcirc : ∀ x, dist p x = r → ∃ w ∈ W,
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨g'.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 2) w x) ≤ ENNReal.ofReal δ := fun x hx => by
    obtain ⟨w, hw, hxw⟩ := hW x (by rwa [Metric.mem_sphere, dist_comm])
    have hwp : dist w p = r := Metric.mem_sphere.1 (hWS hw)
    refine ⟨w, hw, (riemannianEDist_le_mul_of_inner_le_on_ball g g' (Real.sqrt_pos.2 hL)
      (s := r / 2) (fun z hz v => ?_) (by
        rw [ball_eq_metricBall hd, Metric.mem_ball]; linarith)).trans ?_⟩
    · rw [ball_eq_metricBall hd, Metric.mem_ball] at hz
      rw [Real.sq_sqrt hL.le]
      exact hann z (by linarith [dist_triangle w z p, dist_comm z w, dist_comm z p])
        (by linarith [dist_triangle p w z, dist_comm w p, dist_comm z w]) v
    · rw [hd, ← ENNReal.ofReal_mul (Real.sqrt_nonneg L)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (by linarith [dist_comm x w]) (Real.sqrt_nonneg L))
  -- the space of `g'`
  have hc : Continuous fun x => dist p x := continuous_const.dist continuous_id
  have hcpt : IsCompact {x | dist p x ≤ r} := by
    simp_rw [dist_comm p]; exact isCompact_closedBall p r
  have hset : Metric.closedBall p r = {x | dist p x ≤ r} := by
    ext x; rw [Metric.mem_closedBall, dist_comm]; rfl
  rw [hset]
  refine (hK'.volumeMeasure_sublevel_le hg' hθ hδ hlow' hc hcpt W hcirc).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [hδ', mul_pow, mul_pow, Real.sq_sqrt hL.le]
  calc (W.card : ℝ) * (E * ((9 * E * W.card / θ + 2) ^ 2 * (L * (r / 2) ^ 2)))
      ≤ N * (E * ((9 * E * N / θ + 2) ^ 2 * (L * (r / 2) ^ 2))) := by gcongr
    _ = N * (E * (9 * E * N / θ + 2) ^ 2) / 4 * L * r ^ 2 := by ring

end KappaSolutions

end Riemannian
