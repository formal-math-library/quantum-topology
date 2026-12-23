/-
Pointed limits from charts of uniform size at every point.
-/
import Canon.Lemmas.Riemannian.Geometrisation.PointedLimit
import Canon.Lemmas.Riemannian.Geometrisation.UniformNet

/-!
# Pointed limits of uniformly charted spaces

Let length spaces `X i` with base points `x i` have, at each point of the ball of radius `m`, a
chart `χ i p` on the coordinate ball of radius `ρ m` with coefficient metrics `g i p` that are
uniformly elliptic and bounded with all derivatives.  Uniform nets choose countably many of these
charts, and a subsequence converges to a complete Riemannian manifold parametrised by them.

## Main results

* `LimitSpace.exists_chart_net`: countably many charts from uniform nets.
* `LimitSpace.exists_pointedLimit_of_uniformCharts`: the pointed limit.
-/

open Filter Set Metric Bundle
open scoped Topology ContDiff Manifold

set_option maxSynthPendingDepth 3

namespace LimitSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {x : ∀ i, X i}
  {χ : ∀ i, X i → OpenPartialHomeomorph E (X i)}
  {g : ∀ i, X i → E → E →L[ℝ] E →L[ℝ] ℝ} {ρ : ℕ → ℝ}

/-- **Countably many charts from uniform nets.**  Uniform nets select countably many of the
charts, one of them centred at the base point, whose compact pieces cover the balls about the base
points and which keep the distances of their points bounded and apart. -/
theorem exists_chart_net (hρ : ∀ m, 0 < ρ m)
    (hchart : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m,
      ball 0 (ρ m) ⊆ (χ i p).source ∧ χ i p 0 = p)
    (hbound : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m, ∀ y ∈ ball (0 : E) (ρ m),
      ‖g i p y‖ ≤ C)
    (hseg : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m, ∀ y ∈ ball (0 : E) (ρ m),
      ∀ y' ∈ ball (0 : E) (ρ m), ∀ b > 0,
        (∀ w ∈ segment ℝ y y', g i p w (y' - y) (y' - y) ≤ b ^ 2) →
          dist (χ i p y) (χ i p y') ≤ b)
    (hinner : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m, ∀ y s, 0 < s →
      closedBall y s ⊆ ball (0 : E) (ρ m) → ball (χ i p y) (s / 2) ⊆ χ i p '' closedBall y s)
    (hlength : ∀ i y R δ, 0 ≤ R → 0 < δ → dist y (x i) ≤ R + δ →
      ∃ z, dist z (x i) ≤ R ∧ dist z y < 2 * δ) :
    ∃ (κ : Type) (_ : Countable κ) (o : κ) (L : κ → ℕ) (c : ∀ i, κ → X i),
      (∀ i, c i o = x i) ∧ (∀ i a, c i a ∈ ball (x i) (L a)) ∧
      (∀ a, ∀ z ∈ ball (0 : E) (ρ (L a)), ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z,
        q.2 ∈ (χ q.1 (c q.1 a)).source) ∧
      (∀ s : Σ a, ball (0 : E) (ρ (L a)), ∃ R : ℝ, ∀ᶠ i in atTop,
        dist (χ i (c i s.1) s.2) (χ i (c i o) 0) ≤ R) ∧
      (∀ a, ∀ z ∈ ball (0 : E) (ρ (L a)), ∀ r > 0, closedBall z r ⊆ ball (0 : E) (ρ (L a)) →
        ∃ δ > 0, ∀ᶠ i in atTop,
          ball (χ i (c i a) z) δ ⊆ χ i (c i a) '' closedBall z r) ∧
      (∀ a, ∀ y ∈ ball (0 : E) (ρ (L a)), ∀ y' ∈ ball (0 : E) (ρ (L a)), y ≠ y' →
        ∃ d > 0, ∀ᶠ i in atTop, d ≤ dist (χ i (c i a) y) (χ i (c i a) y')) ∧
      ∀ R : ℝ, ∃ (F : Finset κ) (K : κ → Set E),
        (∀ a ∈ F, IsCompact (K a) ∧ K a ⊆ ball (0 : E) (ρ (L a))) ∧
        ∀ᶠ i in atTop, ball (χ i (c i o) 0) R ⊆ ⋃ a ∈ F, χ i (c i a) '' K a := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hlip : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m, ∀ y ∈ ball (0 : E) (ρ m),
      ∀ y' ∈ ball (0 : E) (ρ m), dist (χ i p y) (χ i p y') ≤ C * ‖y - y'‖ := fun m => by
    obtain ⟨C, hC⟩ := hbound m
    refine ⟨√|C| + 1, ?_⟩
    filter_upwards [hC, hseg m] with i h1 h2 p hp y hy y' hy'
    exact dist_le_of_segment_bound (fun w hw =>
      h1 p hp w ((convex_ball (0 : E) (ρ m)).segment_subset hy hy' hw)) (h2 p hp y hy y' hy')
  -- the nets
  set ε : ℕ → ℝ := fun m => min 1 (ρ (m + 1) / 8) with hε
  have hε0 : ∀ m, 0 < ε m := fun m => lt_min one_pos (by linarith [hρ (m + 1)])
  choose N hN using fun m : ℕ => exists_uniform_net_mem (Φ := fun i p => (χ i p : E → X i)) hρ
    (fun m => (hchart m).mono fun i hi p hp => (hi p hp).2) hlip hinner hlength m
    (Nat.cast_nonneg m) (hε0 m)
  have hnet : ∀ i m, ∃ c : Fin (N m) → X i, (∀ j, c j ∈ ball (x i) (m + 1 : ℕ)) ∧
      ((∃ c' : Fin (N m) → X i, (∀ j, c' j ∈ ball (x i) (m + ε m)) ∧
        closedBall (x i) m ⊆ ⋃ j, ball (c' j) (ε m)) →
          closedBall (x i) m ⊆ ⋃ j, ball (c j) (ε m)) := fun i m => by
    by_cases h : ∃ c' : Fin (N m) → X i, (∀ j, c' j ∈ ball (x i) (m + ε m)) ∧
        closedBall (x i) m ⊆ ⋃ j, ball (c' j) (ε m)
    · obtain ⟨c', h1, h2⟩ := h
      refine ⟨c', fun j => ball_subset_ball ?_ (h1 j), fun _ => h2⟩
      push_cast
      linarith [show ε m ≤ 1 from min_le_left _ _]
    · exact ⟨fun _ => x i, fun j => mem_ball_self (by positivity), fun h' => absurd h' h⟩
  choose cn hcn hcov using hnet
  let κ := Option (Σ m, Fin (N m))
  let L : κ → ℕ := fun a => a.elim 1 fun s => s.1 + 1
  let c : ∀ i, κ → X i := fun i a => a.elim (x i) fun s => cn i s.1 s.2
  have hc : ∀ i a, c i a ∈ ball (x i) (L a) := by
    rintro i (_ | ⟨m, j⟩)
    · exact mem_ball_self (by simp [L])
    · exact hcn i m j
  refine ⟨κ, inferInstance, none, L, c, fun i => rfl, hc,
    fun a z hz => by
      filter_upwards [prod_mem_prod (hchart (L a)) (isOpen_ball.mem_nhds hz)] with q hq
      exact (hq.1 _ (hc q.1 a)).1 hq.2,
    fun s => by
      obtain ⟨C, hC⟩ := hlip (L s.1)
      refine ⟨C * ‖(s.2 : E) - 0‖ + L s.1, ?_⟩
      filter_upwards [hC, hchart (L s.1), hchart 1] with i h1 h2 h3
      rw [show χ i (c i none) (0 : E) = x i from (h3 _ (mem_ball_self (by simp))).2]
      refine (dist_triangle _ (c i s.1) _).trans (add_le_add ?_ (mem_ball.1 (hc i s.1)).le)
      have h := h1 _ (hc i s.1) s.2 s.2.2 0 (mem_ball_self (hρ _))
      rwa [(h2 _ (hc i s.1)).2] at h,
    fun a z _ r hr hrB => ⟨r / 2, half_pos hr, (hinner (L a)).mono fun i hi =>
      hi _ (hc i a) z r hr hrB⟩,
    fun a y hy y' hy' hne => by
      obtain ⟨s, hs, hsB⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
        (isOpen_ball.mem_nhds hy) (isClosed_singleton.isOpen_compl.mem_nhds
          (show y ∈ ({y'} : Set E)ᶜ from hne)))
      refine ⟨s / 2, half_pos hs, ?_⟩
      filter_upwards [hinner (L a), hchart (L a)] with i h1 h2
      by_contra hlt
      obtain ⟨v, hv, hve⟩ := h1 _ (hc i a) y s hs (fun w hw => (hsB hw).1)
        (show χ i (c i a) y' ∈ ball (χ i (c i a) y) (s / 2) by
          rw [mem_ball, dist_comm]; exact not_le.1 hlt)
      exact (hsB hv).2 ((χ i (c i a)).injOn ((h2 _ (hc i a)).1 (hsB hv).1)
        ((h2 _ (hc i a)).1 hy') hve),
    fun R => by
      set m := ⌈R⌉₊
      refine ⟨Finset.univ.image fun j : Fin (N m) => some ⟨m, j⟩,
        fun a => closedBall (0 : E) (ρ (L a) / 4), fun a _ => ⟨isCompact_closedBall _ _,
          closedBall_subset_ball (by linarith [hρ (L a)])⟩, ?_⟩
      filter_upwards [hN m, hchart (m + 1), hinner (m + 1), hchart 1] with i h1 h2 h3 h4
      intro y hy
      rw [show χ i (c i none) (0 : E) = x i from (h4 _ (mem_ball_self (by simp))).2] at hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov i m h1 (ball_subset_closedBall
        (ball_subset_ball (Nat.le_ceil R) hy)))
      refine mem_iUnion₂.2 ⟨some ⟨m, j⟩, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
      refine h3 _ (hcn i m j) 0 _ (by linarith [hρ (m + 1)])
        (closedBall_subset_ball (show ρ (m + 1) / 4 < ρ (m + 1) by linarith [hρ (m + 1)])) ?_
      rw [(h2 _ (hcn i m j)).2]
      refine ball_subset_ball ?_ hj
      linarith [show ε m ≤ ρ (m + 1) / 8 from min_le_right _ _]⟩

/-- **Pointed limits of uniformly charted spaces.** A subsequence converges, through charts centred
at countably many points, one of them the base point, to a complete Riemannian manifold. -/
theorem exists_pointedLimit_of_uniformCharts (hρ : ∀ m, 0 < ρ m)
    (hchart : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m,
      ball 0 (ρ m) ⊆ (χ i p).source ∧ χ i p 0 = p ∧
        Riemannian.IsMetricOn (g i p) (ball 0 (ρ m)))
    (hgb : ∀ m k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m, ∀ y ∈ ball (0 : E) (ρ m),
      ‖iteratedFDeriv ℝ k (g i p) y‖ ≤ C)
    (hell : ∀ m : ℕ, ∃ c > 0, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m, ∀ y ∈ ball (0 : E) (ρ m),
      ∀ v, c * ‖v‖ ^ 2 ≤ g i p y v v)
    (hseg : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m, ∀ y ∈ ball (0 : E) (ρ m),
      ∀ y' ∈ ball (0 : E) (ρ m), ∀ b > 0,
        (∀ w ∈ segment ℝ y y', g i p w (y' - y) (y' - y) ≤ b ^ 2) →
          dist (χ i p y) (χ i p y') ≤ b)
    (hinner : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m, ∀ y s, 0 < s →
      closedBall y s ⊆ ball (0 : E) (ρ m) → ball (χ i p y) (s / 2) ⊆ χ i p '' closedBall y s)
    (hlength : ∀ i y R δ, 0 ≤ R → 0 < δ → dist y (x i) ≤ R + δ →
      ∃ z, dist z (x i) ≤ R ∧ dist z y < 2 * δ)
    (hiso : ∀ m m' : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m, ∀ q ∈ ball (x i) m',
      ∀ y ∈ ball (0 : E) (ρ m), χ i p y ∈ (χ i q).target →
        (χ i q).symm (χ i p y) ∈ ball (0 : E) (ρ m') →
          ContDiffAt ℝ ∞ ((χ i q).symm ∘ χ i p) y ∧
            Riemannian.PullsBackNear (g i p) (g i q) ((χ i q).symm ∘ χ i p) y) :
    ∃ (κ : Type) (_ : Countable κ) (o : κ) (L : κ → ℕ) (c : ∀ i, κ → X i)
      (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ChartedSpace E H)
      (_ : IsManifold 𝓘(ℝ, E) ∞ H)
      (gH : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : H => TangentSpace 𝓘(ℝ, E) x))
      (P : κ → OpenPartialHomeomorph E H),
      (∀ i, c i o = x i) ∧ (∀ i a, c i a ∈ ball (x i) (L a)) ∧
      StrictMono φ ∧ ProperSpace H ∧ Riemannian.IsComplete gH ∧
      (∀ a, (P a).source = ball 0 (ρ (L a)) ∧ (P a).symm ∈ atlas E H) ∧
      (⋃ a, (P a).target) = univ ∧
      (∀ a, ∀ y ∈ ball (0 : E) (ρ (L a)),
        SmoothConvergence.TendstoNear atTop (fun i => g (φ i) (c (φ i) a))
          (Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric gH.inner (P a).symm) y) ∧
      (∀ a b, ∀ z ∈ ball (0 : E) (ρ (L a)), P a z ∈ (P b).target →
        (∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z,
          χ (φ q.1) (c (φ q.1) a) q.2 ∈ (χ (φ q.1) (c (φ q.1) b)).target) ∧
        SmoothConvergence.TendstoNear atTop
          (fun i y => (χ (φ i) (c (φ i) b)).symm (χ (φ i) (c (φ i) a) y))
          ((P b).symm ∘ P a) z) ∧
      (∀ a b, ∀ y ∈ ball (0 : E) (ρ (L a)), ∀ y' ∈ ball (0 : E) (ρ (L b)),
        Tendsto (fun i => dist (χ (φ i) (c (φ i) a) y) (χ (φ i) (c (φ i) b) y')) atTop
          (𝓝 (dist (P a y) (P b y')))) ∧
      ∀ a b, ∀ z ∈ ball (0 : E) (ρ (L a)), ∀ z' ∈ ball (0 : E) (ρ (L b)), P a z ≠ P b z' →
        ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (z, z'),
          χ (φ p.1) (c (φ p.1) a) p.2.1 ≠ χ (φ p.1) (c (φ p.1) b) p.2.2 := by
  classical
  obtain ⟨κ, _, o, L, c, ho, hc, hsrc, hbd, hball, hsep, hcov⟩ :=
    exists_chart_net (g := g) hρ
      (fun m => (hchart m).mono fun i hi p hp => ⟨(hi p hp).1, (hi p hp).2.1⟩)
      (fun m => (hgb m 0).imp fun C hC => hC.mono fun i hi p hp y hy => by
        simpa only [norm_iteratedFDeriv_zero] using hi p hp y hy)
      hseg hinner hlength
  obtain ⟨φ, H, i₁, i₂, i₃, gH, P, hout⟩ := exists_pointedLimit
    (B := fun a : κ => ball (0 : E) (ρ (L a))) (ψ := fun i a => χ i (c i a))
    (g := fun i a => g i (c i a)) (fun a => isOpen_ball) ⟨o, 0, mem_ball_self (hρ _)⟩ hsrc
    (fun a => (hchart (L a)).mono fun i hi => (hi _ (hc i a)).2.2)
    (fun a n k _ K hK _ => (hgb (L a) k).imp fun C hC =>
      hC.mono fun i hi y hy => hi _ (hc i a) y (hK hy))
    (fun a K hK _ => (hell (L a)).imp fun e he =>
      ⟨he.1, he.2.mono fun i hi y hy => hi _ (hc i a) y (hK hy)⟩)
    (fun a b => (hiso (L a) (L b)).mono fun i hi y hy _ hyb hyv =>
      hi _ (hc i a) _ (hc i b) y hy hyb hyv)
    (fun a z hz => by
      obtain ⟨r, hr, hrB⟩ := nhds_basis_ball.mem_iff.1 (isOpen_ball.mem_nhds hz)
      exact ⟨r, hr, (hseg (L a)).mono fun i hi y hy y' hy' =>
        hi _ (hc i a) y (hrB hy) y' (hrB hy')⟩)
    hbd hball hsep hcov
  exact ⟨κ, inferInstance, o, L, c, φ, H, i₁, i₂, i₃, gH, P, ho, hc, hout⟩

end LimitSpace
