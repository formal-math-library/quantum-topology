/-
The pointed limit of metrics with bounded geometry in parametrisations.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LimitCharts
import Canon.Lemmas.Riemannian.Geometrisation.LimitComplete
import Canon.Lemmas.Riemannian.Geometrisation.LimitMetric
import Canon.Lemmas.Riemannian.Geometrisation.TransitionBounds

/-!
# Cheeger-Gromov limits from parametrisations of bounded geometry

Let metric spaces `X i` be parametrised by open sets `B a` of a Euclidean space, carrying
coordinate metrics `g i a` with bounded derivatives that are uniformly elliptic and compatible
under the changes of parametrisation, and whose segments bound the distances.  If moreover the
parametrised pieces contain balls of a uniform size and finitely many of them cover each ball
about a base point, a subsequence has a limit: a complete Riemannian manifold with parametrisations
on the same sets, to which the changes of parametrisation and the coordinate metrics converge with
all derivatives.

## Main results

* `LimitSpace.exists_subseq_tendstoNear_metric`: the coordinate metrics converge along a
  subsequence.
* `LimitSpace.exists_pointedLimit`: the pointed limit.
-/

open Filter Set Metric Bundle
open scoped Topology ContDiff Manifold

set_option maxSynthPendingDepth 3

namespace SmoothConvergence

variable {ι : Type*} {l : Filter ι} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E → F} {g : E → F} {x : E}

/-- Near the point the values are, for late indices, close to the limit value. -/
theorem TendstoNear.tendsto_prod (h : TendstoNear l f g x) :
    Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x)) := by
  obtain ⟨V, hV, hxV, -, hgV, hd⟩ := h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hg : ∀ᶠ y in 𝓝 x, dist (g y) (g x) < ε / 2 :=
    Metric.tendsto_nhds.1 (hgV.continuousOn.continuousAt (hV.mem_nhds hxV)).tendsto _ (half_pos hε)
  have hVx : ∀ᶠ y in 𝓝 x, y ∈ V := hV.mem_nhds hxV
  filter_upwards [((hd 0).eventually_norm_sub_lt (half_pos hε)).prod_mk (hVx.and hg)] with p hp
  have h1 := hp.1 p.2 hp.2.1
  rw [← dist_eq_norm] at h1
  linarith [dist_triangle (f p.1 p.2) (g p.2) (g x), hp.2.2]

end SmoothConvergence

namespace LimitSpace

/-- If every bound on the speed of the segment bounds a distance, the distance is at most a
multiple of the coordinate distance given by a bound on the coefficients. -/
theorem dist_le_of_segment_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*}
    [PseudoMetricSpace Y] {p : E → Y} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {y y' : E} {C : ℝ}
    (hg : ∀ w ∈ segment ℝ y y', ‖g w‖ ≤ C)
    (h : ∀ b > 0, (∀ w ∈ segment ℝ y y', g w (y' - y) (y' - y) ≤ b ^ 2) → dist (p y) (p y') ≤ b) :
    dist (p y) (p y') ≤ (√|C| + 1) * ‖y - y'‖ := by
  rcases eq_or_ne y y' with rfl | hne
  · simp
  refine h _ (mul_pos (by positivity) (norm_pos_iff.2 (sub_ne_zero.2 hne))) fun w hw => ?_
  calc g w (y' - y) (y' - y) ≤ ‖g w (y' - y)‖ * ‖y' - y‖ :=
        (le_abs_self _).trans ((g w (y' - y)).le_opNorm _)
    _ ≤ ‖g w‖ * ‖y' - y‖ * ‖y' - y‖ :=
        mul_le_mul_of_nonneg_right ((g w).le_opNorm _) (norm_nonneg _)
    _ ≤ |C| * ‖y - y'‖ ^ 2 := by
        rw [norm_sub_rev y y', mul_assoc, ← pow_two]
        exact mul_le_mul_of_nonneg_right ((hg w hw).trans (le_abs_self C)) (by positivity)
    _ ≤ ((√|C| + 1) * ‖y - y'‖) ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [Real.sq_sqrt (abs_nonneg C), Real.sqrt_nonneg |C|]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {κ : Type} [Countable κ] {B : κ → Set E} {g : ℕ → κ → E → E →L[ℝ] E →L[ℝ] ℝ}

/-- Coordinate metrics with bounded derivatives converge along a subsequence. -/
theorem exists_subseq_tendstoNear_metric (hB : ∀ a, IsOpen (B a))
    (hmet : ∀ a, ∀ᶠ i in atTop, Riemannian.IsMetricOn (g i a) (B a))
    (hgb : ∀ a n, SmoothLimit.IsBoundedUpTo n (fun i => g i a) (B a))
    (hell : ∀ a, SmoothLimit.IsEllipticOn (fun i => g i a) (B a)) :
    ∃ (φ : ℕ → ℕ) (G : κ → E → E →L[ℝ] E →L[ℝ] ℝ), StrictMono φ ∧
      (∀ a, Riemannian.IsMetricOn (G a) (B a)) ∧
      ∀ a, ∀ y ∈ B a, SmoothConvergence.TendstoNear atTop (fun i => g (φ i) a) (G a) y := by
  classical
  rcases isEmpty_or_nonempty κ with h | h
  · exact ⟨id, fun _ _ => 0, strictMono_id, fun a => isEmptyElim a, fun a => isEmptyElim a⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat κ
  obtain ⟨φ, hφ, hlim⟩ := SmoothConvergence.exists_diagonal_subseq
    (P := fun m φ => ∃ G : E → E →L[ℝ] E →L[ℝ] ℝ, ∀ y ∈ B (u m),
      SmoothConvergence.TendstoNear atTop (fun i => g (φ i) (u m)) G y)
    (fun m φ hφ => by
      have hs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (g i (u m)) (B (u m)) :=
        (hmet (u m)).mono fun i hi => hi.contDiffOn
      obtain ⟨ψ, G, hψ, -, -, hG⟩ := SmoothLimit.exists_subseq_tendsto
        (f := fun i => g (φ i) (u m)) (hB _) (hφ.tendsto_atTop.eventually hs)
        fun k K hKB hK => (hgb (u m) k k le_rfl K hKB hK).imp fun C hC =>
          hφ.tendsto_atTop.eventually hC
      refine ⟨ψ, hψ, G, fun y hy => ?_⟩
      refine SmoothLimit.tendstoNear_of_bounds (hB _)
        ((hφ.comp hψ).tendsto_atTop.eventually hs)
        (fun k K hKB hK => (hgb (u m) k k le_rfl K hKB hK).imp fun C hC =>
          (hφ.comp hψ).tendsto_atTop.eventually hC) (fun z hz => ?_) hy
      have h0 := ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] E →L[ℝ] ℝ)).continuous.tendsto _).comp
        ((hG 0).tendsto_at hz)
      simpa [Function.comp_def] using h0)
    (fun m φ φ' σ ⟨G, hG⟩ hσ he => ⟨G, fun y hy => (hG y hy).comp_tendsto hσ
      (he.mono fun i hi => by simp [hi])⟩)
  choose m hm using hu
  choose G₀ hG₀ using fun a => hlim (m a)
  have hG₀' : ∀ a, ∀ y ∈ B a, SmoothConvergence.TendstoNear atTop (fun i => g (φ i) a) (G₀ a) y :=
    fun a y hy => by
      have := hG₀ a y (by rw [hm]; exact hy)
      rwa [hm] at this
  let G : κ → E → E →L[ℝ] E →L[ℝ] ℝ := fun a y => if y ∈ B a then G₀ a y else 0
  have hGeq : ∀ a, EqOn (G a) (G₀ a) (B a) := fun a y hy => if_pos hy
  refine ⟨φ, G, hφ, fun a => ⟨hB a, fun y hy => ?_, fun z v w => ?_, fun y hy v hv => ?_⟩,
    fun a y hy => (hG₀' a y hy).congr ((hB a).mem_nhds hy)
      (Eventually.of_forall fun _ _ _ => rfl) (hGeq a)⟩
  · obtain ⟨V, hV, hyV, -, hGV, -⟩ := hG₀' a y hy
    exact ((hGV.contDiffAt (hV.mem_nhds hyV)).congr_of_eventuallyEq
      (eventually_of_mem ((hB a).mem_nhds hy) fun z hz => hGeq a hz)).contDiffWithinAt
  · by_cases hz : z ∈ B a
    · rw [hGeq a hz]
      have hT := (hG₀' a z hz).tendsto_apply
      refine tendsto_nhds_unique (Riemannian.tendsto_clm_apply₂ hT tendsto_const_nhds
        tendsto_const_nhds) ((Riemannian.tendsto_clm_apply₂ hT tendsto_const_nhds
          tendsto_const_nhds).congr' ?_)
      exact (hφ.tendsto_atTop.eventually (hmet a)).mono fun i hi => hi.symm z w v
    · simp [G, hz]
  · rw [hGeq a hy]
    obtain ⟨c, hc, hci⟩ := hell a {y} (by simpa using hy) isCompact_singleton
    refine lt_of_lt_of_le (by positivity : (0 : ℝ) < c * ‖v‖ ^ 2) (ge_of_tendsto
      (Riemannian.tendsto_clm_apply₂ (hG₀' a y hy).tendsto_apply tendsto_const_nhds
        tendsto_const_nhds) ((hφ.tendsto_atTop.eventually hci).mono fun i hi => hi y rfl v))

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
  {ψ : ∀ i, κ → OpenPartialHomeomorph E (X i)}

/-- **Pointed limits.** A sequence of parametrised spaces of bounded geometry has a subsequence
converging with all derivatives to a complete Riemannian manifold. -/
theorem exists_pointedLimit (hB : ∀ a, IsOpen (B a)) (o : Σ a, B a)
    (hsrc : ∀ a, ∀ z ∈ B a, ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z, q.2 ∈ (ψ q.1 a).source)
    (hmet : ∀ a, ∀ᶠ i in atTop, Riemannian.IsMetricOn (g i a) (B a))
    (hgb : ∀ a n, SmoothLimit.IsBoundedUpTo n (fun i => g i a) (B a))
    (hell : ∀ a, SmoothLimit.IsEllipticOn (fun i => g i a) (B a))
    (hiso : ∀ a b, ∀ᶠ i in atTop, ∀ y ∈ B a, y ∈ (ψ i a).source → ψ i a y ∈ (ψ i b).target →
      (ψ i b).symm (ψ i a y) ∈ B b →
        ContDiffAt ℝ ∞ ((ψ i b).symm ∘ ψ i a) y ∧
          Riemannian.PullsBackNear (g i a) (g i b) ((ψ i b).symm ∘ ψ i a) y)
    (hseg : ∀ a, ∀ z ∈ B a, ∃ r > 0, ∀ᶠ i in atTop, ∀ y ∈ ball z r, ∀ y' ∈ ball z r, ∀ b > 0,
      (∀ w ∈ segment ℝ y y', g i a w (y' - y) (y' - y) ≤ b ^ 2) →
        dist (ψ i a y) (ψ i a y') ≤ b)
    (hbd : ∀ s : Σ a, B a, ∃ R : ℝ, ∀ᶠ i in atTop, dist (ψ i s.1 s.2) (ψ i o.1 o.2) ≤ R)
    (hball : ∀ a, ∀ z ∈ B a, ∀ r > 0, closedBall z r ⊆ B a →
      ∃ δ > 0, ∀ᶠ i in atTop, ball (ψ i a z) δ ⊆ ψ i a '' closedBall z r)
    (hsep : ∀ a, ∀ y ∈ B a, ∀ y' ∈ B a, y ≠ y' →
      ∃ c > 0, ∀ᶠ i in atTop, c ≤ dist (ψ i a y) (ψ i a y'))
    (hcov : ∀ R : ℝ, ∃ (F : Finset κ) (K : κ → Set E), (∀ a ∈ F, IsCompact (K a) ∧ K a ⊆ B a) ∧
      ∀ᶠ i in atTop, ball (ψ i o.1 o.2) R ⊆ ⋃ a ∈ F, ψ i a '' K a) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ChartedSpace E H)
      (_ : IsManifold 𝓘(ℝ, E) ∞ H)
      (gH : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : H => TangentSpace 𝓘(ℝ, E) x))
      (P : κ → OpenPartialHomeomorph E H),
      StrictMono φ ∧ ProperSpace H ∧ Riemannian.IsComplete gH ∧
      (∀ a, (P a).source = B a ∧ (P a).symm ∈ atlas E H) ∧ (⋃ a, (P a).target) = univ ∧
      (∀ a, ∀ y ∈ B a, SmoothConvergence.TendstoNear atTop (fun i => g (φ i) a)
        (Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric gH.inner (P a).symm) y) ∧
      (∀ a b, ∀ z ∈ B a, P a z ∈ (P b).target →
        (∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z, ψ (φ q.1) a q.2 ∈ (ψ (φ q.1) b).target) ∧
        SmoothConvergence.TendstoNear atTop (fun i y => (ψ (φ i) b).symm (ψ (φ i) a y))
          ((P b).symm ∘ P a) z) ∧
      (∀ a b, ∀ y ∈ B a, ∀ y' ∈ B b, Tendsto (fun i => dist (ψ (φ i) a y) (ψ (φ i) b y')) atTop
        (𝓝 (dist (P a y) (P b y')))) ∧
      ∀ a b, ∀ z ∈ B a, ∀ z' ∈ B b, P a z ≠ P b z' →
        ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (z, z'), ψ (φ p.1) a p.2.1 ≠ ψ (φ p.1) b p.2.2 := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  -- the parametrisations are locally uniformly Lipschitz
  have hlip : IsLocallyLipschitz B fun i a => (ψ i a : E → X i) := by
    intro a z hz
    obtain ⟨r, hr, hi⟩ := hseg a z hz
    obtain ⟨s, hs, hsB⟩ := nhds_basis_closedBall.mem_iff.1 ((hB a).mem_nhds hz)
    obtain ⟨C, hC⟩ := SmoothLimit.isBoundedUpTo_zero_iff.1 (hgb a 0) _ hsB (isCompact_closedBall z s)
    refine ⟨min r s, lt_min hr hs, √|C| + 1, ?_⟩
    filter_upwards [hi, hC] with i h1 h2 y hy y' hy'
    exact dist_le_of_segment_bound (fun w hw => h2 w (ball_subset_closedBall (ball_subset_ball
      (min_le_right _ _) ((convex_ball z (min r s)).segment_subset hy hy' hw))))
      (h1 y (ball_subset_ball (min_le_left _ _) hy) y' (ball_subset_ball (min_le_left _ _) hy'))
  obtain ⟨φ₁, G, hφ₁, hGm, hG₁⟩ := exists_subseq_tendstoNear_metric hB hmet hgb hell
  have hev₁ : ∀ {p : ℕ → Prop}, (∀ᶠ i in atTop, p i) → ∀ᶠ i in atTop, p (φ₁ i) :=
    fun h => hφ₁.tendsto_atTop.eventually h
  obtain ⟨φ₂, H, _, P, hφ₂, hproper, hP, hPcov, hdist⟩ := exists_limitSpace
    (p := fun i a => (ψ (φ₁ i) a : E → X (φ₁ i))) hB o
    (fun a z hz => by
      obtain ⟨r, hr, C, hC⟩ := hlip a z hz
      exact ⟨r, hr, C, hev₁ hC⟩)
    (fun s => (hbd s).imp fun R hR => hev₁ hR)
    (fun a z hz r hr hrB => (hball a z hz r hr hrB).imp fun δ h => ⟨h.1, hev₁ h.2⟩)
    (fun a y hy y' hy' hne => (hsep a y hy y' hy' hne).imp fun c h => ⟨h.1, hev₁ h.2⟩)
    (fun R => by
      obtain ⟨F, K, hK, hKi⟩ := hcov R
      exact ⟨F, K, hK, hev₁ hKi⟩)
  set φ : ℕ → ℕ := φ₁ ∘ φ₂ with hφ'
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hev : ∀ {p : ℕ → Prop}, (∀ᶠ i in atTop, p i) → ∀ᶠ i in atTop, p (φ i) :=
    fun h => hφ.tendsto_atTop.eventually h
  have hlip' : IsLocallyLipschitz B fun i a => (ψ (φ i) a : E → X (φ i)) := fun a z hz => by
    obtain ⟨r, hr, C, hC⟩ := hlip a z hz
    exact ⟨r, hr, C, hev hC⟩
  have hsrc' : ∀ a, ∀ z ∈ B a, ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z, q.2 ∈ (ψ (φ q.1) a).source :=
    fun a z hz => (hφ.tendsto_atTop.prodMap tendsto_id).eventually (hsrc a z hz)
  have hball' : ∀ a, ∀ z ∈ B a, ∀ r > 0, closedBall z r ⊆ B a →
      ∃ δ > 0, ∀ᶠ i in atTop, ball (ψ (φ i) a z) δ ⊆ ψ (φ i) a '' closedBall z r :=
    fun a z hz r hr hrB => (hball a z hz r hr hrB).imp fun δ h => ⟨h.1, hev h.2⟩
  have hbdd : ∀ a n, SmoothLimit.IsBoundedUpTo n (fun i => g (φ i) a) (B a) :=
    fun a n k hk K hK hK' => (hgb a n k hk K hK hK').imp fun C hC => hev hC
  have hell' : ∀ a, SmoothLimit.IsEllipticOn (fun i => g (φ i) a) (B a) :=
    fun a K hK hK' => (hell a K hK hK').imp fun c h => ⟨h.1, hev h.2⟩
  have hest : ∀ (a b : κ) (O L : Set E), IsOpen O → O ⊆ B a → IsCompact L → L ⊆ B b →
      (∀ᶠ i in atTop, ∀ y ∈ O, y ∈ (ψ (φ i) a).source ∧ ψ (φ i) a y ∈ (ψ (φ i) b).target ∧
        (ψ (φ i) b).symm (ψ (φ i) a y) ∈ L) →
      (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fun y => (ψ (φ i) b).symm (ψ (φ i) a y)) O) ∧
        ∀ (k : ℕ) (K : Set E), K ⊆ O → IsCompact K → ∃ C, ∀ᶠ i in atTop, ∀ y ∈ K,
          ‖iteratedFDeriv ℝ k (fun y => (ψ (φ i) b).symm (ψ (φ i) a y)) y‖ ≤ C := by
    intro a b O L hO hOB hL hLB hev'
    have hτ : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fun y => (ψ (φ i) b).symm (ψ (φ i) a y)) O ∧
        MapsTo (fun y => (ψ (φ i) b).symm (ψ (φ i) a y)) O (B b) ∧
        ∀ y ∈ O, Riemannian.PullsBackNear (g (φ i) a) (g (φ i) b)
          (fun y => (ψ (φ i) b).symm (ψ (φ i) a y)) y := by
      filter_upwards [hev', hev (hiso a b)] with i h1 h2
      have h3 := fun y (hy : y ∈ O) => h2 y (hOB hy) (h1 y hy).1 (h1 y hy).2.1 (hLB (h1 y hy).2.2)
      exact ⟨fun y hy => (h3 y hy).1.contDiffWithinAt, fun y hy => hLB (h1 y hy).2.2,
        fun y hy => (h3 y hy).2⟩
    refine ⟨hτ.mono fun i hi => hi.1, fun k K hK hK' => ?_⟩
    refine SmoothLimit.isBoundedUpTo_of_pullsBack hO (hB b)
      ((hev (hmet a)).mono fun i hi => ⟨hO, hi.contDiffOn.mono hOB, hi.symm,
        fun y hy => hi.pos y (hOB hy)⟩) (hev (hmet b)) (fun n => (hbdd a n).mono hOB) (hbdd b)
      ((hell' a).mono hOB) (hell' b) hτ
      (fun K' hK' _ => ⟨L, hL, hLB, hev'.mono fun i hi y hy => (hi y (hK' hy)).2.2⟩) k k le_rfl K
      hK hK'
  obtain ⟨cs, hman, hPs⟩ := exists_chartedSpace (ψ := fun i => ψ (φ i)) hP hsrc' hdist hlip'
    hball' hest hPcov
  have htrans : ∀ a b, ∀ z ∈ B a, P a z ∈ (P b).target →
      (∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z, ψ (φ q.1) a q.2 ∈ (ψ (φ q.1) b).target) ∧
      SmoothConvergence.TendstoNear atTop (fun i y => (ψ (φ i) b).symm (ψ (φ i) a y))
        ((P b).symm ∘ P a) z := fun a b z hz hzb =>
    tendstoNear_transition (ψ := fun i => ψ (φ i)) hP hsrc' hdist hlip' hball' hest hz hzb
  have hG : ∀ a, ∀ y ∈ B a, SmoothConvergence.TendstoNear atTop (fun i => g (φ i) a) (G a) y :=
    fun a y hy => (hG₁ a y hy).comp_tendsto hφ₂.tendsto_atTop (Eventually.of_forall fun _ => rfl)
  obtain ⟨gH, hgH⟩ := Riemannian.exists_metric_of_charts (P := P) (fun a => (hPs a).1) hPcov G
    (fun a => (hP a).symm ▸ hGm a) fun a b y hy hyb => by
      rw [hP] at hy
      refine SmoothConvergence.pullsBackNear_of_tendstoNear (W := B b)
        (O := (P a).source ∩ P a ⁻¹' (P b).target)
        ((P a).isOpen_inter_preimage (P b).open_target) ⟨(hP a).symm ▸ hy, hyb⟩
        (fun z hz => hP b ▸ (P b).map_target hz.2) (fun z hz => (htrans a b z (hP a ▸ hz.1) hz.2).2)
        (fun z hz => hG a z (hP a ▸ hz.1)) (hG b) fun z hz => ?_
      have hzb : (P b).symm (P a z) ∈ B b := hP b ▸ (P b).map_target hz.2
      obtain ⟨r, hr, hrB⟩ := nhds_basis_closedBall.mem_iff.1 ((hB b).mem_nhds hzb)
      obtain ⟨O, -, hzO, -, hO⟩ := exists_nhds_transition (ψ := fun i => ψ (φ i)) hP hsrc' hdist
        hlip' hball' (hP a ▸ hz.1) hzb ((P b).right_inv hz.2).symm hr hrB
      filter_upwards [hO, hev (hiso a b)] with i h1 h2
      obtain ⟨h3, h4, h5⟩ := h1 z hzO
      exact (h2 z (hP a ▸ hz.1) h3 h4 (hrB h5)).2
  refine ⟨φ, H, inferInstance, cs, hman, gH, P, hφ, hproper, ?_, fun a => ⟨hP a, (hPs a).1⟩, hPcov,
    fun a y hy => (hG a y hy).congr ((hB a).mem_nhds hy) (Eventually.of_forall fun _ _ _ => rfl)
      fun z hz => hgH a z ((hP a).symm ▸ hz), htrans, hdist, fun a b z hz z' hz' hne => ?_⟩
  · refine Riemannian.IsComplete.of_segment_bound gH (P := P) (fun a => (hPs a).1) hPcov
      fun a z hz => ?_
    rw [hP] at hz
    obtain ⟨r₀, hr₀, hi⟩ := hseg a z hz
    obtain ⟨r, hr, hrB⟩ := nhds_basis_ball.mem_iff.1
      (inter_mem (ball_mem_nhds z hr₀) ((hB a).mem_nhds hz))
    refine ⟨r, hr, fun y hy y' hy' b hb hw => ?_⟩
    refine le_of_tendsto (hdist a a y (hrB hy).2 y' (hrB hy').2) ?_
    have hsegB : segment ℝ y y' ⊆ B a := fun w hw' =>
      (hrB ((convex_ball z r).segment_subset hy hy' hw')).2
    have hcpt : IsCompact (segment ℝ y y') := by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have hle : ∀ᶠ i in atTop, ∀ w ∈ segment ℝ y y', g (φ i) a w (y' - y) (y' - y) ≤ b ^ 2 := by
      refine (hcpt.induction_on (p := fun s => ∀ᶠ i in atTop, ∀ w ∈ s, w ∈ segment ℝ y y' →
          g (φ i) a w (y' - y) (y' - y) ≤ b ^ 2)
        (Eventually.of_forall fun _ w hw' => absurd hw' (notMem_empty w))
        (fun s t hst ht => ht.mono fun i hi w hw' => hi w (hst hw'))
        (fun s t hs ht => by
          filter_upwards [hs, ht] with i h1 h2 w hw'
          exact hw'.elim (h1 w) (h2 w)) fun w hw' => ?_).mono fun i hi w hw' => hi w hw' hw'
      have hlt : G a w (y' - y) (y' - y) < b ^ 2 :=
        hgH a w ((hP a).symm ▸ hsegB hw') ▸ hw w hw'
      have ht : Tendsto (fun q : ℕ × E => g (φ q.1) a q.2 (y' - y) (y' - y)) (atTop ×ˢ 𝓝 w)
          (𝓝 (G a w (y' - y) (y' - y))) :=
        Riemannian.tendsto_clm_apply₂ (hG a w (hsegB hw')).tendsto_prod tendsto_const_nhds
          tendsto_const_nhds
      obtain ⟨pa, hpa, pb, hpb, h⟩ := eventually_prod_iff.1 (ht.eventually (gt_mem_nhds hlt))
      exact ⟨{v | pb v}, mem_nhdsWithin_of_mem_nhds hpb,
        hpa.mono fun i hi v hv _ => (h hi hv).le⟩
    filter_upwards [hev hi, hle] with i h1 h2
    exact h1 y (hrB hy).1 y' (hrB hy').1 b hb h2
  · set d := dist (P a z) (P b z')
    have hd : 0 < d := dist_pos.2 hne
    obtain ⟨W, hW, hWi⟩ := hlip'.exists_nhds_dist_lt hz (show (0 : ℝ) < d / 4 by linarith)
    obtain ⟨W', hW', hW'i⟩ := hlip'.exists_nhds_dist_lt hz' (show (0 : ℝ) < d / 4 by linarith)
    rw [nhds_prod_eq]
    filter_upwards [((hWi.and hW'i).and ((hdist a b z hz z' hz').eventually
      (lt_mem_nhds (show d / 2 < d by linarith)))).prod_mk (prod_mem_prod hW hW')] with p hp heq
    have h1 := hp.1.1.1 _ hp.2.1
    have h2 := hp.1.1.2 _ hp.2.2
    have h3 : d / 2 < dist (ψ (φ p.1) a z) (ψ (φ p.1) b z') := hp.1.2
    rw [heq, dist_comm] at h1
    linarith [dist_triangle (ψ (φ p.1) a z) (ψ (φ p.1) b p.2.2) (ψ (φ p.1) b z')]

end LimitSpace
