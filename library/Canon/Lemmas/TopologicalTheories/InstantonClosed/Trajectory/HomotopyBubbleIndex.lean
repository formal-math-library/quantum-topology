/-
The index left to a bubble limit of solutions of interpolating data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BubbleIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationEnergy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.EndClass

/-!
# Bubbles of solutions of interpolating data

Let solutions of interpolating data converge, off finitely many times, to a solution from `p` to
`q` which loses positive integers of the drop.  The long segments before and after are segments of
trajectories, so by index positivity the index of the solutions is at least that of the limit and
eight times the loss; a bubble far out costs eight in a segment.  Hence solutions of index less
than eight have bounded velocity.

## Main definitions

* `FarTopology.InstantonClosed.IsEndedSolution`: paths with exponential ends which solve the
  equations of the two ends outside an interval.
* `FarTopology.InstantonClosed.IsContinuationBubbleLimit`: limits with bubbles at finitely many
  times.
* `FarTopology.InstantonClosed.IsOuterLimit`: limits seen outside an interval.

## Main results

* `FarTopology.InstantonClosed.exists_inner_settled`: settled times next to a limit.
* `FarTopology.InstantonClosed.exists_continuation_segments`: the segments before and after.
* `FarTopology.InstantonClosed.index_ge_of_outerLimit`, `index_ge_of_bubbleLimit`: the index
  inequality.
* `FarTopology.InstantonClosed.eight_le_of_segment_bubble`: a bubble in a segment costs eight.
* `FarTopology.InstantonClosed.exists_bound_velocity_of_outerLimits`,
  `FarTopology.InstantonClosed.exists_bound_continuation_velocity`: no bubbles below index eight.
-/

open Set Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- Near an end a solution is near the limit: up to gauge, in the value of the functional and
with a small velocity. -/
theorem eventually_near_end {A : ℝ → Form M} (hA' : ∀ t, IsConnection (A t)) {γ : Form M}
    (hγ : IsConnection γ) {S : Set ℝ} {l : Filter ℝ} (hS : S ∈ l)
    (habs : Tendsto (fun t : ℝ => |t|) l atTop)
    (hs : IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), A t - γ))
    (hflow : ∀ᶠ t in l, formVelocity A t = vectorField P π (A t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, dist (GaugeSpace.point (e := e) (A t) (hA' t)) (GaugeSpace.point γ hγ) < ε ∧
      |perturbedChernSimons P π (A t) - perturbedChernSimons P π γ| < ε ∧
      ∀ i x, ‖vectorField P π (A t) i x‖ ≤ ε := by
  have h1 := (tendsto_point_of_isExpSmall hA' hγ hS habs hs).eventually (Metric.ball_mem_nhds _ hε)
  have h2 := (tendsto_perturbedChernSimons (P := P) (π := π) hS habs hγ hA' hs).eventually
    (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hC⟩ := hs
  obtain ⟨C, hC⟩ := hC 1 []
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-δ * |t|)) l (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (habs.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C)
  filter_upwards [h1, h2, hS, hflow, hlim.eventually (eventually_le_nhds hε)] with t hd hc ht hf he
  refine ⟨hd, (Real.dist_eq _ _).symm.trans_lt hc, fun i x => ?_⟩
  have h := (hC t ht x).2 i
  rw [timeDeriv_iterate_sub A γ 0] at h
  exact (le_of_eq_of_le (by rw [← hf]; rfl) h).trans he

/-- Intervals on which a path solves the flow equation are segments. -/
theorem isSegmentSeq_of_solution {A : ℕ → ℝ → Form M} (hA : ∀ n, IsSmoothPath (A n))
    (hA' : ∀ n t, IsConnection (A n t)) {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n)
    (hflow : ∀ n, ∀ t ∈ Icc (a n) (b n), formVelocity (A n) t = vectorField P π (A n t)) :
    IsSegmentSeq P π A hA' a b where
  le := hab
  antitone n s hs t ht hst := by
    have h := integral_Icc_energy (hA n) (hA' n) hst fun r hr =>
      hflow n r (Icc_subset_Icc hs.1 ht.2 hr)
    have h0 : 0 ≤ ∫ r in Icc s t, l2Inner e (formVelocity (A n) r) (formVelocity (A n) r) :=
      MeasureTheory.integral_nonneg fun r => l2Inner_self_nonneg _
    rw [h] at h0
    linarith [(mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 2 * Real.pi ^ 2 by positivity)).1 h0]
  continuous n t ht := (hasDerivAt_perturbedChernSimons_of_solution (hA n) (hA' n)
    (hflow n t ht)).continuousAt.continuousWithinAt
  continuous_point n :=
    (GaugeSpace.continuous_point (hA' n) fun a => (hA n a).continuous).continuousOn

omit [CompactSpace M] [T2Space M] in
/-- Before the time zero and after the time one solutions of interpolating data solve the
equations of the two ends. -/
theorem continuation_flow_outside (H : Homotopy P π P' π') {x y : Form M} {B : ℝ → Form M}
    (h : H.IsFlowLine x y B) :
    (∀ t < (0 : ℝ), formVelocity B t = vectorField P π (B t)) ∧
      ∀ t > (1 : ℝ), formVelocity B t = vectorField P' π' (B t) :=
  ⟨fun t ht => (funext fun i => funext fun z => h.2.2.1 t i z).trans (flowField_of_neg H ht _),
    fun t ht => (funext fun i => funext fun z => h.2.2.1 t i z).trans
      (flowField_of_one_lt H ht _)⟩

variable (P π P' π') in
/-- The path `A` goes from `α` to `β` exponentially, in the frames of the two ends, and solves the
equations of the two ends outside `[-R₀, R₀]`. -/
structure IsEndedSolution (R₀ : ℝ) (α β : Form M) (A : ℝ → Form M) : Prop where
  /-- The values are connections. -/
  conn : ∀ t, IsConnection (A t)
  /-- The path is smooth. -/
  smooth : IsSmoothPath A
  /-- The equation at the left. -/
  flow_left : ∀ t < -R₀, formVelocity A t = vectorField P π (A t)
  /-- The equation at the right. -/
  flow_right : ∀ t > R₀, formVelocity A t = vectorField P' π' (A t)
  /-- The end at minus infinity. -/
  left : IsExpSmall e (Iic 0) fun t => ((0 : M → ℍ[ℝ]), A t - α)
  /-- The end at plus infinity. -/
  right : IsExpSmall e' (Ici 0) fun t => ((0 : M → ℍ[ℝ]), A t - β)

variable (H : Homotopy P π P' π')

omit [T2Space M] in
/-- A solution of interpolating data is one of the two ends outside `[-1, 1]`. -/
theorem isEndedSolution_of_isFlowLine {α β : Form M} {A : ℝ → Form M} (h : H.IsFlowLine α β A)
    (hβ : IsConnection β) : IsEndedSolution P π P' π' 1 α β A where
  conn := h.1
  smooth := h.2.1
  flow_left t ht := (continuation_flow_outside H h).1 t (by linarith)
  flow_right := (continuation_flow_outside H h).2
  left := h.2.2.2.1
  right := by
    simpa only [turnPair, matForm_one] using isExpSmall_turnPair (e' := e') (T := fun _ => 1)
      (fun _ _ => contMDiff_const) (isSmoothPairPath_sub h.2.1 hβ) h.2.2.2.2

variable (P π P' π') in
/-- Outside `[-R, R]` the paths `A n` converge to `w` up to gauge and in the norms of the
velocities, the drop losing `L`. -/
structure IsOuterLimit (A : ℕ → ℝ → Form M) (hA : ∀ n t, IsConnection (A n t)) (w : ℝ → Form M)
    (hw : ∀ t, IsConnection (w t)) (R L : ℝ) : Prop where
  /-- Convergence at the left. -/
  left : ∀ K ⊆ Iio (-R), IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ K,
    dist (GaugeSpace.point (e := e) (A n t) (hA n t)) (GaugeSpace.point (w t) (hw t)) ≤ ε ∧
      ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ‖vectorField P π (w t) i x‖ + ε
  /-- Convergence at the right. -/
  right : ∀ K ⊆ Ioi R, IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ K,
    dist (GaugeSpace.point (e := e') (A n t) (hA n t)) (GaugeSpace.point (w t) (hw t)) ≤ ε ∧
      ∀ i x, ‖vectorField P' π' (A n t) i x‖ ≤ ‖vectorField P' π' (w t) i x‖ + ε
  /-- The drops converge up to the loss. -/
  drop : ∀ s < -R, ∀ t > R, Tendsto
    (fun n => perturbedChernSimons P π (A n s) - perturbedChernSimons P' π' (A n t)) atTop
    (𝓝 (perturbedChernSimons P π (w s) - perturbedChernSimons P' π' (w t) + L))

omit [T2Space M] in
/-- A subsequence has the same outer limit. -/
theorem IsOuterLimit.comp {A : ℕ → ℝ → Form M} {hA : ∀ n t, IsConnection (A n t)} {w : ℝ → Form M}
    {hw : ∀ t, IsConnection (w t)} {R L : ℝ} (h : IsOuterLimit P π P' π' A hA w hw R L)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsOuterLimit P π P' π' (fun n => A (φ n)) (fun n => hA (φ n)) w hw R L where
  left K hK hKc ε hε := hφ.tendsto_atTop.eventually (h.left K hK hKc ε hε)
  right K hK hKc ε hε := hφ.tendsto_atTop.eventually (h.right K hK hKc ε hε)
  drop s hs t ht := (h.drop s hs t ht).comp hφ.tendsto_atTop

/-- The path `w` is a limit of the paths `A n` with bubbles at the times in `S`: up to gauge and in
the norms of the velocities before `0` in the first frame and after `1` in the second, with bounded
velocity off `S`, and with the drop losing the integers `ℓ`. -/
structure IsContinuationBubbleLimit (A : ℕ → ℝ → Form M) (hA : ∀ n t, IsConnection (A n t))
    (w : ℝ → Form M) (hw : ∀ t, IsConnection (w t)) (S : Finset ℝ) (ℓ : ℝ → ℕ) : Prop where
  /-- Convergence before the time zero. -/
  tendsto_left : ∀ K : Set ℝ, IsCompact K → K ⊆ Iic 0 → Disjoint K ↑S → ∀ ε > 0,
    ∀ᶠ n in atTop, ∀ t ∈ K,
      dist (GaugeSpace.point (e := e) (A n t) (hA n t)) (GaugeSpace.point (w t) (hw t)) ≤ ε ∧
        ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ‖vectorField P π (w t) i x‖ + ε
  /-- Convergence after the time one. -/
  tendsto_right : ∀ K : Set ℝ, IsCompact K → K ⊆ Ici 1 → Disjoint K ↑S → ∀ ε > 0,
    ∀ᶠ n in atTop, ∀ t ∈ K,
      dist (GaugeSpace.point (e := e') (A n t) (hA n t)) (GaugeSpace.point (w t) (hw t)) ≤ ε ∧
        ∀ i x, ‖vectorField P' π' (A n t) i x‖ ≤ ‖vectorField P' π' (w t) i x‖ + ε
  /-- Away from the bubbles the velocity is bounded. -/
  velocity : ∀ K : Set ℝ, IsCompact K → Disjoint K ↑S → ∃ V, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ i x,
    ‖(starCurvature (H.frame t) (A n t) + H.gradient t (A n t)) i x‖ ≤ V
  /-- The drops converge up to the loss at the bubbles. -/
  drop : ∀ s ≤ 0, ∀ t, 1 ≤ t → s ∉ S → t ∉ S → Tendsto
    (fun n => perturbedChernSimons P π (A n s) - perturbedChernSimons P' π' (A n t)) atTop
    (𝓝 (perturbedChernSimons P π (w s) - perturbedChernSimons P' π' (w t) +
      ∑ r ∈ S.filter (fun r => s < r ∧ r < t), (ℓ r : ℝ)))
  /-- Something is lost at each bubble. -/
  one_le : ∀ s ∈ S, 1 ≤ ℓ s

omit [T2Space M] in
/-- Outside a radius containing the bubbles a limit with bubbles loses all of their integers. -/
theorem IsContinuationBubbleLimit.exists_isOuterLimit {H : Homotopy P π P' π'}
    {A : ℕ → ℝ → Form M} {hA : ∀ n t, IsConnection (A n t)} {w : ℝ → Form M}
    {hw : ∀ t, IsConnection (w t)} {S : Finset ℝ} {ℓ : ℝ → ℕ}
    (hl : IsContinuationBubbleLimit H A hA w hw S ℓ) :
    ∃ R : ℝ, 1 ≤ R ∧ IsOuterLimit P π P' π' A hA w hw R (∑ r ∈ S, (ℓ r : ℝ)) := by
  obtain ⟨T, hT⟩ := (S.image fun r => |r|).bddAbove
  set R := max T 1
  have hSR : ∀ r ∈ S, -R ≤ r ∧ r ≤ R := fun r hr =>
    abs_le.1 ((hT (Finset.mem_image_of_mem (fun r => |r|) hr)).trans (le_max_left T 1))
  have hR : 1 ≤ R := le_max_right T 1
  refine ⟨R, hR, ⟨fun K hK hKc => hl.tendsto_left K hKc
      (fun t ht => show t ≤ 0 by linarith [mem_Iio.1 (hK ht)])
      (disjoint_left.2 fun t ht hts => (hK ht).not_ge (hSR t hts).1),
    fun K hK hKc => hl.tendsto_right K hKc
      (fun t ht => show 1 ≤ t by linarith [mem_Ioi.1 (hK ht)])
      (disjoint_left.2 fun t ht hts => (hK ht).not_ge (hSR t hts).2), fun s hs t ht => ?_⟩⟩
  have h := hl.drop s (by linarith) t (by linarith)
    (fun hm => hs.not_ge (hSR s hm).1) fun hm => ht.not_ge (hSR t hm).2
  rwa [Finset.filter_true_of_mem fun r hr =>
    ⟨hs.trans_le (hSR r hr).1, (hSR r hr).2.trans_lt ht⟩] at h

/-- **Times settled at the start.**  Paths which exponentially leave connections of the class of
`a`, solving the equation far enough back, have times before `-G n`, by more and more, around
which they are settled at `a`, with values tending to those at their starts. -/
theorem exists_settled_atBot {A : ℕ → ℝ → Form M} (hA : ∀ n t, IsConnection (A n t))
    {α : ℕ → Form M} (hα : ∀ n, IsConnection (α n)) {a : Form M} (ha : IsConnection a)
    (hαa : ∀ n, GaugeSpace.point (e := e) (α n) (hα n) = GaugeSpace.point a ha)
    (hleft : ∀ n, IsExpSmall e (Iic 0) fun t => ((0 : M → ℍ[ℝ]), A n t - α n))
    (hflow : ∀ n, ∀ᶠ t in atBot, formVelocity (A n) t = vectorField P π (A n t)) (G : ℕ → ℝ) :
    ∃ c : ℕ → ℝ, (∀ n : ℕ, c n + n ≤ -G n) ∧ IsSettled P π A hA c (GaugeSpace.point a ha) ∧
      Tendsto (fun n => perturbedChernSimons P π (A n (c n)) - perturbedChernSimons P π (α n)) atTop
        (𝓝 0) := by
  have hc : ∀ n : ℕ, ∃ c, c + n ≤ -G n ∧ ∀ t ≤ c + n,
      dist (GaugeSpace.point (e := e) (A n t) (hA n t)) (GaugeSpace.point a ha) <
          1 / ((n : ℝ) + 1) ∧
        |perturbedChernSimons P π (A n t) - perturbedChernSimons P π (α n)| < 1 / ((n : ℝ) + 1) ∧
        ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨U, hU⟩ := eventually_atBot.1 (eventually_near_end (hA n) (hα n) (Iic_mem_atBot 0)
      tendsto_abs_atBot_atTop (hleft n) (hflow n) (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    exact ⟨min (U - n) (-G n - n), by linarith [min_le_right (U - n) (-G n - n)],
      fun t ht => hαa n ▸ hU t (by linarith [min_le_left (U - n) (-G n - n)])⟩
  choose c hcG hc using hc
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨c, hcG, fun R ε hε => ?_, squeeze_zero_norm (fun n => ?_) h0⟩
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R,
      h0.eventually (eventually_le_nhds (lt_min hε one_pos))] with n hn hn' t ht
    have h := hc n t (by linarith [(abs_le.1 ht).2])
    exact ⟨(h.1.le.trans hn').trans (min_le_left _ _),
      fun i x => ((h.2.2 i x).trans hn').trans (min_le_right _ _)⟩
  · exact (Real.norm_eq_abs _).trans_le
      (hc n _ (le_add_of_nonneg_right n.cast_nonneg)).2.1.le

/-- **Times settled at the end**, after `G n` by more and more. -/
theorem exists_settled_atTop {A : ℕ → ℝ → Form M} (hA : ∀ n t, IsConnection (A n t))
    {β : ℕ → Form M} (hβ : ∀ n, IsConnection (β n)) {b : Form M} (hb : IsConnection b)
    (hβb : ∀ n, GaugeSpace.point (e := e) (β n) (hβ n) = GaugeSpace.point b hb)
    (hright : ∀ n, IsExpSmall e (Ici 0) fun t => ((0 : M → ℍ[ℝ]), A n t - β n))
    (hflow : ∀ n, ∀ᶠ t in atTop, formVelocity (A n) t = vectorField P π (A n t)) (G : ℕ → ℝ) :
    ∃ d : ℕ → ℝ, (∀ n : ℕ, G n + n ≤ d n) ∧ IsSettled P π A hA d (GaugeSpace.point b hb) ∧
      Tendsto (fun n => perturbedChernSimons P π (A n (d n)) - perturbedChernSimons P π (β n)) atTop
        (𝓝 0) := by
  have hd : ∀ n : ℕ, ∃ d, G n + n ≤ d ∧ ∀ t, d - n ≤ t →
      dist (GaugeSpace.point (e := e) (A n t) (hA n t)) (GaugeSpace.point b hb) <
          1 / ((n : ℝ) + 1) ∧
        |perturbedChernSimons P π (A n t) - perturbedChernSimons P π (β n)| < 1 / ((n : ℝ) + 1) ∧
        ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨U, hU⟩ := eventually_atTop.1 (eventually_near_end (hA n) (hβ n) (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop (hright n) (hflow n) (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    exact ⟨max (U + n) (G n + n), le_max_right _ _,
      fun t ht => hβb n ▸ hU t (by linarith [le_max_left (U + n) (G n + n)])⟩
  choose d hdG hd using hd
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨d, hdG, fun R ε hε => ?_, squeeze_zero_norm (fun n => ?_) h0⟩
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R,
      h0.eventually (eventually_le_nhds (lt_min hε one_pos))] with n hn hn' t ht
    have h := hd n t (by linarith [(abs_le.1 ht).1])
    exact ⟨(h.1.le.trans hn').trans (min_le_left _ _),
      fun i x => ((h.2.2 i x).trans hn').trans (min_le_right _ _)⟩
  · exact (Real.norm_eq_abs _).trans_le (hd n _ (sub_le_self _ n.cast_nonneg)).2.1.le

/-- **Settled times next to a bubble limit.**  Paths which converge outside `[-R, R]` to a solution
from `p` to `q` losing `L` have times which tend to infinity less fast than `G`, at whose negatives
they are settled at `p` and at which they are settled at `q`, the drop between tending to that of
the solution plus the loss. -/
theorem exists_inner_settled {R₀ : ℝ} {A : ℕ → ℝ → Form M} (hA : ∀ n t, IsConnection (A n t))
    {p q : Form M} (hp : IsConnection p) (hq : IsConnection q) {w : ℝ → Form M}
    (hw : IsEndedSolution P π P' π' R₀ p q w) {R L : ℝ}
    (hl : IsOuterLimit P π P' π' A hA w hw.conn R L) {G : ℕ → ℝ} (hG : Tendsto G atTop atTop) :
    ∃ u : ℕ → ℝ, (∀ n, R₀ < u n) ∧ (∀ R' : ℝ, ∀ᶠ n in atTop, u n + R' ≤ G n) ∧
      IsSettled P π A hA (fun n => -u n) (GaugeSpace.point p hp) ∧
      IsSettled P' π' A hA u (GaugeSpace.point q hq) ∧
      Tendsto (fun n => perturbedChernSimons P π (A n (-u n)) -
        perturbedChernSimons P' π' (A n (u n))) atTop
        (𝓝 (perturbedChernSimons P π p - perturbedChernSimons P' π' q + L)) := by
  classical
  set CS := perturbedChernSimons P π
  set CS' := perturbedChernSimons P' π'
  obtain ⟨hleft, hright, hdrop⟩ := hl
  have hbot : ∀ {ε : ℝ}, 0 < ε → ∃ U : ℝ, ∀ t ≤ U,
      dist (GaugeSpace.point (e := e) (w t) (hw.conn t)) (GaugeSpace.point p hp) < ε ∧
        |CS (w t) - CS p| < ε ∧ ∀ i z, ‖vectorField P π (w t) i z‖ ≤ ε := fun hε =>
    eventually_atBot.1 (eventually_near_end hw.conn hp (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
      hw.left ((eventually_lt_atBot _).mono hw.flow_left) hε)
  have htop : ∀ {ε : ℝ}, 0 < ε → ∃ U : ℝ, ∀ t ≥ U,
      dist (GaugeSpace.point (e := e') (w t) (hw.conn t)) (GaugeSpace.point q hq) < ε ∧
        |CS' (w t) - CS' q| < ε ∧ ∀ i z, ‖vectorField P' π' (w t) i z‖ ≤ ε := fun hε =>
    eventually_atTop.1 (eventually_near_end hw.conn hq (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
      hw.right ((eventually_gt_atTop _).mono hw.flow_right) hε)
  -- windows
  set T : ℝ := max R R₀ + 1
  have hT : R < T ∧ R₀ < T := by
    have := le_max_left R R₀
    have := le_max_right R R₀
    constructor <;> simp only [T] <;> linarith
  set r : ℕ → ℝ := fun j => T + 2 * j
  have hr : ∀ j, T ≤ r j := fun j => le_add_of_nonneg_right (by positivity)
  let Q : ℕ → ℕ → Prop := fun j n =>
    (∀ t ∈ Icc (-(T + 3 * j)) (-T),
      dist (GaugeSpace.point (e := e) (A n t) (hA n t))
          (GaugeSpace.point (w t) (hw.conn t)) ≤
          1 / ((j : ℝ) + 1) ∧
        ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ‖vectorField P π (w t) i x‖ + 1 / ((j : ℝ) + 1)) ∧
    (∀ t ∈ Icc T (T + 3 * j),
      dist (GaugeSpace.point (e := e') (A n t) (hA n t))
          (GaugeSpace.point (w t) (hw.conn t)) ≤
          1 / ((j : ℝ) + 1) ∧
        ∀ i x, ‖vectorField P' π' (A n t) i x‖ ≤
          ‖vectorField P' π' (w t) i x‖ + 1 / ((j : ℝ) + 1)) ∧
    |CS (A n (-r j)) - CS' (A n (r j)) - (CS (w (-r j)) - CS' (w (r j)) + L)| <
      1 / ((j : ℝ) + 1) ∧ r j + j ≤ G n
  have hQ : ∀ j, ∀ᶠ n in atTop, Q j n := fun j =>
    (hleft _ (fun t ht => show t < -R by linarith [ht.2, hT.1]) isCompact_Icc _
      Nat.one_div_pos_of_nat).and <|
    (hright _ (fun t ht => show R < t by linarith [ht.1, hT.1]) isCompact_Icc _
      Nat.one_div_pos_of_nat).and
    ((((hdrop _ (show -r j < -R by linarith [hr j, hT.1]) _ (hT.1.trans_le (hr j))).eventually
      (Metric.ball_mem_nhds _ Nat.one_div_pos_of_nat)).mono fun n hn =>
        (Real.dist_eq _ _).symm.trans_lt hn).and (hG.eventually (eventually_ge_atTop (r j + j))))
  let J : ℕ → ℕ := fun n => Nat.findGreatest (fun j => Q j n) n
  have hJtop : Tendsto J atTop atTop := tendsto_atTop.2 fun j => by
    filter_upwards [hQ j, eventually_ge_atTop j] with n hn hjn
    exact Nat.le_findGreatest hjn hn
  have hJQ : ∀ᶠ n in atTop, Q (J n) n := by
    filter_upwards [hQ 0] with n hn
    exact Nat.findGreatest_spec (P := fun j => Q j n) (Nat.zero_le n) hn
  set u : ℕ → ℝ := fun n => r (J n)
  have hutop : Tendsto u atTop atTop := (tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).comp hJtop
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hJ0 : Tendsto (fun n => 1 / ((J n : ℝ) + 1)) atTop (𝓝 0) := h0.comp hJtop
  refine ⟨u, fun n => hT.2.trans_le (hr _), fun R' => ?_, fun R' ε hε => ?_, fun R' ε hε => ?_, ?_⟩
  · filter_upwards [hJQ, (tendsto_natCast_atTop_atTop (R := ℝ)).comp hJtop |>.eventually
      (eventually_ge_atTop R')] with k hk hkJ
    simp only [Function.comp_apply] at hkJ
    simp only [u]
    linarith [hk.2.2.2]
  · obtain ⟨U, hU⟩ := hbot (show 0 < min (ε / 2) (1 / 2) by positivity)
    filter_upwards [hJQ, (tendsto_natCast_atTop_atTop (R := ℝ)).comp hJtop |>.eventually
        (eventually_ge_atTop (max R' (-U - T + R'))),
      hJ0.eventually (eventually_le_nhds (show (0 : ℝ) < min (ε / 2) (1 / 2) by positivity))]
      with k hk hkJ hk' t ht
    simp only [Function.comp_apply, max_le_iff] at hkJ
    simp only [u, r] at ht
    have ht' := abs_le.1 ht
    have hq := hk.1 t ⟨by linarith, by linarith⟩
    have hw' := hU t (by linarith [(J k).cast_nonneg (α := ℝ)])
    have hm1 := min_le_left (ε / 2) (1 / 2)
    have hm2 := min_le_right (ε / 2) (1 / 2)
    exact ⟨(dist_triangle _ _ _).trans (by linarith [hq.1, hw'.1]),
      fun i z => by linarith [hq.2 i z, hw'.2.2 i z]⟩
  · obtain ⟨U, hU⟩ := htop (show 0 < min (ε / 2) (1 / 2) by positivity)
    filter_upwards [hJQ, (tendsto_natCast_atTop_atTop (R := ℝ)).comp hJtop |>.eventually
        (eventually_ge_atTop (max R' (U - T + R'))),
      hJ0.eventually (eventually_le_nhds (show (0 : ℝ) < min (ε / 2) (1 / 2) by positivity))]
      with k hk hkJ hk' t ht
    simp only [Function.comp_apply, max_le_iff] at hkJ
    simp only [u, r] at ht
    have ht' := abs_le.1 ht
    have hq := hk.2.1 t ⟨by linarith, by linarith⟩
    have hw' := hU t (by linarith [(J k).cast_nonneg (α := ℝ)])
    have hm1 := min_le_left (ε / 2) (1 / 2)
    have hm2 := min_le_right (ε / 2) (1 / 2)
    exact ⟨(dist_triangle _ _ _).trans (by linarith [hq.1, hw'.1]),
      fun i z => by linarith [hq.2 i z, hw'.2.2 i z]⟩
  · have hwlim := (((tendsto_perturbedChernSimons (P := P) (π := π) (Iic_mem_atBot 0)
      tendsto_abs_atBot_atTop hp hw.conn hw.left).comp
        (tendsto_neg_atTop_atBot.comp hutop)).sub
        ((tendsto_perturbedChernSimons (P := P') (π := π') (Ici_mem_atTop 0)
          tendsto_abs_atTop_atTop hq hw.conn hw.right).comp hutop)).add_const L
    refine (tendsto_iff_of_dist ?_).1 hwlim
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hJ0
    filter_upwards [hJQ] with n hn
    rw [Real.dist_eq, abs_sub_comm]
    exact hn.2.2.1.le

/-- **The segments before and after a bubble limit.**  Solutions with drop at most `E` from the
class of `a` to that of `b` converge outside `[-R, R]` to a solution from `p` to `q` losing `L`.
Along a subsequence there are settled segments before and after, which reach inwards less far than
`G` and outwards further than `G'`, with converging drops that add up with the middle to at most
`E`. -/
theorem exists_continuation_segments {R₀ : ℝ} {A : ℕ → ℝ → Form M} {α β : ℕ → Form M}
    (hA : ∀ n, IsEndedSolution P π P' π' R₀ (α n) (β n) (A n)) (hα : ∀ n, IsConnection (α n))
    (hβ : ∀ n, IsConnection (β n)) {a b : Form M} (ha : IsConnection a) (hb : IsConnection b)
    (hαa : ∀ n, GaugeSpace.point (e := e) (α n) (hα n) = GaugeSpace.point a ha)
    (hβb : ∀ n, GaugeSpace.point (e := e') (β n) (hβ n) = GaugeSpace.point b hb)
    {p q : Form M} (hp : IsConnection p) (hq : IsConnection q) {w : ℝ → Form M}
    (hw : IsEndedSolution P π P' π' R₀ p q w) {R L E : ℝ}
    (hl : IsOuterLimit P π P' π' A (fun n => (hA n).conn) w hw.conn R L)
    (hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n) ≤ E)
    {G : ℕ → ℝ} (hG : Tendsto G atTop atTop) (G' : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (c u d : ℕ → ℝ) (x y : ℝ), StrictMono φ ∧
      (∀ k, c k ≤ -u k ∧ R₀ < u k ∧ u k ≤ d k) ∧
      IsSettled P π (fun k => A (φ k)) (fun _ => (hA _).conn) c (GaugeSpace.point a ha) ∧
      IsSettled P π (fun k => A (φ k)) (fun _ => (hA _).conn) (fun k => -u k)
        (GaugeSpace.point p hp) ∧
      IsSettled P' π' (fun k => A (φ k)) (fun _ => (hA _).conn) u (GaugeSpace.point q hq) ∧
      IsSettled P' π' (fun k => A (φ k)) (fun _ => (hA _).conn) d (GaugeSpace.point b hb) ∧
      Tendsto (fun k => perturbedChernSimons P π (A (φ k) (c k)) -
        perturbedChernSimons P π (A (φ k) (-u k))) atTop (𝓝 x) ∧
      Tendsto (fun k => perturbedChernSimons P' π' (A (φ k) (u k)) -
        perturbedChernSimons P' π' (A (φ k) (d k))) atTop (𝓝 y) ∧
      (∀ R' : ℝ, ∀ᶠ k in atTop,
        c k + R' ≤ -G' (φ k) ∧ u k + R' ≤ G (φ k) ∧ G' (φ k) + R' ≤ d k) ∧
      x + (perturbedChernSimons P π p - perturbedChernSimons P' π' q + L) + y ≤ E := by
  set CS := perturbedChernSimons P π
  set CS' := perturbedChernSimons P' π'
  obtain ⟨u, hu, huG, hsp, hsq, hmid⟩ :=
    exists_inner_settled (fun n => (hA n).conn) hp hq hw hl hG
  obtain ⟨c, hcG, hsa, hca⟩ := exists_settled_atBot (fun n => (hA n).conn) hα ha hαa
    (fun n => (hA n).left) (fun n => (eventually_lt_atBot _).mono (hA n).flow_left)
    fun n => max (G' n) (u n)
  obtain ⟨d, hdG, hsb, hdb⟩ := exists_settled_atTop (fun n => (hA n).conn) hβ hb hβb
    (fun n => (hA n).right) (fun n => (eventually_gt_atTop _).mono (hA n).flow_right)
    fun n => max (G' n) (u n)
  have hcu : ∀ n, c n ≤ -u n := fun n => by
    linarith [hcG n, le_max_right (G' n) (u n), n.cast_nonneg (α := ℝ)]
  have hdu : ∀ n, u n ≤ d n := fun n => by
    linarith [hdG n, le_max_right (G' n) (u n), n.cast_nonneg (α := ℝ)]
  set x : ℕ → ℝ := fun n => CS (A n (c n)) - CS (A n (-u n))
  set y : ℕ → ℝ := fun n => CS' (A n (u n)) - CS' (A n (d n))
  have hx : ∀ n, 0 ≤ x n := fun n => sub_nonneg.2
    ((isSegmentSeq_of_solution (fun n => (hA n).smooth) (fun n => (hA n).conn) hcu fun m t ht =>
      (hA m).flow_left t (by linarith [ht.2, hu m])).antitone n
        (left_mem_Icc.2 (hcu n)) (right_mem_Icc.2 (hcu n)) (hcu n))
  have hy : ∀ n, 0 ≤ y n := fun n => sub_nonneg.2
    ((isSegmentSeq_of_solution (fun n => (hA n).smooth) (fun n => (hA n).conn) hdu fun m t ht =>
      (hA m).flow_right t (by linarith [ht.1, hu m])).antitone n
        (left_mem_Icc.2 (hdu n)) (right_mem_Icc.2 (hdu n)) (hdu n))
  set M₀ := CS p - CS' q + L
  set r : ℕ → ℝ := fun n => x n + (CS (A n (-u n)) - CS' (A n (u n))) + y n
  have hr : ∀ n, r n - (CS (A n (c n)) - CS (α n)) + (CS' (A n (d n)) - CS' (β n)) ≤ E :=
      fun n => by
    linarith [hE n]
  have hxB : ∀ᶠ n in atTop,
      (x n, y n) ∈ Icc (0 : ℝ) (E + 3 - M₀) ×ˢ Icc (0 : ℝ) (E + 3 - M₀) := by
    filter_upwards [hmid.eventually (eventually_ge_nhds (sub_one_lt M₀)),
      hca.eventually (eventually_le_nhds one_pos),
      hdb.eventually (eventually_ge_nhds (show (-1 : ℝ) < 0 by norm_num))] with n hn hn' hn''
    exact ⟨⟨hx n, by linarith [hr n, hy n]⟩, hy n, by linarith [hr n, hx n]⟩
  obtain ⟨⟨x₀, y₀⟩, -, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hxB.frequently
  have hx₀ : Tendsto (fun k => x (φ k)) atTop (𝓝 x₀) := (continuous_fst.tendsto _).comp hlim
  have hy₀ : Tendsto (fun k => y (φ k)) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hlim
  have hsum := (((hx₀.add (hmid.comp hφ.tendsto_atTop)).add hy₀).sub
    (hca.comp hφ.tendsto_atTop)).add (hdb.comp hφ.tendsto_atTop)
  simp only [sub_zero, add_zero] at hsum
  refine ⟨φ, fun k => c (φ k), fun k => u (φ k), fun k => d (φ k), x₀, y₀, hφ,
    fun k => ⟨hcu _, hu _, hdu _⟩, hsa.comp hφ, hsp.comp hφ, hsq.comp hφ, hsb.comp hφ, hx₀, hy₀,
    fun R' => ?_, le_of_tendsto hsum (.of_forall fun k => hr (φ k))⟩
  filter_upwards [hφ.tendsto_atTop.eventually (huG R'),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R'] with k hk hk'
  have h : (k : ℝ) ≤ φ k := by exact_mod_cast hφ.id_le k
  exact ⟨by linarith [hcG (φ k), le_max_left (G' (φ k)) (u (φ k))], hk,
    by linarith [hdG (φ k), le_max_left (G' (φ k)) (u (φ k))]⟩

variable {f f' : Form M → ℝ} (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X →
    f (gaugeTransform e g X) = f X)
  (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
  (hpos : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      0 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hpos' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w, IsFlowLine P' π' p q w →
    perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
      0 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))

include hinv hpos in
/-- **A bubble in a segment costs eight.**  If the velocity near times deep inside segments between
settled ends is unbounded, the drop exceeds what the ends need by eight. -/
theorem eight_le_of_segment_bubble [Finite (CriticalClass P π)] {A : ℕ → ℝ → Form M}
    {hA : ∀ n t, IsConnection (A n t)} {a b : ℕ → ℝ} (hseg : IsSegmentSeq P π A hA a b)
    (hlim : HasBubbleLimits P π A hA fun n => Icc (a n) (b n)) {p q : Form M}
    (hp : p ∈ criticalSet P π) (hq : q ∈ criticalSet P π)
    (ha : IsSettled P π A hA a (GaugeSpace.point p hp.1))
    (hb : IsSettled P π A hA b (GaugeSpace.point q hq.1)) {d : ℝ}
    (hd : Tendsto (fun n => perturbedChernSimons P π (A n (a n)) -
      perturbedChernSimons P π (A n (b n))) atTop (𝓝 d))
    {τ : ℕ → ℝ} (hτa : ∀ R, ∀ᶠ n in atTop, a n + R ≤ τ n)
    (hτb : ∀ R, ∀ᶠ n in atTop, τ n + R ≤ b n)
    (hbig : ∀ V : ℝ, ∀ᶠ n in atTop, ∃ i x, V < ‖vectorField P π (A n (τ n)) i x‖) :
    8 ≤ f p - f q + 8 * d := by
  obtain ⟨χ, p', q', w, h, S, ℓ, hχ, hp', hq', hl⟩ := hlim id τ strictMono_id fun R => by
    filter_upwards [hτa R, hτb R] with n h1 h2
    exact Icc_subset_Icc (show a n ≤ τ n - R by linarith) h2
  -- the velocity at the times is unbounded, so a bubble is there
  have h0S : (0 : ℝ) ∈ S := by
    by_contra h0
    obtain ⟨V, -, hV⟩ := exists_norm_vectorField_le h
    obtain ⟨k, hk, i, x, hkx⟩ := ((hl.velocity {0} isCompact_singleton
      (by simpa using h0) 1 one_pos).and (hχ.tendsto_atTop.eventually (hbig (V + 1)))).exists
    have := (abs_le.1 (hk 0 rfl i x)).2
    simp only [id_eq, add_zero] at this
    linarith [hV 0 i x]
  have hsegχ := hseg.comp χ (fun _ => le_rfl) (fun n => hseg.le (χ n)) fun _ => le_rfl
  obtain ⟨θ, r, d₁, d₂, hθ, -, -, hsum, hsp, hsq, hin, ht₁, ht₂⟩ :=
    exists_split (A := fun n => A (χ n)) (fun n => hA (χ n)) h hp'.1 hq'.1
      (s := fun n => τ (χ n)) hl (a := fun n => a (χ n)) (b := fun n => b (χ n))
      hsegχ.antitone (fun R => hχ.tendsto_atTop.eventually (hτa R))
      (fun R => hχ.tendsto_atTop.eventually (hτb R)) (hd.comp hχ.tendsto_atTop)
  have hφ := hχ.comp hθ
  have h₁ := nonneg_of_isSettled hinv hpos
    (hseg.comp (χ ∘ θ) (a' := fun k => a (χ (θ k))) (b' := fun k => τ (χ (θ k)) - r k)
      (fun _ => le_rfl) (fun k => (hin k).1)
      fun k => show τ (χ (θ k)) - r k ≤ b (χ (θ k)) by linarith [(hin k).2.1, (hin k).2.2])
    (hlim.comp hφ fun k => Icc_subset_Icc le_rfl
      (show τ (χ (θ k)) - r k ≤ b (χ (θ k)) by linarith [(hin k).2.1, (hin k).2.2]))
    hp hp' (ha.comp hφ) hsp ht₁
  have h₂ := nonneg_of_isSettled hinv hpos
    (hseg.comp (χ ∘ θ) (a' := fun k => τ (χ (θ k)) + r k) (b' := fun k => b (χ (θ k)))
      (fun k => show a (χ (θ k)) ≤ τ (χ (θ k)) + r k by linarith [(hin k).1, (hin k).2.1])
      (fun k => (hin k).2.2) fun _ => le_rfl)
    (hlim.comp hφ fun k => Icc_subset_Icc
      (show a (χ (θ k)) ≤ τ (χ (θ k)) + r k by linarith [(hin k).1, (hin k).2.1]) le_rfl)
    hq' hq hsq (hb.comp hφ) ht₂
  have h₃ := nonneg_of_isFlowLine hinv hpos h hp' hq'
  have hK : (1 : ℝ) ≤ ∑ i ∈ S, (ℓ i : ℝ) := le_trans (by exact_mod_cast hl.one_le 0 h0S)
    (Finset.single_le_sum (f := fun i => (ℓ i : ℝ)) (fun i _ => Nat.cast_nonneg _) h0S)
  linarith

variable [Finite (CriticalClass P π)] [Finite (CriticalClass P' π')]

include hinv hinv' hpos hpos'

/-- **The index left to a limit outside an interval.**  Paths of index at most `N` between the two
ends converge outside `[-R, R]` to a path `w` from `p` to `q` losing `L`: the index of `w` and eight
times `L` are at most `N`. -/
theorem index_ge_of_outerLimit {R₀ : ℝ} {A : ℕ → ℝ → Form M} {α β : ℕ → Form M}
    (hA : ∀ n, IsEndedSolution P π P' π' R₀ (α n) (β n) (A n))
    (hbefore : HasBubbleLimits P π A (fun n => (hA n).conn) fun _ => Iic (-R₀))
    (hafter : HasBubbleLimits P' π' A (fun n => (hA n).conn) fun _ => Ici R₀)
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {a b : Form M}
    (ha : a ∈ criticalSet P π) (hb : b ∈ criticalSet P' π')
    (hαa : ∀ n, GaugeSpace.point (e := e) (α n) (hα n) = GaugeSpace.point a ha.1)
    (hβb : ∀ n, GaugeSpace.point (e := e') (β n) (hβ n) = GaugeSpace.point b hb.1)
    {p q : Form M} (hp : p ∈ criticalSet P π) (hq : q ∈ criticalSet P' π') {w : ℝ → Form M}
    (hw : IsEndedSolution P π P' π' R₀ p q w) {R L N : ℝ}
    (hl : IsOuterLimit P π P' π' A (fun n => (hA n).conn) w hw.conn R L)
    (hN : ∀ n, f a - f' b +
      8 * (perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n)) ≤ N) :
    f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) + 8 * L ≤ N := by
  obtain ⟨φ, c, u, d, x, y, hφ, hin, h1, h2, h3, h4, hx, hy, -, hsum⟩ :=
    exists_continuation_segments hA hα hβ ha.1 hb.1 hαa hβb hp.1 hq.1 hw hl
      (E := (N - f a + f' b) / 8) (fun n => by linarith [hN n]) tendsto_natCast_atTop_atTop (↑·)
  have hl := nonneg_of_isSettled hinv hpos
    (isSegmentSeq_of_solution (A := fun k => A (φ k)) (fun k => (hA _).smooth)
      (fun k => (hA _).conn) (fun k => (hin k).1) fun k t ht => (hA _).flow_left t
        (by linarith [ht.2, (hin k).2.1]))
    (hbefore.comp hφ fun k t ht => show t ≤ -R₀ by linarith [ht.2, (hin k).2.1]) ha hp h1 h2 hx
  have hr := nonneg_of_isSettled hinv' hpos'
    (isSegmentSeq_of_solution (A := fun k => A (φ k)) (fun k => (hA _).smooth)
      (fun k => (hA _).conn) (fun k => (hin k).2.2) fun k t ht => (hA _).flow_right t
        (by linarith [ht.1, (hin k).2.1]))
    (hafter.comp hφ fun k t ht => show R₀ ≤ t by linarith [ht.1, (hin k).2.1]) hq hb h3 h4 hy
  linarith

/-- **No bubbles where they cost too much.**  Paths of index at most `N` whose subsequences have
limits outside an interval of index at least `m > N - 8`, with bounded velocity on every window
where less than one is lost, have bounded velocity: a bubble far out would cost eight. -/
theorem exists_bound_velocity_of_outerLimits {R₀ : ℝ} {A : ℕ → ℝ → Form M} {α β : ℕ → Form M}
    (hA : ∀ n, IsEndedSolution P π P' π' R₀ (α n) (β n) (A n))
    (hbefore : HasBubbleLimits P π A (fun n => (hA n).conn) fun _ => Iic (-R₀))
    (hafter : HasBubbleLimits P' π' A (fun n => (hA n).conn) fun _ => Ici R₀)
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {a b : Form M}
    (ha : a ∈ criticalSet P π) (hb : b ∈ criticalSet P' π')
    (hαa : ∀ n, GaugeSpace.point (e := e) (α n) (hα n) = GaugeSpace.point a ha.1)
    (hβb : ∀ n, GaugeSpace.point (e := e') (β n) (hβ n) = GaugeSpace.point b hb.1)
    {N m : ℝ} (hN : ∀ n, f a - f' b +
      8 * (perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n)) ≤ N)
    (hNm : N < m + 8) (v : ℕ → ℝ → Form M)
    (hleft : ∀ n, ∀ t < -R₀, v n t = vectorField P π (A n t))
    (hright : ∀ n, ∀ t > R₀, v n t = vectorField P' π' (A n t))
    (hmid : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M)
      (hw : IsEndedSolution P π P' π' R₀ p q w) (R L : ℝ), StrictMono χ ∧ 0 ≤ L ∧
      p ∈ criticalSet P π ∧ q ∈ criticalSet P' π' ∧
      m ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) ∧
      IsOuterLimit P π P' π' (fun k => A (φ (χ k))) (fun _ => (hA _).conn) w hw.conn R L ∧
      (L < 1 → ∀ T : ℝ, ∃ V, ∀ᶠ k in atTop, ∀ t ∈ Icc (-T) T, ∀ i x,
        ‖v (φ (χ k)) t i x‖ ≤ V)) :
    ∃ V : ℝ, ∀ᶠ n in atTop, ∀ t i x, ‖v n t i x‖ ≤ V := by
  by_contra hne
  push Not at hne
  obtain ⟨φ, hφ, hφv⟩ := extraction_forall_of_frequently fun k : ℕ => hne k
  choose s i x hs using hφv
  obtain ⟨χ, p, q, w, hw, R, L, hχ, hL, hp, hq, hpq, hl, hwin⟩ := hmid φ hφ
  have hidx := index_ge_of_outerLimit hinv hinv' hpos hpos' (A := fun k => A (φ (χ k)))
    (fun k => hA _) (hbefore.comp (hφ.comp hχ) fun _ => subset_rfl)
    (hafter.comp (hφ.comp hχ) fun _ => subset_rfl) (fun k => hα _) (fun k => hβ _) ha hb
    (fun k => hαa _) (fun k => hβb _) hp hq hw hl fun k => hN _
  set σ := fun k => s (χ k)
  have hσ : ∀ k : ℕ, (k : ℝ) < ‖v (φ (χ k)) (σ k) (i (χ k)) (x (χ k))‖ := fun k =>
    lt_of_le_of_lt (by exact_mod_cast hχ.id_le k) (hs (χ k))
  -- so the times escape
  have hG : Tendsto (fun k => |σ k|) atTop atTop := tendsto_atTop.2 fun C => by
    obtain ⟨V, hV⟩ := hwin (by linarith) C
    filter_upwards [hV, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop V] with k hk hk'
    by_contra h
    exact ((hk _ (abs_le.1 (not_le.1 h).le) _ _).trans hk').not_gt (hσ k)
  obtain ⟨θ, c, u, d, x₀, y₀, hθ, hin, h1, h2, h3, h4, hx, hy, hmargin, hsum⟩ :=
    exists_continuation_segments (A := fun k => A (φ (χ k))) (fun k => hA _) (fun k => hα _)
      (fun k => hβ _) ha.1 hb.1 (fun k => hαa _) (fun k => hβb _) hp.1 hq.1 hw hl
      (E := (N - f a + f' b) / 8) (fun k => by linarith [hN (φ (χ k))]) hG (fun k => |σ k|)
  have hψ := hφ.comp (hχ.comp hθ)
  have hsegl := isSegmentSeq_of_solution (P := P) (π := π) (A := fun k => A (φ (χ (θ k))))
    (fun k => (hA _).smooth) (fun k => (hA _).conn) (fun k => (hin k).1) fun k t ht =>
      (hA _).flow_left t (by linarith [ht.2, (hin k).2.1])
  have hsegr := isSegmentSeq_of_solution (P := P') (π := π') (A := fun k => A (φ (χ (θ k))))
    (fun k => (hA _).smooth) (fun k => (hA _).conn) (fun k => (hin k).2.2) fun k t ht =>
      (hA _).flow_right t (by linarith [ht.1, (hin k).2.1])
  have hlimr : HasBubbleLimits P' π' (fun k => A (φ (χ (θ k)))) (fun k => (hA _).conn)
      fun k => Icc (u k) (d k) :=
    hafter.comp hψ fun k t ht => show R₀ ≤ t by linarith [ht.1, (hin k).2.1]
  have hliml : HasBubbleLimits P π (fun k => A (φ (χ (θ k)))) (fun k => (hA _).conn)
      fun k => Icc (c k) (-u k) :=
    hbefore.comp hψ fun k t ht => show t ≤ -R₀ by linarith [ht.2, (hin k).2.1]
  have hl₁ := nonneg_of_isSettled hinv hpos hsegl hliml ha hp h1 h2 hx
  have hr₁ := nonneg_of_isSettled hinv' hpos' hsegr hlimr hq hb h3 h4 hy
  have hbig : ∀ V : ℝ, ∀ᶠ k in atTop,
      V < ‖v (φ (χ (θ k))) (σ (θ k)) (i (χ (θ k))) (x (χ (θ k)))‖ := fun V =>
    (hθ.tendsto_atTop.eventually
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop V)).mono fun k hk =>
        hk.trans_lt (hσ (θ k))
  have hfar : ∀ᶠ k in atTop, max R₀ 0 < |σ (θ k)| :=
    (hG.comp hθ.tendsto_atTop).eventually (eventually_gt_atTop _)
  by_cases hneg : ∃ᶠ k in atTop, σ (θ k) < 0
  · obtain ⟨η, hη, hηs⟩ := extraction_of_frequently_atTop (hneg.and_eventually hfar)
    have := eight_le_of_segment_bubble hinv hpos
      (hsegl.comp η (fun _ => le_rfl) (fun k => hsegl.le (η k)) fun _ => le_rfl)
      (hliml.comp hη fun _ => subset_rfl) ha hp (h1.comp hη) (h2.comp hη)
      (hx.comp hη.tendsto_atTop) (τ := fun k => σ (θ (η k)))
      (fun R' => (hη.tendsto_atTop.eventually (hmargin R')).mono fun k hk => by
        linarith [hk.1, abs_of_neg (hηs k).1])
      (fun R' => (hη.tendsto_atTop.eventually (hmargin R')).mono fun k hk => by
        linarith [hk.2.1, abs_of_neg (hηs k).1])
      (fun V => (hη.tendsto_atTop.eventually (hbig V)).mono fun k hk =>
        ⟨i (χ (θ (η k))), x (χ (θ (η k))), by
          rwa [← hleft _ _ (show σ (θ (η k)) < -R₀ by
            linarith [(hηs k).2, le_max_left R₀ 0, abs_of_neg (hηs k).1])]⟩)
    linarith
  · obtain ⟨η, hη, hηs⟩ :=
      extraction_of_frequently_atTop ((not_frequently.1 hneg).and hfar).frequently
    have := eight_le_of_segment_bubble hinv' hpos'
      (hsegr.comp η (fun _ => le_rfl) (fun k => hsegr.le (η k)) fun _ => le_rfl)
      (hlimr.comp hη fun _ => subset_rfl) hq hb (h3.comp hη) (h4.comp hη)
      (hy.comp hη.tendsto_atTop) (τ := fun k => σ (θ (η k)))
      (fun R' => (hη.tendsto_atTop.eventually (hmargin R')).mono fun k hk => by
        linarith [hk.2.1, abs_of_nonneg (not_lt.1 (hηs k).1)])
      (fun R' => (hη.tendsto_atTop.eventually (hmargin R')).mono fun k hk => by
        linarith [hk.2.2, abs_of_nonneg (not_lt.1 (hηs k).1)])
      (fun V => (hη.tendsto_atTop.eventually (hbig V)).mono fun k hk =>
        ⟨i (χ (θ (η k))), x (χ (θ (η k))), by
          rwa [← hright _ _ (show R₀ < σ (θ (η k)) by
            linarith [(hηs k).2, le_max_left R₀ 0, abs_of_nonneg (not_lt.1 (hηs k).1)])]⟩)
    linarith

/-- **The index left to a bubble limit**, for solutions of interpolating data. -/
theorem index_ge_of_bubbleLimit {A : ℕ → ℝ → Form M} {α β : ℕ → Form M}
    (hA : ∀ n, H.IsFlowLine (α n) (β n) (A n))
    (hbefore : HasBubbleLimits P π A (fun n => (hA n).1) fun _ => Iic 0)
    (hafter : HasBubbleLimits P' π' A (fun n => (hA n).1) fun _ => Ici 1)
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {a b : Form M}
    (ha : a ∈ criticalSet P π) (hb : b ∈ criticalSet P' π')
    (hαa : ∀ n, GaugeSpace.point (e := e) (α n) (hα n) = GaugeSpace.point a ha.1)
    (hβb : ∀ n, GaugeSpace.point (e := e') (β n) (hβ n) = GaugeSpace.point b hb.1)
    {p q : Form M} (hp : p ∈ criticalSet P π) (hq : q ∈ criticalSet P' π') {w : ℝ → Form M}
    (hw : H.IsFlowLine p q w) {R L N : ℝ}
    (hl : IsOuterLimit P π P' π' A (fun n => (hA n).1) w hw.1 R L)
    (hN : ∀ n, f a - f' b +
      8 * (perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n)) ≤ N) :
    f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) + 8 * L ≤ N :=
  index_ge_of_outerLimit hinv hinv' hpos hpos'
    (fun n => isEndedSolution_of_isFlowLine H (hA n) (hβ n))
    (hbefore.comp strictMono_id fun _ => Iic_subset_Iic.2 (by norm_num)) hafter hα hβ ha hb hαa hβb
    hp hq (isEndedSolution_of_isFlowLine H hw hq.1) hl hN

/-- **Below the index eight no bubbles form**: the velocity of solutions of index less than eight
is eventually bounded, if their subsequences have bubble limits and those limits have index at
least zero. -/
theorem exists_bound_continuation_velocity {A : ℕ → ℝ → Form M} {α β : ℕ → Form M}
    (hA : ∀ n, H.IsFlowLine (α n) (β n) (A n))
    (hbefore : HasBubbleLimits P π A (fun n => (hA n).1) fun _ => Iic 0)
    (hafter : HasBubbleLimits P' π' A (fun n => (hA n).1) fun _ => Ici 1)
    (hzero : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M)
      (h : H.IsFlowLine p q w) (S : Finset ℝ) (ℓ : ℝ → ℕ), StrictMono χ ∧
      p ∈ criticalSet P π ∧ q ∈ criticalSet P' π' ∧
      IsContinuationBubbleLimit H (fun k => A (φ (χ k))) (fun _ => (hA _).1) w h.1 S ℓ)
    (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
      0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {a b : Form M}
    (ha : a ∈ criticalSet P π) (hb : b ∈ criticalSet P' π')
    (hαa : ∀ n, GaugeSpace.point (e := e) (α n) (hα n) = GaugeSpace.point a ha.1)
    (hβb : ∀ n, GaugeSpace.point (e := e') (β n) (hβ n) = GaugeSpace.point b hb.1)
    {N : ℝ} (hN : ∀ n, f a - f' b +
      8 * (perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n)) ≤ N) (hN8 : N < 8) :
    ∃ V : ℝ, ∀ᶠ n in atTop, ∀ t i x,
      ‖(starCurvature (H.frame t) (A n t) + H.gradient t (A n t)) i x‖ ≤ V := by
  obtain ⟨hout, hout'⟩ : (∀ n, ∀ t < -1, starCurvature (H.frame t) (A n t) +
      H.gradient t (A n t) = vectorField P π (A n t)) ∧ ∀ n, ∀ t > 1,
      starCurvature (H.frame t) (A n t) + H.gradient t (A n t) = vectorField P' π' (A n t) :=
    ⟨fun n t ht => by
      rw [← flowField_of_neg H (show t < 0 by linarith), frameVelocity_eq_zero_of_notMem H
        (fun h => by linarith [h.1]), matForm_zero, zero_add],
    fun n t ht => by
      rw [← flowField_of_one_lt H ht, frameVelocity_eq_zero_of_notMem H (fun h => ht.not_ge h.2),
        matForm_zero, zero_add]⟩
  refine exists_bound_velocity_of_outerLimits hinv hinv' hpos hpos'
    (fun n => isEndedSolution_of_isFlowLine H (hA n) (hβ n))
    (hbefore.comp strictMono_id fun _ => Iic_subset_Iic.2 (by norm_num)) hafter hα hβ ha hb hαa
    hβb hN (m := 0) (by linarith) (fun n t => starCurvature (H.frame t) (A n t) +
      H.gradient t (A n t)) hout hout' fun φ hφ => ?_
  obtain ⟨χ, p, q, w, hw, S, ℓ, hχ, hp, hq, hl⟩ := hzero φ hφ
  obtain ⟨R, -, hl'⟩ := hl.exists_isOuterLimit
  refine ⟨χ, p, q, w, isEndedSolution_of_isFlowLine H hw hq.1, R, _, hχ,
    Finset.sum_nonneg fun r _ => Nat.cast_nonneg _, hp, hq, hnonneg p hp q hq w hw, hl',
    fun hlt T => ?_⟩
  have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => hlt.not_ge
    (le_trans (by exact_mod_cast hl.one_le r hr)
      (Finset.single_le_sum (f := fun r => (ℓ r : ℝ)) (fun r _ => Nat.cast_nonneg _) hr))
  exact hl.velocity (Icc (-T) T) isCompact_Icc (by simp [hS])

end FarTopology.InstantonClosed

end
