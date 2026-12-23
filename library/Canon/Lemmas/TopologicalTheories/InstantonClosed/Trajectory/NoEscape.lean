/-
Nothing escapes to the ends when no index is left for it.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBubbleIndex

/-!
# No energy escapes to the ends

When moving trajectories have index at least one, segments of trajectories between settled times
have index at least a fixed multiple of their drop.  Let solutions of the equations of two ends
outside an interval have index at most a number and converge there to solutions whose index is at
least that number.
Then the drops far out tend to zero, so far out the velocity is uniformly small.

## Main results

* `FarTopology.InstantonClosed.eventually_velocity_le_of_drop_zero`: the velocity deep inside
  segments without drop.
* `FarTopology.InstantonClosed.exists_pos_mul_le_of_isSettled`: the index of a segment pays for its
  drop.
* `FarTopology.InstantonClosed.exists_radius_velocity_le`: no escape.
* `FarTopology.InstantonClosed.exists_radius_velocity_le_of_homotopy`: no escape for solutions of
  interpolating data.
-/

open Set Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **Deep inside segments without drop the velocity tends to zero.** -/
theorem eventually_velocity_le_of_drop_zero {A : ℕ → ℝ → Form M}
    {hA : ∀ n t, IsConnection (A n t)} {a b : ℕ → ℝ} (hseg : IsSegmentSeq P π A hA a b)
    (hlim : HasBubbleLimits P π A hA fun n => Icc (a n) (b n))
    (hd : Tendsto (fun n => perturbedChernSimons P π (A n (a n)) -
      perturbedChernSimons P π (A n (b n))) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτa : ∀ R, ∀ᶠ n in atTop, a n + R ≤ τ n)
    (hτb : ∀ R, ∀ᶠ n in atTop, τ n + R ≤ b n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i x, ‖vectorField P π (A n (τ n)) i x‖ ≤ ε := by
  by_contra hne
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hne)
  have hin : ∀ R, ∀ᶠ k in atTop, Icc (τ (φ k) - R) (τ (φ k) + R) ⊆ Icc (a (φ k)) (b (φ k)) :=
    fun R => (hφ.tendsto_atTop.eventually ((hτa R).and (hτb R))).mono fun k hk =>
      Icc_subset_Icc (by linarith [hk.1]) hk.2
  obtain ⟨χ, p, q, w, h, S, ℓ, hχ, hp, hq, hl⟩ := hlim φ (fun k => τ (φ k)) hφ hin
  obtain ⟨hS, hw⟩ := hl.eq_left_of_drop_zero h hp.1 hq.1 (hd.comp (hφ.comp hχ).tendsto_atTop)
    fun R hR => (hχ.tendsto_atTop.eventually (hin R)).mono fun k hk => by
      obtain ⟨h1, h2⟩ := (Icc_subset_Icc_iff (by linarith)).1 hk
      have h4 := hseg.antitone (φ (χ k)) (left_mem_Icc.2 (hseg.le _))
        (hk (left_mem_Icc.2 (by linarith))) h1
      have h5 := hseg.antitone (φ (χ k)) (hk (right_mem_Icc.2 (by linarith)))
        (right_mem_Icc.2 (hseg.le _)) h2
      simp only [Function.comp_apply, sub_eq_add_neg] at h4 h5 ⊢
      linarith
  obtain ⟨k, hk⟩ := (hl.velocity {0} isCompact_singleton (by simp [hS]) ε hε).exists
  refine hbad (χ k) fun i x => ?_
  have h0 := hk 0 rfl i x
  rw [hw 0, hp.2] at h0
  simpa using h0

variable {f f' : Form M → ℝ} (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X →
    f (gaugeTransform e g X) = f X)
  (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hone' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w, IsFlowLine P' π' p q w →
    perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
      1 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))

include hinv hone in
/-- **The index of a segment pays for its drop.**  When moving trajectories have index at least
one, that of a segment between settled times is at least a fixed multiple of the drop. -/
theorem exists_pos_mul_le_of_isSettled [Finite (CriticalClass P π)] : ∃ c > 0,
    ∀ {A : ℕ → ℝ → Form M} {hA : ∀ n t, IsConnection (A n t)} {a b : ℕ → ℝ},
      IsSegmentSeq P π A hA a b → HasBubbleLimits P π A hA (fun n => Icc (a n) (b n)) →
      ∀ {p q : Form M} (hp : p ∈ criticalSet P π) (hq : q ∈ criticalSet P π),
      IsSettled P π A hA a (GaugeSpace.point p hp.1) →
      IsSettled P π A hA b (GaugeSpace.point q hq.1) → ∀ {d : ℝ},
      Tendsto (fun n => perturbedChernSimons P π (A n (a n)) -
        perturbedChernSimons P π (A n (b n))) atTop (𝓝 d) →
        c * d ≤ f p - f q + 8 * d := by
  obtain ⟨B, hB⟩ := exists_abs_le_of_invariant (P := P) (π := π) hinv
  set c : ℝ := min 1 (1 / (|B| + 1))
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcB : c * (|B| + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hpos : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
      0 ≤ 8 / (8 - c) * f p - 8 / (8 - c) * f q +
        8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) := by
    intro p hp q hq w hw hlt
    set D := perturbedChernSimons P π p - perturbedChernSimons P π q
    have h1 := hone p hp q hq w hw hlt
    have h2 : 0 ≤ f p - f q + (8 - c) * D := by
      rcases le_total (c * D) 1 with hD | hD
      · linarith
      have h3 : |B| + 1 ≤ D := le_of_mul_le_mul_left (hcB.trans hD) hc
      have h4 := abs_le.1 (hB p hp)
      have h5 := abs_le.1 (hB q hq)
      nlinarith [le_abs_self B, abs_nonneg B]
    rw [show 8 / (8 - c) * f p - 8 / (8 - c) * f q + 8 * D =
      8 / (8 - c) * (f p - f q + (8 - c) * D) by field_simp [show 8 - c ≠ 0 by linarith]]
    exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) h2
  refine ⟨c, hc, fun {A hA a b} hseg hlim {p q} hp hq ha hb {d} hd => ?_⟩
  have h := nonneg_of_isSettled (f := fun X => 8 / (8 - c) * f X)
    (fun g hg X hX => by rw [hinv g hg X hX]) hpos hseg hlim hp hq ha hb hd
  have h' : 0 ≤ (8 - c) / 8 * (8 / (8 - c) * f p - 8 / (8 - c) * f q + 8 * d) :=
    mul_nonneg (by linarith) h
  rw [show (8 - c) / 8 * (8 / (8 - c) * f p - 8 / (8 - c) * f q + 8 * d) =
    f p - f q + (8 - c) * d by field_simp [show 8 - c ≠ 0 by linarith]] at h'
  linarith

variable [Finite (CriticalClass P π)] [Finite (CriticalClass P' π')]

include hinv hinv' hone hone'

/-- **Nothing escapes without index to spare.**  If every subsequence of paths of index at most
`N` with autonomous ends has a further one which converges outside an interval to such a path of
index at least `N`, the velocity is uniformly small outside large intervals. -/
theorem exists_radius_velocity_le {R₀ N : ℝ} {A : ℕ → ℝ → Form M} {α β : ℕ → Form M}
    (hA : ∀ n, IsEndedSolution P π P' π' R₀ (α n) (β n) (A n))
    (hbefore : HasBubbleLimits P π A (fun n => (hA n).conn) fun _ => Iic (-R₀))
    (hafter : HasBubbleLimits P' π' A (fun n => (hA n).conn) fun _ => Ici R₀)
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {a b : Form M}
    (ha : a ∈ criticalSet P π) (hb : b ∈ criticalSet P' π')
    (hαa : ∀ n, GaugeSpace.point (e := e) (α n) (hα n) = GaugeSpace.point a ha.1)
    (hβb : ∀ n, GaugeSpace.point (e := e') (β n) (hβ n) = GaugeSpace.point b hb.1)
    (hN : ∀ n, f a - f' b +
      8 * (perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n)) ≤ N)
    (hmid : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M)
      (hw : IsEndedSolution P π P' π' R₀ p q w) (R L : ℝ), StrictMono χ ∧ 0 ≤ L ∧
      p ∈ criticalSet P π ∧ q ∈ criticalSet P' π' ∧
      N ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) ∧
      IsOuterLimit P π P' π' (fun k => A (φ (χ k))) (fun _ => (hA _).conn) w hw.conn R L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ᶠ n in atTop, (∀ t ≤ -T, ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ε) ∧
      ∀ t ≥ T, ∀ i x, ‖vectorField P' π' (A n t) i x‖ ≤ ε := by
  by_contra hne
  push Not at hne
  obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently fun k : ℕ => hne k
  -- bad times far out
  have hbad' : ∀ k : ℕ, ∃ s : ℝ, (k : ℝ) ≤ |s| ∧
      ((s ≤ 0 ∧ ∃ i x, ε < ‖vectorField P π (A (φ k) s) i x‖) ∨
        (0 ≤ s ∧ ∃ i x, ε < ‖vectorField P' π' (A (φ k) s) i x‖)) := fun k => by
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    by_cases h : ∀ t ≤ -(k : ℝ), ∀ i x, ‖vectorField P π (A (φ k) t) i x‖ ≤ ε
    · obtain ⟨t, ht, i, x, htx⟩ := hbad k h
      exact ⟨t, ht.trans (le_abs_self t), Or.inr ⟨hk0.trans ht, i, x, htx⟩⟩
    · push Not at h
      obtain ⟨t, ht, i, x, htx⟩ := h
      exact ⟨t, (le_neg.1 ht).trans (neg_le_abs t), Or.inl ⟨by linarith, i, x, htx⟩⟩
  choose s hs hs' using hbad'
  obtain ⟨χ, p, q, w, hw, R, L, hχ, hL, hp, hq, hpq, hl⟩ := hmid φ hφ
  have hG : Tendsto (fun k => |s (χ k)|) atTop atTop :=
    (tendsto_atTop_mono hs tendsto_natCast_atTop_atTop).comp hχ.tendsto_atTop
  obtain ⟨θ, c, u, d, x, y, hθ, hin, h1, h2, h3, h4, hx, hy, hmargin, hsum⟩ :=
    exists_continuation_segments (A := fun k => A (φ (χ k))) (fun k => hA _) (fun k => hα _)
      (fun k => hβ _) ha.1 hb.1 (fun k => hαa _) (fun k => hβb _) hp.1 hq.1 hw hl
      (E := (N + f' b - f a) / 8) (fun k => by linarith [hN (φ (χ k))]) hG (fun k => |s (χ k)|)
  have hψ := hφ.comp (hχ.comp hθ)
  have hsegl := isSegmentSeq_of_solution (P := P) (π := π) (A := fun k => A (φ (χ (θ k))))
    (fun k => (hA _).smooth) (fun k => (hA _).conn) (fun k => (hin k).1) fun k t ht =>
      (hA _).flow_left t (by linarith [ht.2, (hin k).2.1])
  have hsegr := isSegmentSeq_of_solution (P := P') (π := π') (A := fun k => A (φ (χ (θ k))))
    (fun k => (hA _).smooth) (fun k => (hA _).conn) (fun k => (hin k).2.2) fun k t ht =>
      (hA _).flow_right t (by linarith [ht.1, (hin k).2.1])
  have hliml : HasBubbleLimits P π (fun k => A (φ (χ (θ k)))) (fun k => (hA _).conn)
      fun k => Icc (c k) (-u k) :=
    hbefore.comp hψ fun k t ht => show t ≤ -R₀ by linarith [ht.2, (hin k).2.1]
  have hlimr : HasBubbleLimits P' π' (fun k => A (φ (χ (θ k)))) (fun k => (hA _).conn)
      fun k => Icc (u k) (d k) :=
    hafter.comp hψ fun k t ht => show R₀ ≤ t by linarith [ht.1, (hin k).2.1]
  -- the index leaves no drop to the segments
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_pos_mul_le_of_isSettled hinv hone
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_pos_mul_le_of_isSettled hinv' hone'
  have hl₁ := hc₁' hsegl hliml ha hp h1 h2 hx
  have hr₁ := hc₂' hsegr hlimr hq hb h3 h4 hy
  have hx0 : 0 ≤ x := ge_of_tendsto hx (.of_forall fun k => sub_nonneg.2
    (hsegl.antitone k (left_mem_Icc.2 (hin k).1) (right_mem_Icc.2 (hin k).1) (hin k).1))
  have hy0 : 0 ≤ y := ge_of_tendsto hy (.of_forall fun k => sub_nonneg.2
    (hsegr.antitone k (left_mem_Icc.2 (hin k).2.2) (right_mem_Icc.2 (hin k).2.2) (hin k).2.2))
  obtain rfl : x = 0 := by nlinarith [mul_nonneg hc₂.le hy0]
  obtain rfl : y = 0 := by nlinarith
  -- so the velocity at the bad times is small
  by_cases hneg : ∃ᶠ k in atTop,
      s (χ (θ k)) ≤ 0 ∧ ∃ i x, ε < ‖vectorField P π (A (φ (χ (θ k))) (s (χ (θ k)))) i x‖
  · obtain ⟨η, hη, hηs⟩ := extraction_of_frequently_atTop hneg
    obtain ⟨k, hk⟩ := (eventually_velocity_le_of_drop_zero
      (hsegl.comp η (fun _ => le_rfl) (fun k => hsegl.le (η k)) fun _ => le_rfl)
      (hliml.comp hη fun _ => subset_rfl) (hx.comp hη.tendsto_atTop)
      (τ := fun k => s (χ (θ (η k))))
      (fun R' => (hη.tendsto_atTop.eventually (hmargin R')).mono fun k hk => by
        have := hk.1
        rw [abs_of_nonpos (hηs k).1] at this
        linarith)
      (fun R' => (hη.tendsto_atTop.eventually (hmargin R')).mono fun k hk => by
        have := hk.2.1
        rw [abs_of_nonpos (hηs k).1] at this
        linarith) hε).exists
    obtain ⟨i, z, hiz⟩ := (hηs k).2
    exact (hk i z).not_gt hiz
  · rw [not_frequently] at hneg
    obtain ⟨η, hη, hηs⟩ := extraction_of_frequently_atTop
      (hneg.mono fun k hk => (hs' (χ (θ k))).resolve_left hk).frequently
    obtain ⟨k, hk⟩ := (eventually_velocity_le_of_drop_zero
      (hsegr.comp η (fun _ => le_rfl) (fun k => hsegr.le (η k)) fun _ => le_rfl)
      (hlimr.comp hη fun _ => subset_rfl) (hy.comp hη.tendsto_atTop)
      (τ := fun k => s (χ (θ (η k))))
      (fun R' => (hη.tendsto_atTop.eventually (hmargin R')).mono fun k hk => by
        have := hk.2.1
        rw [abs_of_nonneg (hηs k).1] at this
        linarith)
      (fun R' => (hη.tendsto_atTop.eventually (hmargin R')).mono fun k hk => by
        have := hk.2.2
        rw [abs_of_nonneg (hηs k).1] at this
        linarith) hε).exists
    obtain ⟨i, z, hiz⟩ := (hηs k).2
    exact (hk i z).not_gt hiz

/-- **Nothing escapes from solutions of interpolating data of index zero**, when their subsequences
have limits with bubbles and these limits have index at least zero. -/
theorem exists_radius_velocity_le_of_homotopy (H : Homotopy P π P' π') {A : ℕ → ℝ → Form M}
    {α β : ℕ → Form M} (hA : ∀ n, H.IsFlowLine (α n) (β n) (A n))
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
    (hN : ∀ n, f a - f' b +
      8 * (perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n)) ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ᶠ n in atTop, (∀ t ≤ -T, ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ε) ∧
      ∀ t ≥ T, ∀ i x, ‖vectorField P' π' (A n t) i x‖ ≤ ε := by
  refine exists_radius_velocity_le hinv hinv' hone hone'
    (fun n => isEndedSolution_of_isFlowLine H (hA n) (hβ n))
    (hbefore.comp strictMono_id fun _ => Iic_subset_Iic.2 (by norm_num)) hafter hα hβ ha hb
    hαa hβb hN (fun φ hφ => ?_) hε
  obtain ⟨χ, p, q, w, hw, S, ℓ, hχ, hp, hq, hl⟩ := hzero φ hφ
  obtain ⟨R, -, hl'⟩ := hl.exists_isOuterLimit
  exact ⟨χ, p, q, w, isEndedSolution_of_isFlowLine H hw hq.1, R, _, hχ,
    Finset.sum_nonneg fun r _ => Nat.cast_nonneg _, hp, hq, hnonneg p hp q hq w hw, hl'⟩

end FarTopology.InstantonClosed

end
