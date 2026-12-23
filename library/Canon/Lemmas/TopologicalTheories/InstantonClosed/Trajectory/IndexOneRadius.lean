/-
Trajectories of index one do not break.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.NoEscape
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation

/-!
# Trajectories of index one do not break

Let moving trajectories have index at least one and let trajectories of index at most one be
translated so that at the time zero they have lost a fixed amount, less than the least positive
drop.  Their limit at the time zero moves, so it takes all of the index, and for index reasons
nothing is left far out: the velocity is uniformly small outside large intervals.

## Main results

* `FarTopology.InstantonClosed.exists_time_drop_eq`: the time at which a given amount is lost.
* `FarTopology.InstantonClosed.exists_movingLimit_of_centre`: the limit at the centres moves.
* `FarTopology.InstantonClosed.exists_radius_velocity_le_of_index_one`: no breaking.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

/-- Along a trajectory every amount less than the whole drop is lost at some time. -/
theorem exists_time_drop_eq {α β : Form M} {A : ℝ → Form M} (h : IsFlowLine P π α β A)
    (hα : IsConnection α) (hβ : IsConnection β) {η : ℝ} (hη : 0 < η)
    (hlt : η < perturbedChernSimons P π α - perturbedChernSimons P π β) :
    ∃ c : ℝ, perturbedChernSimons P π α - perturbedChernSimons P π (A c) = η := by
  set CS := perturbedChernSimons P π
  obtain ⟨s, hs⟩ := ((tendsto_perturbedChernSimons_atBot h hα).eventually
    (lt_mem_nhds (show CS α - η < CS α by linarith))).exists
  obtain ⟨t, ht, hst⟩ := (((tendsto_perturbedChernSimons_atTop h hβ).eventually
    (gt_mem_nhds (show CS β < CS α - η by linarith))).and (eventually_ge_atTop s)).exists
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' hst
    (continuous_perturbedChernSimons h).continuousOn ⟨ht.le, hs.le⟩
  exact ⟨c, by simp only [CS] at hc ⊢; linarith⟩

/-- **The limit at the centres moves.**  Translates of bounded velocity, centred where they have
lost an amount below the least positive drop, have along a subsequence a limit which is a moving
trajectory. -/
theorem exists_movingLimit_of_centre {α β : ℕ → Form M} {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsFlowLine P π (α n) (β n) (A n))
    (hlim : HasBubbleLimits P π A (fun n => (hA n).1) fun _ => univ) {V : ℝ} (hV : 0 ≤ V)
    (hAV : ∀ n t i x, ‖vectorField P π (A n t) i x‖ ≤ V) (hα : ∀ n, α n ∈ criticalSet P π)
    {a : Form M} (ha : a ∈ criticalSet P π)
    (hαa : ∀ n, GaugeSpace.point (e := e) (α n) (hα n).1 = GaugeSpace.point a ha.1)
    {η : ℝ} (hη : 0 < η) (hquantum : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
      0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
        2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k)
    (hcentre : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (A n 0) = η)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M) (h : IsFlowLine P π p q w), StrictMono ψ ∧
      p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
      perturbedChernSimons P π q < perturbedChernSimons P π p ∧
      IsOuterLimit P π P π (fun k => A (φ (ψ k))) (fun _ => (hA _).1) w h.1 0 0 := by
  obtain ⟨ψ, p, q, w, h, S, ℓ, hψ, hp, hq, hl⟩ :=
    hlim φ (fun _ => 0) hφ fun _ => .of_forall fun _ => subset_univ _
  simp only [zero_add] at hl
  obtain rfl := eq_empty_of_velocity_le (A := fun k => A (φ (ψ k))) (fun k => hA _) hV
    (fun k => hAV _) (τ := fun _ => 0) h (by simpa only [zero_add] using hl)
  refine ⟨ψ, p, q, w, h, hψ, hp, hq, ?_, fun K _ hK ε' hε' => ?_, fun K _ hK ε' hε' => ?_,
    fun s hs t ht => ?_⟩
  rotate_left 3
  · simpa using hl.drop s t (by linarith) (by simp) (by simp)
  · -- the limit moves
    refine lt_of_le_of_ne (perturbedChernSimons_le_of_isFlowLine h hp.1 hq.1) fun heq => ?_
    have hw := eq_left_of_perturbedChernSimons_eq h hp.1 hq.1 heq.symm 0
    obtain ⟨r, hr, hnear⟩ := exists_radius_perturbedChernSimons_near P π zero_le_one (half_pos hη)
    obtain ⟨k, hkd, hkv⟩ := ((hl.tendsto {0} isCompact_singleton (by simp) r hr).and
      (hl.velocity {0} isCompact_singleton (by simp) 1 one_pos)).exists
    have key : ∀ (X : Form M) (hX : IsConnection X), X = p →
        GaugeSpace.point (e := e) X hX = GaugeSpace.point p hp.1 := by
      rintro X hX rfl
      rfl
    have hd := hkd 0 rfl
    rw [key _ (h.1 0) hw, dist_comm] at hd
    obtain ⟨j, hj⟩ := hnear p (A (φ (ψ k)) 0) hp.1 ((hA _).1 0)
      (norm_vectorField_le_of_mem_criticalSet hp zero_le_one) (fun i x => by
        have h1 := abs_le.1 (hkv 0 rfl i x)
        have h2 : ‖vectorField P π (w 0) i x‖ ≤ 0 := by
          rw [hw]
          exact norm_vectorField_le_of_mem_criticalSet hp le_rfl i x
        linarith [h1.2]) hd
    obtain ⟨i, hi⟩ := exists_int_of_point_eq ha (hα (φ (ψ k))) (hαa (φ (ψ k))).symm
    have hc := hcentre (φ (ψ k))
    rw [abs_le] at hj
    have := hquantum a ha p hp (i - j) (by push_cast; linarith)
    push_cast at this
    linarith
  all_goals
    filter_upwards [hl.tendsto K hK (by simp) ε' hε', hl.velocity K hK (by simp) ε' hε']
      with n h1 h2 t ht
    exact ⟨h1 t ht, fun i x => by linarith [(abs_le.1 (h2 t ht i x)).2]⟩

variable [Finite (CriticalClass P π)] {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))

include hinv hone

/-- **Trajectories of index at most one do not break.**  Between fixed classes, of bounded velocity
and centred where they have lost an amount below the least positive drop, their velocity is
uniformly small outside large intervals. -/
theorem exists_radius_velocity_le_of_index_one {α β : ℕ → Form M} {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsFlowLine P π (α n) (β n) (A n))
    (hlim : HasBubbleLimits P π A (fun n => (hA n).1) fun _ => univ) {V : ℝ} (hV : 0 ≤ V)
    (hAV : ∀ n t i x, ‖vectorField P π (A n t) i x‖ ≤ V) (hα : ∀ n, α n ∈ criticalSet P π)
    (hβ : ∀ n, β n ∈ criticalSet P π) {a b : Form M} (ha : a ∈ criticalSet P π)
    (hb : b ∈ criticalSet P π)
    (hαa : ∀ n, GaugeSpace.point (e := e) (α n) (hα n).1 = GaugeSpace.point a ha.1)
    (hβb : ∀ n, GaugeSpace.point (e := e) (β n) (hβ n).1 = GaugeSpace.point b hb.1)
    (hN : ∀ n, f a - f b +
      8 * (perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n)) ≤ 1)
    {η : ℝ} (hη : 0 < η) (hquantum : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
      0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
        2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k)
    (hcentre : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (A n 0) = η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ᶠ n in atTop, ∀ t, T ≤ |t| → ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ε := by
  refine (exists_radius_velocity_le (P' := P) (π' := π) (f := f)
    (f' := f) hinv hinv hone hone (R₀ := 0) (N := 1)
    (fun n => ⟨(hA n).1, (hA n).2.1, fun t _ => funext₂ fun i x => (hA n).2.2.1 t i x,
      fun t _ => funext₂ fun i x => (hA n).2.2.1 t i x, (hA n).2.2.2.1, (hA n).2.2.2.2⟩)
    (hlim.comp strictMono_id fun _ => subset_univ _)
    (hlim.comp strictMono_id fun _ => subset_univ _)
    (fun n => (hα n).1) (fun n => (hβ n).1) ha hb hαa hβb hN
    (fun φ hφ => ?_) hε).imp fun T hT => hT.mono fun n hn t ht =>
      (le_total t 0).elim (fun h0 => hn.1 t (by linarith [abs_of_nonpos h0]))
        fun h0 => hn.2 t (by linarith [abs_of_nonneg h0])
  obtain ⟨ψ, p, q, w, h, hψ, hp, hq, hmoves, hl⟩ :=
    exists_movingLimit_of_centre hA hlim hV hAV hα ha hαa hη hquantum hcentre hφ
  exact ⟨ψ, p, q, w, ⟨h.1, h.2.1, fun t _ => funext₂ fun i x => h.2.2.1 t i x,
    fun t _ => funext₂ fun i x => h.2.2.1 t i x, h.2.2.2.1, h.2.2.2.2⟩, 0, 0, hψ, le_rfl, hp, hq,
    hone p hp q hq w h hmoves, hl⟩

end FarTopology.InstantonClosed
