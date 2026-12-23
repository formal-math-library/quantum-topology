/-
Index positivity bounds the velocity.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.Bubbles

/-!
# Index positivity excludes bubbles

Let `f` be a gauge invariant function of connections such that `f p - f q` plus eight times the
drop of the functional is not negative for a moving trajectory from `p` to `q`, as it is for the
potential of the spectral flow when the moving trajectories are regular.  Then the same holds in
the limit for segments of trajectories between times settled at critical points, by induction on
the drop.  As a bubble loses at least one unit of the functional, trajectories on which this
quantity is below eight have bounded velocity.

## Main definitions

* `FarTopology.InstantonClosed.IsSegmentSeq`: segments along which the functional falls.

## Main results

* `FarTopology.InstantonClosed.IsBubbleLimit.eq_left_of_drop_zero`: limits without drop.
* `FarTopology.InstantonClosed.point_eq_of_drop_zero`: segments without drop stay at one point.
* `FarTopology.InstantonClosed.nonneg_of_isSettled`: the inequality for segments.
* `FarTopology.InstantonClosed.exists_bound_vectorField`: the bound of the velocity.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  (P : PerturbationFamily e) (π : P.Element)

/-- On the segments from `a n` to `b n` the functional falls continuously and the paths are
continuous for the gauge distance. -/
structure IsSegmentSeq (A : ℕ → ℝ → Form M) (hA : ∀ n t, IsConnection (A n t)) (a b : ℕ → ℝ) :
    Prop where
  /-- The segments are not reversed. -/
  le : ∀ n, a n ≤ b n
  /-- The functional does not increase. -/
  antitone : ∀ n, AntitoneOn (fun t => perturbedChernSimons P π (A n t)) (Icc (a n) (b n))
  /-- The functional is continuous. -/
  continuous : ∀ n, ContinuousOn (fun t => perturbedChernSimons P π (A n t)) (Icc (a n) (b n))
  /-- The paths are continuous. -/
  continuous_point : ∀ n,
    ContinuousOn (fun t => GaugeSpace.point (e := e) (A n t) (hA n t)) (Icc (a n) (b n))

variable {P π}

omit [T2Space M] in
/-- Smaller segments of a subsequence are segments. -/
theorem IsSegmentSeq.comp {A : ℕ → ℝ → Form M} {hA : ∀ n t, IsConnection (A n t)} {a b : ℕ → ℝ}
    (h : IsSegmentSeq P π A hA a b) (φ : ℕ → ℕ) {a' b' : ℕ → ℝ}
    (h₁ : ∀ n, a (φ n) ≤ a' n) (h₂ : ∀ n, a' n ≤ b' n) (h₃ : ∀ n, b' n ≤ b (φ n)) :
    IsSegmentSeq P π (fun n => A (φ n)) (fun n => hA (φ n)) a' b' where
  le := h₂
  antitone n := (h.antitone (φ n)).mono (Icc_subset_Icc (h₁ n) (h₃ n))
  continuous n := (h.continuous (φ n)).mono (Icc_subset_Icc (h₁ n) (h₃ n))
  continuous_point n := (h.continuous_point (φ n)).mono (Icc_subset_Icc (h₁ n) (h₃ n))

/-- Segments of trajectories. -/
theorem isSegmentSeq_of_isFlowLine {α β : ℕ → Form M} {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsFlowLine P π (α n) (β n) (A n)) {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n) :
    IsSegmentSeq P π A (fun n => (hA n).1) a b where
  le := hab
  antitone n := (antitone_perturbedChernSimons (hA n)).antitoneOn _
  continuous n := (continuous_perturbedChernSimons (hA n)).continuousOn
  continuous_point n := (continuous_point_flow (hA n)).continuousOn

/-- **A bubbled limit without drop is constant and has no bubbles.**  If on each window the drops
of the paths are eventually at most numbers tending to zero, the limit stays at its left end. -/
theorem IsBubbleLimit.eq_left_of_drop_zero {A : ℕ → ℝ → Form M} {hA : ∀ n t, IsConnection (A n t)}
    {p q : Form M} {w : ℝ → Form M} (h : IsFlowLine P π p q w) (hp : IsConnection p)
    (hq : IsConnection q) {S : Finset ℝ} {ℓ : ℝ → ℕ} (hl : IsBubbleLimit P π A hA w h.1 S ℓ)
    {d : ℕ → ℝ} (hd0 : Tendsto d atTop (𝓝 0))
    (hd : ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop,
      perturbedChernSimons P π (A n (-R)) - perturbedChernSimons P π (A n R) ≤ d n) :
    S = ∅ ∧ ∀ t, w t = p := by
  classical
  obtain ⟨T, hT⟩ := (S.image fun i => |i|).bddAbove
  have hdrop : ∀ R, max T 0 < R →
      perturbedChernSimons P π (w (-R)) - perturbedChernSimons P π (w R) +
        ∑ i ∈ S, (ℓ i : ℝ) ≤ 0 := by
    intro R hR
    have hS : ∀ i ∈ S, -R < i ∧ i < R := fun i hi => abs_lt.1
      ((hT (Finset.mem_image_of_mem (fun i => |i|) hi)).trans_lt ((le_max_left T 0).trans_lt hR))
    have h1 := hl.drop (-R) R (by linarith [le_max_right T 0])
      (fun hm => lt_irrefl _ (hS _ hm).1) fun hm => lt_irrefl _ (hS _ hm).2
    rw [Finset.filter_true_of_mem hS] at h1
    exact le_of_tendsto_of_tendsto h1 hd0 (hd R (by linarith [le_max_right T 0]))
  have hsum : 0 ≤ ∑ i ∈ S, (ℓ i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hS0 : S = ∅ := by
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have h1 := antitone_perturbedChernSimons h
      (show -(max T 0 + 1) ≤ max T 0 + 1 by linarith [le_max_right T 0])
    have h2 : (1 : ℝ) ≤ ∑ i ∈ S, (ℓ i : ℝ) := le_trans (by exact_mod_cast hl.one_le i hi)
      (Finset.single_le_sum (f := fun i => (ℓ i : ℝ)) (fun j _ => Nat.cast_nonneg _) hi)
    simp only at h1
    linarith [hdrop _ (lt_add_one (max T 0))]
  have heq : perturbedChernSimons P π p = perturbedChernSimons P π q := by
    refine le_antisymm (sub_nonpos.1 (le_of_tendsto
      (((tendsto_perturbedChernSimons_atBot h hp).comp tendsto_neg_atTop_atBot).sub
        (tendsto_perturbedChernSimons_atTop h hq))
      ((eventually_gt_atTop (max T 0)).mono fun R hR => ?_)))
      (perturbedChernSimons_le_of_isFlowLine h hp hq)
    simp only [Function.comp_apply]
    linarith [hdrop R hR]
  exact ⟨hS0, eq_left_of_perturbedChernSimons_eq h hp hq heq⟩

section Segment

variable {A : ℕ → ℝ → Form M} {hA : ∀ n t, IsConnection (A n t)} {a b : ℕ → ℝ}
  (hseg : IsSegmentSeq P π A hA a b) {p q : Form M} (hp : p ∈ criticalSet P π)
  (hq : q ∈ criticalSet P π)

include hseg hp

/-- Around settled times the functional barely changes inside the segments. -/
theorem eventually_abs_sub_le {u : ℕ → ℝ}
    (hu : IsSettled P π A hA u (GaugeSpace.point p hp.1)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (a n) (b n), ∀ t' ∈ Icc (a n) (b n), |t - u n| ≤ R →
      |t' - u n| ≤ R →
        |perturbedChernSimons P π (A n t) - perturbedChernSimons P π (A n t')| ≤ ε := by
  obtain ⟨r, hr, h⟩ := exists_radius_abs_drop_sub_le P π zero_le_one hε
  filter_upwards [hu R r hr] with n hn t ht t' ht' hR hR'
  have := h (Icc (a n) (b n) ∩ Icc (u n - R) (u n + R)) (A n) (fun _ => p) (hA n)
    (fun _ => hp.1) (ordConnected_Icc.inter ordConnected_Icc).isPreconnected
    ((hseg.continuous n).mono inter_subset_left) continuousOn_const
    (fun s hs => (hn s (abs_le.2 ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩)).2)
    (fun _ _ => norm_vectorField_le_of_mem_criticalSet hp zero_le_one)
    (fun s hs => (hn s (abs_le.2 ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩)).1)
    t ⟨ht, by linarith [(abs_le.1 hR).1], by linarith [(abs_le.1 hR).2]⟩
    t' ⟨ht', by linarith [(abs_le.1 hR').1], by linarith [(abs_le.1 hR').2]⟩
  simpa using this

include hq

omit hseg in
/-- The limit of the drop between settled times differs from that of their points by an
integer. -/
theorem exists_int_of_isSettled (ha : IsSettled P π A hA a (GaugeSpace.point p hp.1))
    (hb : IsSettled P π A hA b (GaugeSpace.point q hq.1)) {d : ℝ}
    (hd : Tendsto (fun n => perturbedChernSimons P π (A n (a n)) -
      perturbedChernSimons P π (A n (b n))) atTop (𝓝 d)) :
    ∃ k : ℤ, d = perturbedChernSimons P π p - perturbedChernSimons P π q + k := by
  set x := d - (perturbedChernSimons P π p - perturbedChernSimons P π q)
  refine ⟨round x, eq_add_of_sub_eq' (eq_of_forall_dist_le fun ε hε => ?_)⟩
  obtain ⟨r, hr, hn⟩ := exists_radius_perturbedChernSimons_near P π zero_le_one
    (show 0 < ε / 3 by positivity)
  obtain ⟨n, ⟨hna, hnb⟩, hnd⟩ := (((ha 0 r hr).and (hb 0 r hr)).and
    (Metric.tendsto_nhds.1 hd (ε / 3) (by positivity))).exists
  obtain ⟨k, hk⟩ := hn _ p (hA n _) hp.1 (hna (a n) (by simp)).2
    (norm_vectorField_le_of_mem_criticalSet hp zero_le_one) (hna (a n) (by simp)).1
  obtain ⟨l, hl⟩ := hn _ q (hA n _) hq.1 (hnb (b n) (by simp)).2
    (norm_vectorField_le_of_mem_criticalSet hq zero_le_one) (hnb (b n) (by simp)).1
  refine (round_le x (l - k)).trans ?_
  rw [Real.dist_eq, abs_lt] at hnd
  rw [abs_le] at hk hl ⊢
  simp only [x]
  push_cast
  constructor <;> linarith

/-- **Segments without drop stay at one point.** -/
theorem point_eq_of_drop_zero [Finite (CriticalClass P π)]
    (hlim : HasBubbleLimits P π A hA fun n => Icc (a n) (b n))
    (ha : IsSettled P π A hA a (GaugeSpace.point p hp.1))
    (hb : IsSettled P π A hA b (GaugeSpace.point q hq.1))
    (hd : Tendsto (fun n => perturbedChernSimons P π (A n (a n)) -
      perturbedChernSimons P π (A n (b n))) atTop (𝓝 0)) :
    GaugeSpace.point (e := e) p hp.1 = GaugeSpace.point q hq.1 := by
  classical
  by_contra hne
  obtain ⟨ρ, hρ, -, hsep⟩ :=
    FloerAnalysis.exists_separation (finite_criticalPoints (P := P) (π := π)) one_pos
  set cp := GaugeSpace.point (e := e) p hp.1
  set cq := GaugeSpace.point (e := e) q hq.1
  have hfar : 2 * ρ < dist cq cp := not_le.1 fun hle =>
    hne (hsep cq ⟨⟨q, hq⟩, rfl⟩ cp ⟨⟨p, hp⟩, rfl⟩ hle).symm
  let γ : ℕ → ℝ → SeparationQuotient (GaugeSpace e) := fun n t =>
    GaugeSpace.point (A n (max (a n) (min t (b n)))) (hA n _)
  have hin : ∀ n t, max (a n) (min t (b n)) ∈ Icc (a n) (b n) := fun n t =>
    ⟨le_max_left _ _, max_le (hseg.le n) (min_le_right _ _)⟩
  have hγeq : ∀ n, ∀ t ∈ Icc (a n) (b n),
      γ n t = GaugeSpace.point (A n t) (hA n t) := fun n t ht => by
    simp only [γ, min_eq_left ht.2, max_eq_right ht.1]
  have hexit : ∀ n, ∃ s ∈ Icc (a n) (b n), dist (γ n (a n)) cp < ρ → ρ ≤ dist (γ n (b n)) cp →
      dist (γ n s) cp = ρ := by
    intro n
    by_cases hc : dist (γ n (a n)) cp < ρ ∧ ρ ≤ dist (γ n (b n)) cp
    · obtain ⟨s, has, hsb, hs, -⟩ := FloerAnalysis.LimitFamily.exists_first_exit
        ((hseg.continuous_point n).comp_continuous
          (continuous_const.max (continuous_id.min continuous_const)) (hin n)) (hseg.le n) hc.1 hc.2
      exact ⟨s, ⟨has.le, hsb⟩, fun _ _ => hs⟩
    · exact ⟨a n, left_mem_Icc.2 (hseg.le n), fun h h' => absurd ⟨h, h'⟩ hc⟩
  choose s hs hsρ using hexit
  -- the exit is deep inside the segments
  have hdeep : ∀ R : ℝ, ∀ᶠ n in atTop, dist (GaugeSpace.point (A n (s n)) (hA n _)) cp = ρ ∧
      Icc (s n - R) (s n + R) ⊆ Icc (a n) (b n) := by
    intro R
    filter_upwards [ha (max R 0) (ρ / 2) (half_pos hρ), hb (max R 0) (ρ / 2) (half_pos hρ)]
      with n hna hnb
    have hl := le_max_left R 0
    have h0 := le_max_right R 0
    have h1 : dist (γ n (a n)) cp < ρ := by
      rw [hγeq n _ (left_mem_Icc.2 (hseg.le n))]
      exact ((hna (a n) (by simp [h0])).1).trans_lt (half_lt_self hρ)
    have h2 : ρ ≤ dist (γ n (b n)) cp := by
      rw [hγeq n _ (right_mem_Icc.2 (hseg.le n))]
      have := (hnb (b n) (by simp [h0])).1
      linarith [dist_triangle_left cq cp (GaugeSpace.point (A n (b n)) (hA n _))]
    have h3 := hsρ n h1 h2
    rw [hγeq n _ (hs n)] at h3
    refine ⟨h3, Icc_subset_Icc ?_ ?_⟩
    · by_contra hlt
      have := (hna (s n) (abs_le.2 ⟨by linarith [(hs n).1], by linarith⟩)).1
      linarith
    · by_contra hlt
      have := (hnb (s n) (abs_le.2 ⟨by linarith, by linarith [(hs n).2]⟩)).1
      linarith [dist_triangle_left cq cp (GaugeSpace.point (A n (s n)) (hA n _))]
  obtain ⟨ψ, p', q', w, h, S, ℓ, hψ, hp', hq', hl⟩ :=
    hlim id s strictMono_id fun R => (hdeep R).mono fun _ hn => hn.2
  -- the limit has no drop
  obtain ⟨hS0, hwp⟩ := hl.eq_left_of_drop_zero h hp'.1 hq'.1 (hd.comp hψ.tendsto_atTop)
    fun R hR => (hψ.tendsto_atTop.eventually (hdeep R)).mono fun k hk => by
      simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg] at *
      obtain ⟨h2, h3⟩ := (Icc_subset_Icc_iff (by linarith)).1 hk.2
      have h4 := hseg.antitone (ψ k) (left_mem_Icc.2 (hseg.le _))
        (hk.2 (left_mem_Icc.2 (by linarith))) h2
      have h5 := hseg.antitone (ψ k) (hk.2 (right_mem_Icc.2 (by linarith)))
        (right_mem_Icc.2 (hseg.le _)) h3
      simp only at h4 h5
      linarith
  have key : ∀ (X : Form M) (hX : IsConnection X), X = p' →
      GaugeSpace.point (e := e) X hX = GaugeSpace.point p' hp'.1 := by
    rintro X hX rfl
    rfl
  have hw0 := key _ (h.1 0) (hwp 0)
  have hρle : ∀ ε > 0, |ρ - dist (GaugeSpace.point (e := e) p' hp'.1) cp| ≤ ε := fun ε hε => by
    obtain ⟨k, hk, hk'⟩ := ((hl.tendsto {0} isCompact_singleton (by simp [hS0]) ε hε).and
      (hψ.tendsto_atTop.eventually (hdeep 0))).exists
    have h6 := hk 0 rfl
    rw [hw0] at h6
    simp only [id_eq, add_zero] at h6
    rw [← hk'.1]
    exact (abs_dist_sub_le _ _ _).trans h6
  have hρeq : ρ = dist (GaugeSpace.point (e := e) p' hp'.1) cp :=
    eq_of_forall_dist_le fun ε hε => by rw [Real.dist_eq]; exact hρle ε hε
  have hpc : GaugeSpace.point (e := e) p' hp'.1 = cp :=
    hsep _ ⟨⟨p', hp'⟩, rfl⟩ cp ⟨⟨p, hp⟩, rfl⟩ (by linarith)
  rw [hpc, dist_self] at hρeq
  exact hρ.ne' hρeq

end Segment

variable {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)

include hinv

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A gauge invariant function is a function of the point. -/
theorem eq_of_point_eq_of_invariant {X Y : Form M} (hX : IsConnection X) (hY : IsConnection Y)
    (h : GaugeSpace.point (e := e) X hX = GaugeSpace.point Y hY) : f X = f Y := by
  obtain ⟨g, hg, rfl⟩ := exists_gauge_of_point_eq hX hY h
  exact (hinv g hg X hX).symm

omit [T2Space M] [CompactSpace M] in
/-- A gauge invariant function is bounded on the critical connections. -/
theorem exists_abs_le_of_invariant [Finite (CriticalClass P π)] :
    ∃ C : ℝ, ∀ p ∈ criticalSet P π, |f p| ≤ C := by
  let F : CriticalClass P π → ℝ :=
    Quot.lift (fun X => |f X.1|) fun X Y ⟨g, hg, hY⟩ => by rw [hY, hinv g hg X.1 X.2.1]
  obtain ⟨C, hC⟩ := (finite_range F).bddAbove
  exact ⟨C, fun p hp => hC ⟨Quot.mk _ ⟨p, hp⟩, rfl⟩⟩

variable (hpos : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
  perturbedChernSimons P π q < perturbedChernSimons P π p →
    0 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))

include hpos

/-- The inequality for a trajectory, moving or not. -/
theorem nonneg_of_isFlowLine {p q : Form M} {w : ℝ → Form M} (h : IsFlowLine P π p q w)
    (hp : p ∈ criticalSet P π) (hq : q ∈ criticalSet P π) :
    0 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) := by
  rcases (perturbedChernSimons_le_of_isFlowLine h hp.1 hq.1).lt_or_eq with hlt | heq
  · exact hpos p hp q hq w h hlt
  have key : ∀ (X : Form M) (hX : IsConnection X), X = p →
      GaugeSpace.point (e := e) X hX = GaugeSpace.point p hp.1 := by
    rintro X hX rfl
    rfl
  have hpt : GaugeSpace.point (e := e) q hq.1 = GaugeSpace.point p hp.1 :=
    tendsto_nhds_unique (tendsto_point_of_isExpSmall h.1 hq.1 (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop h.2.2.2.2) (tendsto_const_nhds.congr fun t =>
        (key _ (h.1 t) (eq_left_of_perturbedChernSimons_eq h hp.1 hq.1 heq.symm t)).symm)
  rw [eq_of_point_eq_of_invariant hinv hq.1 hp.1 hpt, heq]
  simp

/-- **The inequality for segments.**  Between times settled at critical points the inequality
holds for the limit of the drops. -/
theorem nonneg_of_isSettled [Finite (CriticalClass P π)] {A : ℕ → ℝ → Form M}
    {hA : ∀ n t, IsConnection (A n t)} {a b : ℕ → ℝ} (hseg : IsSegmentSeq P π A hA a b)
    (hlim : HasBubbleLimits P π A hA fun n => Icc (a n) (b n)) {p q : Form M}
    (hp : p ∈ criticalSet P π) (hq : q ∈ criticalSet P π)
    (ha : IsSettled P π A hA a (GaugeSpace.point p hp.1))
    (hb : IsSettled P π A hA b (GaugeSpace.point q hq.1)) {d : ℝ}
    (hd : Tendsto (fun n => perturbedChernSimons P π (A n (a n)) -
      perturbedChernSimons P π (A n (b n))) atTop (𝓝 d)) :
    0 ≤ f p - f q + 8 * d := by
  obtain ⟨ħ, hħ, hquantum⟩ := exists_quantum_drop_add (P := P) (π := π)
  set CS := perturbedChernSimons P π
  obtain ⟨N, hN⟩ := exists_nat_gt (d / ħ)
  rw [div_lt_iff₀ hħ] at hN
  induction N generalizing A a b p q d with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hN
    exact absurd hN (not_lt.2 (ge_of_tendsto hd (.of_forall fun n => sub_nonneg.2
      (hseg.antitone n (left_mem_Icc.2 (hseg.le n)) (right_mem_Icc.2 (hseg.le n)) (hseg.le n)))))
  | succ N ih =>
    have hd0 : 0 ≤ d := ge_of_tendsto hd (.of_forall fun n => sub_nonneg.2
      (hseg.antitone n (left_mem_Icc.2 (hseg.le n)) (right_mem_Icc.2 (hseg.le n)) (hseg.le n)))
    rcases hd0.eq_or_lt with rfl | hdpos
    · rw [eq_of_point_eq_of_invariant hinv hp.1 hq.1
        (point_eq_of_drop_zero hseg hp hq hlim ha hb hd)]
      simp
    have hdħ : ħ ≤ d := by
      obtain ⟨k, rfl⟩ := exists_int_of_isSettled hp hq ha hb hd
      exact hquantum p hp q hq k hdpos
    -- the time at which half a quantum is lost
    have hcross : ∀ n, ∃ s ∈ Icc (a n) (b n),
        ħ / 2 < CS (A n (a n)) - CS (A n (b n)) → CS (A n (a n)) - CS (A n s) = ħ / 2 := by
      intro n
      by_cases hc : ħ / 2 < CS (A n (a n)) - CS (A n (b n))
      · obtain ⟨s, hs, hse⟩ := intermediate_value_Icc' (hseg.le n) (hseg.continuous n)
          (show CS (A n (a n)) - ħ / 2 ∈ Icc (CS (A n (b n))) (CS (A n (a n))) from
            ⟨by linarith, by linarith⟩)
        exact ⟨s, hs, fun _ => by simp only [CS] at hse ⊢; linarith⟩
      · exact ⟨a n, left_mem_Icc.2 (hseg.le n), fun h => absurd h hc⟩
    choose s hs hsv using hcross
    have hev : ∀ᶠ n in atTop, CS (A n (a n)) - CS (A n (s n)) = ħ / 2 :=
      (hd.eventually (eventually_gt_nhds (by linarith))).mono fun n hn => hsv n hn
    have hga : ∀ R, ∀ᶠ n in atTop, a n + R ≤ s n := fun R => by
      filter_upwards [hev, eventually_abs_sub_le hseg hp ha (max R 0)
        (show 0 < ħ / 4 by positivity)] with n hn hn'
      by_contra hlt
      have := hn' (a n) (left_mem_Icc.2 (hseg.le n)) (s n) (hs n)
        (by simp [le_max_right R 0])
        (abs_le.2 ⟨by linarith [(hs n).1, le_max_right R 0], by linarith [le_max_left R 0]⟩)
      linarith [(abs_le.1 this).2]
    have hgb : ∀ R, ∀ᶠ n in atTop, s n + R ≤ b n := fun R => by
      filter_upwards [hev, hd.eventually (eventually_gt_nhds (show 3 * ħ / 4 < d by linarith)),
        eventually_abs_sub_le hseg hq hb (max R 0) (show 0 < ħ / 4 by positivity)] with n hn hn2 hn'
      by_contra hlt
      have := hn' (s n) (hs n) (b n) (right_mem_Icc.2 (hseg.le n))
        (abs_le.2 ⟨by linarith [le_max_left R 0], by linarith [(hs n).2, le_max_right R 0]⟩)
        (by simp [le_max_right R 0])
      linarith [(abs_le.1 this).2]
    obtain ⟨ψ, p', q', w, h, S, ℓ, hψ, hp', hq', hl⟩ := hlim id s strictMono_id fun R => by
      filter_upwards [hga R, hgb R] with n h1 h2
      exact Icc_subset_Icc (show a n ≤ s n - R by linarith) h2
    have hsegψ := hseg.comp ψ (fun _ => le_rfl) (fun n => hseg.le (ψ n)) fun _ => le_rfl
    obtain ⟨θ, r, d₁, d₂, hθ, hd₁, hd₂, hsum, hsp, hsq, hin, ht₁, ht₂⟩ :=
      exists_split (A := fun n => A (ψ n)) (fun n => hA (ψ n)) h hp'.1 hq'.1
        (s := fun n => s (ψ n)) hl (a := fun n => a (ψ n)) (b := fun n => b (ψ n))
        hsegψ.antitone (fun R => hψ.tendsto_atTop.eventually (hga R))
        (fun R => hψ.tendsto_atTop.eventually (hgb R)) (hd.comp hψ.tendsto_atTop)
    have hψθ := hψ.comp hθ
    have hmem : ∀ k, s (ψ (θ k)) - r k ∈ Icc (a (ψ (θ k))) (b (ψ (θ k))) := fun k =>
      ⟨(hin k).1, (hin k).2.1.trans (hs _).2⟩
    have hhalf : d₁ ≤ ħ / 2 := le_of_tendsto ht₁ <| by
      filter_upwards [hψθ.tendsto_atTop.eventually hev] with k hk
      have := hseg.antitone _ (hmem k) (hs _) (hin k).2.1
      simp only [Function.comp_apply, CS] at hk this ⊢
      linarith
    have hd₁0 : d₁ = 0 := by
      obtain ⟨k, hk⟩ := exists_int_of_isSettled hp hp' (ha.comp hψθ) hsp ht₁
      by_contra hne
      have h0 : 0 < d₁ := lt_of_le_of_ne hd₁ (Ne.symm hne)
      have := hquantum p hp p' hp' k (by simp only [CS] at hk ⊢; linarith)
      simp only [CS] at hk this
      linarith
    subst hd₁0
    have hleft : GaugeSpace.point (e := e) p hp.1 = GaugeSpace.point p' hp'.1 :=
      point_eq_of_drop_zero
        (hseg.comp (ψ ∘ θ) (a' := fun k => a (ψ (θ k))) (b' := fun k => s (ψ (θ k)) - r k)
          (fun _ => le_rfl) (fun k => (hmem k).1) fun k => (hmem k).2)
        hp hp' (hlim.comp hψθ fun k => Icc_subset_Icc le_rfl (hmem k).2) (ha.comp hψθ) hsp ht₁
    set D := CS p' - CS q' + ∑ i ∈ S, (ℓ i : ℝ)
    have hD0 : 0 ≤ CS p' - CS q' :=
      sub_nonneg.2 (perturbedChernSimons_le_of_isFlowLine h hp'.1 hq'.1)
    have hK : 0 ≤ ∑ i ∈ S, (ℓ i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    have hhalf' : ħ / 2 ≤ d - d₂ := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
        ((hd.comp hψθ.tendsto_atTop).sub ht₂) ?_
      filter_upwards [hψθ.tendsto_atTop.eventually hev] with k hk
      have hm : s (ψ (θ k)) + r k ∈ Icc (a (ψ (θ k))) (b (ψ (θ k))) :=
        ⟨(hs _).1.trans (by linarith [(hin k).2.1]), (hin k).2.2⟩
      have := hseg.antitone _ (hs _) hm (by linarith [(hin k).2.1])
      simp only [Function.comp_apply, CS] at hk this ⊢
      linarith
    have hDħ : ħ ≤ D := by
      refine le_of_le_of_eq (hquantum p' hp' q' hq' ((∑ i ∈ S, ℓ i : ℕ) : ℤ) ?_) (by simp [D, CS])
      push_cast
      simp only [D, CS] at hsum hhalf' ⊢
      linarith
    have hmid := nonneg_of_isFlowLine hinv hpos h hp' hq'
    have hright := ih (hseg.comp (ψ ∘ θ) (a' := fun k => s (ψ (θ k)) + r k)
        (b' := fun k => b (ψ (θ k))) (fun k => (hmem k).1.trans (by linarith [(hin k).2.1]))
        (fun k => (hin k).2.2) fun _ => le_rfl)
      (hlim.comp hψθ fun k =>
        Icc_subset_Icc ((hmem k).1.trans (by linarith [(hin k).2.1])) le_rfl)
      hq' hq hsq (hb.comp hψθ) ht₂ (by push_cast at hN; linarith)
    have hfp := eq_of_point_eq_of_invariant hinv hp.1 hp'.1 hleft
    simp only [D, CS] at hsum hmid
    linarith

/-- **Index positivity bounds the velocity.**  If the sequences of trajectories with bounded drop
have bubbled limits, the trajectories between critical points on which `f p - f q` plus eight
times the drop is at most a number below eight have uniformly bounded velocity. -/
theorem exists_bound_vectorField [Finite (CriticalClass P π)] {N : ℝ} (hN : N < 8)
    (hlim : ∀ (E : ℝ) (α β : ℕ → Form M) (A : ℕ → ℝ → Form M)
      (hA : ∀ n, IsFlowLine P π (α n) (β n) (A n)),
      (∀ n, α n ∈ criticalSet P π) → (∀ n, β n ∈ criticalSet P π) →
      (∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E) →
        HasBubbleLimits P π A (fun n => (hA n).1) fun _ => univ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ α ∈ criticalSet P π, ∀ β ∈ criticalSet P π, ∀ A,
      IsFlowLine P π α β A →
        f α - f β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P π β) ≤ N →
          ∀ t a x, ‖vectorField P π (A t) a x‖ ≤ V := by
  classical
  set CS := perturbedChernSimons P π
  by_contra! hne
  choose α hα β hβ A hA hidx t i x hbig using fun n : ℕ => hne n n.cast_nonneg
  obtain ⟨C, hC⟩ := exists_abs_le_of_invariant (P := P) (π := π) hinv
  set E := (N + 2 * C) / 8
  have hdrop : ∀ n, CS (α n) - CS (β n) ∈ Icc 0 E := fun n =>
    ⟨sub_nonneg.2 (perturbedChernSimons_le_of_isFlowLine (hA n) (hα n).1 (hβ n).1), by
      have h1 := abs_le.1 (hC _ (hα n))
      have h2 := abs_le.1 (hC _ (hβ n))
      have h3 := hidx n
      simp only [E, CS] at *
      linarith⟩
  -- fixed classes at the ends and a limit of the drops
  have hG := finite_criticalPoints (P := P) (π := π)
  obtain ⟨c, hc⟩ : ∃ c : SeparationQuotient (GaugeSpace e) × SeparationQuotient (GaugeSpace e),
      ∃ᶠ n in atTop, (GaugeSpace.point (α n) (hα n).1, GaugeSpace.point (β n) (hβ n).1) = c := by
    by_contra! hnone
    obtain ⟨n, hn⟩ := (((hG.prod hG).eventually_all).2 fun c _ => hnone c).exists
    exact hn _ ⟨⟨⟨α n, hα n⟩, rfl⟩, ⟨⟨β n, hβ n⟩, rfl⟩⟩ rfl
  obtain ⟨φ₁, hφ₁, hφc⟩ := extraction_of_frequently_atTop hc
  obtain ⟨d, -, φ₂, hφ₂, hd⟩ := isCompact_Icc.tendsto_subseq fun n => hdrop (φ₁ n)
  have hφ := hφ₁.comp hφ₂
  obtain ⟨ψ, p', q', w, h, S, ℓ, hψ, hp', hq', hl⟩ :=
    hlim E α β A hA hα hβ (fun n => (hdrop n).2) _ (fun k => t (φ₁ (φ₂ k))) hφ
      fun _ => .of_forall fun _ => subset_univ _
  set σ := fun k => φ₁ (φ₂ (ψ k))
  have hσ : StrictMono σ := hφ.comp hψ
  -- a bubble
  have hS : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    obtain ⟨V, -, hV⟩ := exists_norm_vectorField_le h
    obtain ⟨k, hk, hk'⟩ := ((hl.velocity {0} isCompact_singleton (by simp [hS]) 1 one_pos).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hσ.tendsto_atTop |>.eventually_ge_atTop
        (V + 1))).exists
    have h1 := hk 0 rfl (i (σ k)) (x (σ k))
    simp only [Function.comp_apply, add_zero, σ] at h1 hk'
    linarith [(abs_le.1 h1).2, hbig (σ k), hV 0 (i (σ k)) (x (σ k))]
  -- times deep in the ends
  have hlo : ∀ k : ℕ, ∃ T, ∀ u ≤ T,
      dist (GaugeSpace.point (A (σ k) u) ((hA _).1 u)) (GaugeSpace.point (α (σ k)) (hα _).1) <
        1 / ((k : ℝ) + 1) ∧ (∀ j y, ‖vectorField P π (A (σ k) u) j y‖ ≤ 1) ∧
      dist (CS (A (σ k) u)) (CS (α (σ k))) < 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨T, -, hT⟩ := exists_norm_vectorField_le_far (hA (σ k)) one_pos
    exact eventually_atBot.1 (((Metric.tendsto_nhds.1 (tendsto_point_of_isExpSmall (hA _).1
      (hα (σ k)).1 (Iic_mem_atBot 0) tendsto_abs_atBot_atTop (hA _).2.2.2.1) _
      Nat.one_div_pos_of_nat)).and (((tendsto_abs_atBot_atTop.eventually_ge_atTop T).mono hT).and
        (Metric.tendsto_nhds.1 (tendsto_perturbedChernSimons_atBot (hA _) (hα (σ k)).1) _
          Nat.one_div_pos_of_nat)))
  have hhi : ∀ k : ℕ, ∃ T, ∀ u ≥ T,
      dist (GaugeSpace.point (A (σ k) u) ((hA _).1 u)) (GaugeSpace.point (β (σ k)) (hβ _).1) <
        1 / ((k : ℝ) + 1) ∧ (∀ j y, ‖vectorField P π (A (σ k) u) j y‖ ≤ 1) ∧
      dist (CS (A (σ k) u)) (CS (β (σ k))) < 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨T, -, hT⟩ := exists_norm_vectorField_le_far (hA (σ k)) one_pos
    exact eventually_atTop.1 (((Metric.tendsto_nhds.1 (tendsto_point_of_isExpSmall (hA _).1
      (hβ (σ k)).1 (Ici_mem_atTop 0) tendsto_abs_atTop_atTop (hA _).2.2.2.2) _
      Nat.one_div_pos_of_nat)).and (((tendsto_abs_atTop_atTop.eventually_ge_atTop T).mono hT).and
        (Metric.tendsto_nhds.1 (tendsto_perturbedChernSimons_atTop (hA _) (hβ (σ k)).1) _
          Nat.one_div_pos_of_nat)))
  choose L hL using hlo
  choose U hU using hhi
  set a := fun k => min (L k) (t (σ k)) - k
  set b := fun k => max (U k) (t (σ k)) + k
  have hab : ∀ k, a k ≤ b k := fun k => by
    simp only [a, b]
    linarith [min_le_right (L k) (t (σ k)), le_max_right (U k) (t (σ k)),
      (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hone := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  set p := α (σ 0)
  set q := β (σ 0)
  have hpt : ∀ k, GaugeSpace.point (e := e) (α (σ k)) (hα _).1 = GaugeSpace.point p (hα _).1 ∧
      GaugeSpace.point (e := e) (β (σ k)) (hβ _).1 = GaugeSpace.point q (hβ _).1 := fun k => by
    have h1 := (hφc (φ₂ (ψ k))).trans (hφc (φ₂ (ψ 0))).symm
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have ha : IsSettled P π (fun k => A (σ k)) (fun k => (hA _).1) a
      (GaugeSpace.point p (hα _).1) := fun R ε hε => by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R,
      hone.eventually (gt_mem_nhds hε)] with k hk hk' u hu
    have hu' : u ≤ L k := by
      have := (abs_le.1 hu).2
      simp only [a] at this
      linarith [min_le_left (L k) (t (σ k))]
    rw [← (hpt k).1]
    exact ⟨((hL k u hu').1.trans hk').le, (hL k u hu').2.1⟩
  have hb : IsSettled P π (fun k => A (σ k)) (fun k => (hA _).1) b
      (GaugeSpace.point q (hβ _).1) := fun R ε hε => by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R,
      hone.eventually (gt_mem_nhds hε)] with k hk hk' u hu
    have hu' : U k ≤ u := by
      have := (abs_le.1 hu).1
      simp only [b] at this
      linarith [le_max_left (U k) (t (σ k))]
    rw [← (hpt k).2]
    exact ⟨((hU k u hu').1.trans hk').le, (hU k u hu').2.1⟩
  have hd' : Tendsto (fun k => CS (A (σ k) (a k)) - CS (A (σ k) (b k))) atTop (𝓝 d) := by
    refine tendsto_of_tendsto_of_dist (hd.comp hψ.tendsto_atTop)
      (squeeze_zero (g := fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) (fun _ => dist_nonneg)
        (fun k => ?_) (by simpa using hone.const_mul 2))
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have haL : a k ≤ L k := by
      simp only [a]
      linarith [min_le_left (L k) (t (σ k))]
    have hbU : U k ≤ b k := by
      simp only [b]
      linarith [le_max_left (U k) (t (σ k))]
    have h1 := (hL k (a k) haL).2.2
    have h2 := (hU k (b k) hbU).2.2
    rw [dist_comm] at h1 h2
    refine (dist_sub_sub_le _ _ _ _).trans ?_
    simp only [σ, CS] at h1 h2 ⊢
    linarith
  have hga : ∀ R, ∀ᶠ k in atTop, a k + R ≤ t (σ k) := fun R => by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R] with k hk
    simp only [a]
    linarith [min_le_right (L k) (t (σ k))]
  have hgb : ∀ R, ∀ᶠ k in atTop, t (σ k) + R ≤ b k := fun R => by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R] with k hk
    simp only [b]
    linarith [le_max_right (U k) (t (σ k))]
  have hseg := isSegmentSeq_of_isFlowLine (fun k => hA (σ k)) hab
  obtain ⟨θ, r, d₁, d₂, hθ, -, -, hsum, hsp, hsq, hin, ht₁, ht₂⟩ :=
    exists_split (A := fun k => A (σ k)) (fun k => (hA _).1) h hp'.1 hq'.1
      (s := fun k => t (σ k)) hl hseg.antitone hga hgb hd'
  have hlim' := hlim E α β A hA hα hβ fun n => (hdrop n).2
  have hleft := nonneg_of_isSettled hinv hpos
    (hseg.comp θ (a' := fun k => a (θ k)) (b' := fun k => t (σ (θ k)) - r k) (fun _ => le_rfl)
      (fun k => (hin k).1) fun k => by linarith [(hin k).2.1, (hin k).2.2])
    (hlim'.comp (hσ.comp hθ) fun _ => subset_univ _) (hα _) hp' (ha.comp hθ) hsp ht₁
  have hright := nonneg_of_isSettled hinv hpos
    (hseg.comp θ (a' := fun k => t (σ (θ k)) + r k) (b' := fun k => b (θ k))
      (fun k => by linarith [(hin k).1, (hin k).2.1]) (fun k => (hin k).2.2) fun _ => le_rfl)
    (hlim'.comp (hσ.comp hθ) fun _ => subset_univ _) hq' (hβ _) hsq (hb.comp hθ) ht₂
  have hmid := nonneg_of_isFlowLine hinv hpos h hp' hq'
  have hK : (1 : ℝ) ≤ ∑ i ∈ S, (ℓ i : ℝ) := by
    obtain ⟨j, hj⟩ := hS
    exact le_trans (by exact_mod_cast hl.one_le j hj)
      (Finset.single_le_sum (f := fun i => (ℓ i : ℝ)) (fun _ _ => Nat.cast_nonneg _) hj)
  have hlim8 : f p - f q + 8 * d ≤ N :=
    le_of_tendsto (((hd.comp hψ.tendsto_atTop).const_mul 8).const_add (f p - f q))
      (.of_forall fun k => by
        have hfp := eq_of_point_eq_of_invariant hinv (hα _).1 (hα _).1 (hpt k).1
        have hfq := eq_of_point_eq_of_invariant hinv (hβ _).1 (hβ _).1 (hpt k).2
        have := hidx (σ k)
        simp only [σ, CS, p, q, Function.comp_apply] at hfp hfq this ⊢
        linarith)
  linarith

end FarTopology.InstantonClosed

end
