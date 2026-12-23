/-
Limits of trajectories across bubbling times.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.Breaking

/-!
# Limits with bubbles

A bubbled limit of a sequence of paths of connections is a trajectory to which the paths converge
up to gauge outside finitely many times, with velocities of converging norms, where the drop of the
functional loses a positive integer at each of these times.  A sequence of times is settled at a
point of the gauge distance if around it, on windows of every length, the paths are near the point
and have small velocity.

## Main definitions

* `FarTopology.InstantonClosed.IsBubbleLimit`: a limit with finitely many bubbling times.
* `FarTopology.InstantonClosed.HasBubbleLimits`: every sequence of translates has such limits.
* `FarTopology.InstantonClosed.IsSettled`: times around which the paths are near a point.

## Main results

* `FarTopology.InstantonClosed.eq_empty_of_velocity_le`: bounded velocity excludes bubbles.
* `FarTopology.InstantonClosed.exists_subseq_locallyUniform`: so translates converge locally
  uniformly, as the breaking into chains asks.
* `FarTopology.InstantonClosed.exists_split`: a segment splits at a bubbled limit.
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

/-- The path `w` is a limit of the paths `A n` with bubbles at the times in `S`, where the
functional loses the integers `ℓ`. -/
structure IsBubbleLimit (A : ℕ → ℝ → Form M) (hA : ∀ n t, IsConnection (A n t)) (w : ℝ → Form M)
    (hw : ∀ t, IsConnection (w t)) (S : Finset ℝ) (ℓ : ℝ → ℕ) : Prop where
  /-- Away from the bubbles the paths converge up to gauge. -/
  tendsto : ∀ K : Set ℝ, IsCompact K → Disjoint K ↑S → ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ K,
    dist (GaugeSpace.point (e := e) (A n t) (hA n t)) (GaugeSpace.point (w t) (hw t)) ≤ ε
  /-- Away from the bubbles the norms of the velocities converge. -/
  velocity : ∀ K : Set ℝ, IsCompact K → Disjoint K ↑S → ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ K,
    ∀ a x, |‖vectorField P π (A n t) a x‖ - ‖vectorField P π (w t) a x‖| ≤ ε
  /-- The drops converge up to the loss at the bubbles. -/
  drop : ∀ a b, a ≤ b → a ∉ S → b ∉ S → Tendsto
    (fun n => perturbedChernSimons P π (A n a) - perturbedChernSimons P π (A n b)) atTop
    (𝓝 (perturbedChernSimons P π (w a) - perturbedChernSimons P π (w b) +
      ∑ s ∈ S.filter (fun s => a < s ∧ s < b), (ℓ s : ℝ)))
  /-- Something is lost at each bubble. -/
  one_le : ∀ s ∈ S, 1 ≤ ℓ s

/-- Every sequence of translates of the paths by times deep inside the sets `I n` has a subsequence
with a bubbled limit which is a trajectory between critical points. -/
def HasBubbleLimits (A : ℕ → ℝ → Form M) (hA : ∀ n t, IsConnection (A n t)) (I : ℕ → Set ℝ) :
    Prop :=
  ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ →
    (∀ R, ∀ᶠ k in atTop, Icc (τ k - R) (τ k + R) ⊆ I (φ k)) →
    ∃ (ψ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M) (h : IsFlowLine P π p q w) (S : Finset ℝ)
      (ℓ : ℝ → ℕ), StrictMono ψ ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
        IsBubbleLimit P π (fun k t => A (φ (ψ k)) (τ (ψ k) + t)) (fun _ _ => hA _ _) w h.1 S ℓ

/-- Around the times `a n` the paths `A n` are near the point `c` and have velocity at most one,
on windows of every length. -/
def IsSettled (A : ℕ → ℝ → Form M) (hA : ∀ n t, IsConnection (A n t)) (a : ℕ → ℝ)
    (c : SeparationQuotient (GaugeSpace e)) : Prop :=
  ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, |t - a n| ≤ R →
    dist (GaugeSpace.point (A n t) (hA n t)) c ≤ ε ∧ ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ 1

variable {P π}

omit [T2Space M] in
/-- A subsequence has bubbled limits, deep inside smaller sets. -/
theorem HasBubbleLimits.comp {A : ℕ → ℝ → Form M} {hA : ∀ n t, IsConnection (A n t)}
    {I J : ℕ → Set ℝ} (h : HasBubbleLimits P π A hA I) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hIJ : ∀ n, J n ⊆ I (φ n)) :
    HasBubbleLimits P π (fun n => A (φ n)) (fun n => hA (φ n)) J :=
  fun χ τ hχ hτ => h (φ ∘ χ) τ (hφ.comp hχ) fun R => (hτ R).mono fun _ hk => hk.trans (hIJ _)

omit [T2Space M] in
/-- A subsequence is settled. -/
theorem IsSettled.comp {A : ℕ → ℝ → Form M} {hA : ∀ n t, IsConnection (A n t)} {a : ℕ → ℝ}
    {c : SeparationQuotient (GaugeSpace e)} (h : IsSettled P π A hA a c) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    IsSettled P π (fun n => A (φ n)) (fun n => hA (φ n)) (fun n => a (φ n)) c :=
  fun R ε hε => hφ.tendsto_atTop.eventually (h R ε hε)

section Flow

variable {α β : Form M} {A : ℝ → Form M}

omit [T2Space M] [CompactSpace M] in
/-- The velocity of a trajectory decays exponentially in the supremum. -/
theorem exists_norm_vectorField_le_exp (h : IsFlowLine P π α β A) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t a x, ‖vectorField P π (A t) a x‖ ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.2.2.2.1
  obtain ⟨δ₂, hδ₂, h₂⟩ := h.2.2.2.2
  obtain ⟨C₁, hC₁⟩ := h₁ 1 []
  obtain ⟨C₂, hC₂⟩ := h₂ 1 []
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max (max C₁ C₂) 0, le_max_right _ _, fun t a x => ?_⟩
  have hv : ∀ γ : Form M, (timeDeriv^[1] (fun s => ((0 : M → ℍ[ℝ]), A s - γ)) t).2 a x =
      vectorField P π (A t) a x := fun γ => by
    rw [← h.2.2.1 t a x]
    exact deriv_sub_const (γ a x)
  have hle : ∀ C δ, C ≤ max (max C₁ C₂) 0 → min δ₁ δ₂ ≤ δ →
      C * Real.exp (-δ * |t|) ≤ max (max C₁ C₂) 0 * Real.exp (-min δ₁ δ₂ * |t|) :=
    fun C δ hC hδ => mul_le_mul hC (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
      (Real.exp_pos _).le (le_max_right _ _)
  rcases le_total t 0 with ht | ht
  · rw [← hv α]
    exact ((hC₁ t ht x).2 a).trans
      (hle C₁ δ₁ ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _))
  · rw [← hv β]
    exact ((hC₂ t ht x).2 a).trans
      (hle C₂ δ₂ ((le_max_right _ _).trans (le_max_left _ _)) (min_le_right _ _))

omit [T2Space M] [CompactSpace M] in
/-- Far out the velocity of a trajectory is small. -/
theorem exists_norm_vectorField_le_far (h : IsFlowLine P π α β A) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t, T ≤ |t| → ∀ a x, ‖vectorField P π (A t) a x‖ ≤ ε := by
  obtain ⟨δ, hδ, C, hC0, hC⟩ := exists_norm_vectorField_le_exp h
  have ht : Tendsto (fun s => C * Real.exp (-δ * s)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  exact ⟨max T 0, le_max_right _ _, fun t ht a x =>
    (hC t a x).trans (hT _ ((le_max_left _ _).trans ht)).le⟩

omit [T2Space M] [CompactSpace M] in
/-- The velocity of a trajectory is bounded. -/
theorem exists_norm_vectorField_le (h : IsFlowLine P π α β A) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ t a x, ‖vectorField P π (A t) a x‖ ≤ V := by
  obtain ⟨δ, hδ, C, hC0, hC⟩ := exists_norm_vectorField_le_exp h
  exact ⟨C, hC0, fun t a x => (hC t a x).trans (mul_le_of_le_one_right hC0
    (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])))⟩

/-- The drop of a trajectory between two times is at most a multiple of the square of a bound of
the velocity times the elapsed time. -/
theorem exists_drop_le_of_velocity_le {V : ℝ} (hV : 0 ≤ V) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ (α β : Form M) (A : ℝ → Form M), IsFlowLine P π α β A →
      (∀ t a x, ‖vectorField P π (A t) a x‖ ≤ V) → ∀ a b, a ≤ b →
        perturbedChernSimons P π (A a) - perturbedChernSimons P π (A b) ≤ L * (b - a) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : MeasureTheory.IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  refine ⟨1 / (2 * Real.pi ^ 2) * (3 * V * V * (Manifold.frameVolume e.toFun).real univ),
    by positivity, fun α β A h hAV a b hab => ?_⟩
  refine le_of_le_of_eq ((le_abs_self _).trans ?_) rfl
  rw [abs_sub_comm, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.2 hab), ← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => perturbedChernSimons P π (A s))
    (fun s _ => (hasDerivAt_perturbedChernSimons_of_flow h s).hasDerivWithinAt)
    (fun s _ => ?_) convex_univ (mem_univ a) (mem_univ b)
  have hv : ∀ i x, ‖formVelocity A s i x‖ ≤ V := fun i x => by
    rw [formVelocity_of_isFlowLine h]; exact hAV s i x
  rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_l2Inner_le hV hv hv) (by positivity)

end Flow

section Bounded

variable {α β : ℕ → Form M} {A : ℕ → ℝ → Form M} (hA : ∀ n, IsFlowLine P π (α n) (β n) (A n))

include hA

/-- **Bounded velocity excludes bubbles.** -/
theorem eq_empty_of_velocity_le {V : ℝ} (hV : 0 ≤ V)
    (hAV : ∀ n t a x, ‖vectorField P π (A n t) a x‖ ≤ V) {τ : ℕ → ℝ} {p q : Form M}
    {w : ℝ → Form M} (h : IsFlowLine P π p q w) {S : Finset ℝ} {ℓ : ℝ → ℕ}
    (hlim : IsBubbleLimit P π (fun n t => A n (τ n + t)) (fun n _ => (hA n).1 _) w h.1 S ℓ) :
    S = ∅ := by
  by_contra hne
  obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨L, hL, hdrop⟩ := exists_drop_le_of_velocity_le (P := P) (π := π) hV
  have hfin : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ r ∈ S, r ≠ s - η ∧ r ≠ s + η := by
    refine (eventually_all_finset S).2 fun r _ => ?_
    rcases eq_or_ne r s with rfl | hr
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      exact ⟨by linarith, by linarith⟩
    · have hc : ∀ᶠ η in 𝓝 (0 : ℝ), r ≠ s - η ∧ r ≠ s + η :=
        ((continuous_const.sub continuous_id).tendsto' (0 : ℝ) s (by simp)).eventually
          (eventually_ne_nhds hr.symm) |>.mono (fun η hη => hη.symm) |>.and <|
        ((continuous_const.add continuous_id).tendsto' (0 : ℝ) s (by simp)).eventually
          (eventually_ne_nhds hr.symm) |>.mono (fun η hη => hη.symm)
      exact nhdsWithin_le_nhds hc
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), L * (2 * η) < 1 :=
    nhdsWithin_le_nhds (((continuous_const.mul (continuous_const.mul continuous_id)).tendsto'
      (0 : ℝ) 0 (by simp)).eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨η, ⟨hη, hη'⟩, hη0⟩ := ((hfin.and hsmall).and self_mem_nhdsWithin).exists
  replace hη0 : 0 < η := hη0
  have hle := le_of_tendsto (hlim.drop (s - η) (s + η) (by linarith)
    (fun hm => (hη _ hm).1 rfl) fun hm => (hη _ hm).2 rfl)
    (.of_forall fun n => (hdrop _ _ _ (hA n) (hAV n) (τ n + (s - η)) (τ n + (s + η))
      (by linarith)).trans_eq (show _ = L * (2 * η) by ring))
  have hw := antitone_perturbedChernSimons h (show s - η ≤ s + η by linarith)
  have h1 : (1 : ℝ) ≤ ∑ r ∈ S.filter (fun r => s - η < r ∧ r < s + η), (ℓ r : ℝ) :=
    le_trans (by exact_mod_cast hlim.one_le s hs) (Finset.single_le_sum
      (f := fun r => (ℓ r : ℝ)) (fun r _ => Nat.cast_nonneg _)
      (Finset.mem_filter.2 ⟨hs, by linarith, by linarith⟩))
  simp only at hw
  linarith

/-- With bounded velocity the translates have locally uniform limits. -/
theorem exists_subseq_locallyUniform
    (hlim : HasBubbleLimits P π A (fun n => (hA n).1) fun _ => univ) {V : ℝ}
    (hV : 0 ≤ V) (hAV : ∀ n t a x, ‖vectorField P π (A n t) a x‖ ≤ V) (φ : ℕ → ℕ) (τ : ℕ → ℝ)
    (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M) (h : IsFlowLine P π p q w),
      StrictMono ψ ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
        (∀ t a x, ‖vectorField P π (w t) a x‖ ≤ V) ∧
        TendstoLocallyUniformly
          (fun k t => GaugeSpace.point (A (φ (ψ k)) (τ (ψ k) + t)) ((hA _).1 _))
          (fun t => GaugeSpace.point (e := e) (w t) (h.1 t)) atTop := by
  obtain ⟨ψ, p, q, w, h, S, ℓ, hψ, hp, hq, hl⟩ :=
    hlim φ τ hφ fun _ => .of_forall fun _ => subset_univ _
  obtain rfl := eq_empty_of_velocity_le (A := fun k => A (φ (ψ k))) (fun k => hA _) hV
    (fun k => hAV _) (τ := fun k => τ (ψ k)) h hl
  refine ⟨ψ, p, q, w, h, hψ, hp, hq, fun t a x => ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := (hl.velocity {t} isCompact_singleton (by simp) ε hε).exists
    have := (abs_le.1 (hk t rfl a x)).1
    linarith [hAV (φ (ψ k)) (τ (ψ k) + t) a x]
  · rw [tendstoLocallyUniformly_iff_forall_isCompact]
    refine fun K hK => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [hl.tendsto K hK (by simp) (ε / 2) (half_pos hε)] with k hk t ht
    rw [dist_comm]
    exact (hk t ht).trans_lt (half_lt_self hε)

end Bounded

/-- **A segment splits at a bubbled limit.**  If the segments from `a n` to `b n` contain the
times `s n` with any margin and the translates by `s n` have the bubbled limit `w` from `p` to
`q`, then along a subsequence the drops before, across and after the limit converge, and times on
either side are settled at the ends of `w`. -/
theorem exists_split {A : ℕ → ℝ → Form M} (hA : ∀ n t, IsConnection (A n t)) {p q : Form M}
    {w : ℝ → Form M} (h : IsFlowLine P π p q w)
    (hp : IsConnection p) (hq : IsConnection q) {S : Finset ℝ} {ℓ : ℝ → ℕ} {s : ℕ → ℝ}
    (hlim : IsBubbleLimit P π (fun n t => A n (s n + t)) (fun n _ => hA n _) w h.1 S ℓ)
    {a b : ℕ → ℝ}
    (hanti : ∀ n, AntitoneOn (fun t => perturbedChernSimons P π (A n t)) (Icc (a n) (b n)))
    (ha : ∀ R, ∀ᶠ n in atTop, a n + R ≤ s n)
    (hb : ∀ R, ∀ᶠ n in atTop, s n + R ≤ b n) {d : ℝ}
    (hd : Tendsto (fun n => perturbedChernSimons P π (A n (a n)) -
      perturbedChernSimons P π (A n (b n))) atTop (𝓝 d)) :
    ∃ (θ : ℕ → ℕ) (r : ℕ → ℝ) (d₁ d₂ : ℝ), StrictMono θ ∧ 0 ≤ d₁ ∧ 0 ≤ d₂ ∧
      d = d₁ + (perturbedChernSimons P π p - perturbedChernSimons P π q + ∑ i ∈ S, (ℓ i : ℝ)) +
        d₂ ∧
      IsSettled P π (fun k => A (θ k)) (fun _ => hA _) (fun k => s (θ k) - r k)
        (GaugeSpace.point p hp) ∧
      IsSettled P π (fun k => A (θ k)) (fun _ => hA _) (fun k => s (θ k) + r k)
        (GaugeSpace.point q hq) ∧
      (∀ k, a (θ k) ≤ s (θ k) - r k ∧ s (θ k) - r k ≤ s (θ k) ∧ s (θ k) + r k ≤ b (θ k)) ∧
      Tendsto (fun k => perturbedChernSimons P π (A (θ k) (a (θ k))) -
        perturbedChernSimons P π (A (θ k) (s (θ k) - r k))) atTop (𝓝 d₁) ∧
      Tendsto (fun k => perturbedChernSimons P π (A (θ k) (s (θ k) + r k)) -
        perturbedChernSimons P π (A (θ k) (b (θ k)))) atTop (𝓝 d₂) := by
  set CS := perturbedChernSimons P π
  obtain ⟨T₁, hT₁, hfar⟩ := exists_norm_vectorField_le_far h (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨T₂, hT₂⟩ := (S.image fun i => |i|).bddAbove
  set T := max T₁ T₂ + 1
  have hT : 0 < T := by
    have := le_max_left T₁ T₂
    linarith
  have hST : ∀ i ∈ S, |i| < T := fun i hi =>
    ((hT₂ (Finset.mem_image_of_mem (fun i => |i|) hi)).trans (le_max_right T₁ T₂)).trans_lt
      (lt_add_one _)
  set r : ℕ → ℝ := fun k => T + 2 * k
  set W : ℕ → Set ℝ := fun k => Icc T (T + 3 * k) ∪ Icc (-(T + 3 * k)) (-T)
  have hW : ∀ k, IsCompact (W k) ∧ Disjoint (W k) ↑S := fun k => by
    refine ⟨isCompact_Icc.union isCompact_Icc, disjoint_left.2 fun t ht hts => ?_⟩
    have := abs_lt.1 (hST t hts)
    rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  have hmid : ∀ k, Tendsto (fun n => CS (A n (s n + -r k)) - CS (A n (s n + r k))) atTop
      (𝓝 (CS (w (-r k)) - CS (w (r k)) + ∑ i ∈ S, (ℓ i : ℝ))) := fun k => by
    have hk : T ≤ r k := le_add_of_nonneg_right (by positivity)
    have hfilt : S.filter (fun i => -r k < i ∧ i < r k) = S :=
      Finset.filter_true_of_mem fun i hi => abs_lt.1 ((hST i hi).trans_le hk)
    have := hlim.drop (-r k) (r k) (by linarith)
      (fun hm => by have := abs_lt.1 (hST _ hm); linarith)
      fun hm => by have := abs_lt.1 (hST _ hm); linarith
    rwa [hfilt] at this
  obtain ⟨θ, hθ, hθP⟩ := extraction_forall_of_eventually
    (P := fun k n => (∀ t ∈ W k, dist (GaugeSpace.point (e := e) (A n (s n + t)) (hA n _))
        (GaugeSpace.point (w t) (h.1 t)) ≤ 1 / ((k : ℝ) + 1)) ∧
      (∀ t ∈ W k, ∀ i x, |‖vectorField P π (A n (s n + t)) i x‖ -
        ‖vectorField P π (w t) i x‖| ≤ 1 / 2) ∧
      dist (CS (A n (s n + -r k)) - CS (A n (s n + r k)))
        (CS (w (-r k)) - CS (w (r k)) + ∑ i ∈ S, (ℓ i : ℝ)) ≤ 1 / ((k : ℝ) + 1) ∧
      a n + r k ≤ s n ∧ s n + r k ≤ b n)
    fun k => (hlim.tendsto _ (hW k).1 (hW k).2 _ Nat.one_div_pos_of_nat).and
      ((hlim.velocity _ (hW k).1 (hW k).2 _ (by norm_num)).and
        ((((hmid k).eventually (Metric.closedBall_mem_nhds _ Nat.one_div_pos_of_nat))).and
          ((ha (r k)).and (hb (r k)))))
  have hr0 : ∀ k, 0 ≤ r k := fun k => by positivity
  have hrtop : Tendsto r atTop atTop := tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hone := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- the drop across the limit
  have hcross : Tendsto (fun k => CS (A (θ k) (s (θ k) - r k)) - CS (A (θ k) (s (θ k) + r k)))
      atTop (𝓝 (CS p - CS q + ∑ i ∈ S, (ℓ i : ℝ))) := by
    have h1 : Tendsto (fun k => CS (w (-r k)) - CS (w (r k)) + ∑ i ∈ S, (ℓ i : ℝ)) atTop
        (𝓝 (CS p - CS q + ∑ i ∈ S, (ℓ i : ℝ))) :=
      (((tendsto_perturbedChernSimons_atBot h hp).comp (tendsto_neg_atTop_atBot.comp hrtop)).sub
        ((tendsto_perturbedChernSimons_atTop h hq).comp hrtop)).add_const _
    refine tendsto_of_tendsto_of_dist h1 (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hone)
    rw [dist_comm, sub_eq_add_neg (s (θ k))]
    exact (hθP k).2.2.1
  -- the drops on both sides
  obtain ⟨U, hU⟩ := hd.bddAbove_range
  set x := fun k => CS (A (θ k) (a (θ k))) - CS (A (θ k) (s (θ k) - r k))
  have hin : ∀ k, a (θ k) ≤ s (θ k) - r k ∧ s (θ k) - r k ≤ s (θ k) ∧
      s (θ k) + r k ≤ b (θ k) := fun k =>
    ⟨by linarith [(hθP k).2.2.2.1], sub_le_self _ (hr0 k), (hθP k).2.2.2.2⟩
  have hx : ∀ k, x k ∈ Icc 0 U := fun k => by
    obtain ⟨h1, h2, h3⟩ := hin k
    have hm : s (θ k) - r k ∈ Icc (a (θ k)) (b (θ k)) := ⟨h1, by linarith [hr0 k]⟩
    refine ⟨sub_nonneg.2 (hanti _ (left_mem_Icc.2 (hm.1.trans hm.2)) hm h1),
      le_trans ?_ (hU ⟨θ k, rfl⟩)⟩
    have := hanti (θ k) hm (right_mem_Icc.2 (hm.1.trans hm.2)) hm.2
    simp only [x, CS] at this ⊢
    linarith
  obtain ⟨d₁, hd₁, χ, hχ, hd₁'⟩ := isCompact_Icc.tendsto_subseq hx
  have hright : Tendsto (fun k => CS (A (θ (χ k)) (s (θ (χ k)) + r (χ k))) -
      CS (A (θ (χ k)) (b (θ (χ k))))) atTop
      (𝓝 (d - d₁ - (CS p - CS q + ∑ i ∈ S, (ℓ i : ℝ)))) :=
    (((hd.comp (hθ.comp hχ).tendsto_atTop).sub hd₁').sub
      (hcross.comp hχ.tendsto_atTop)).congr fun k => by
        simp only [Function.comp_apply, x, CS]; ring
  have hset : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ (c : Form M) (hc : IsConnection c),
      Tendsto (fun t => GaugeSpace.point (e := e) (w (σ * t)) (h.1 _)) atTop
        (𝓝 (GaugeSpace.point c hc)) →
      IsSettled P π (fun k => A (θ (χ k))) (fun _ => hA _)
        (fun k => s (θ (χ k)) + σ * r (χ k)) (GaugeSpace.point c hc) := by
    intro σ hσ c hc htend R ε hε
    obtain ⟨L, hL⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 htend (ε / 2) (half_pos hε))
    filter_upwards [hχ.tendsto_atTop.eventually ((tendsto_natCast_atTop_atTop
      (R := ℝ)).eventually_ge_atTop (max (max R L) 0)),
      hχ.tendsto_atTop.eventually (hone.eventually (ge_mem_nhds (half_pos hε)))] with k hk hk' t ht
    simp only [max_le_iff] at hk
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    set u := σ * (t - s (θ (χ k))) with hu
    have ht' : |u - r (χ k)| ≤ R := by
      have : u - r (χ k) = σ * (t - (s (θ (χ k)) + σ * r (χ k))) := by
        rw [hu]; linear_combination (-r (χ k)) * (-hσσ)
      rw [this, abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
      exact ht
    have hu1 := abs_le.1 ht'
    have hmem : σ * u ∈ W (χ k) := by
      simp only [r] at hu1
      rcases hσ with rfl | rfl
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith⟩
    have htu : s (θ (χ k)) + σ * u = t := by rw [hu, ← mul_assoc, hσσ]; ring
    have h1 := (hθP (χ k)).1 _ hmem
    have h2 := (hθP (χ k)).2.1 _ hmem
    simp only [htu] at h1 h2
    refine ⟨?_, fun i x => ?_⟩
    · have h3 := hL u (by simp only [r] at hu1; linarith)
      exact (dist_triangle _ _ _).trans (by linarith)
    · have h3 := (abs_le.1 (h2 i x)).2
      have h4 := hfar (σ * u) (by
        rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
        have := le_max_left T₁ T₂
        simp only [r, T] at hu1
        exact le_trans (by linarith) (le_abs_self u)) i x
      linarith
  refine ⟨θ ∘ χ, r ∘ χ, d₁, _, hθ.comp hχ, hd₁.1,
    ge_of_tendsto hright (.of_forall fun k => sub_nonneg.2 ?_),
    by simp only [CS]; ring, ?_, ?_, fun k => hin (χ k), hd₁', hright⟩
  · obtain ⟨h1, h2, h3⟩ := hin (χ k)
    have := hr0 (χ k)
    exact hanti _ ⟨by linarith, h3⟩ (right_mem_Icc.2 (by linarith)) h3
  · have := hset (-1) (.inr rfl) p hp (by
      simpa only [neg_one_mul, Function.comp_def] using
        (tendsto_point_of_isExpSmall h.1 hp (Iic_mem_atBot 0)
        tendsto_abs_atBot_atTop h.2.2.2.1).comp tendsto_neg_atTop_atBot)
    simpa only [neg_one_mul, ← sub_eq_add_neg, Function.comp_apply] using this
  · have := hset 1 (.inl rfl) q hq (by
      simpa only [one_mul] using tendsto_point_of_isExpSmall h.1 hq (Ici_mem_atTop 0)
        tendsto_abs_atTop_atTop h.2.2.2.2)
    simpa only [one_mul, Function.comp_apply] using this

end FarTopology.InstantonClosed

end
