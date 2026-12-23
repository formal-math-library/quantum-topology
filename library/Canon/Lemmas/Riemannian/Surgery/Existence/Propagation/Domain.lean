/-
Domains of unscathed points about a sequence of points of histories.
-/
import Canon.Lemmas.Riemannian.Geometrisation.IsometricImage
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.RescaledFlow

/-!
# Domains of blow-ups

Let points at the last times of bubbling-off solutions come with scales `Q` such that `Q` times the
time that has passed tends to infinity. If, for each `t` of a set `I` of times without a first
one, the scalar curvature at each bounded distance at the scale `Q` of the points is at most a
multiple of `Q` back to the time `t / Q`, then there are connected open domains of points that are
unscathed for times eventually longer than any of `I`, which eventually contain every such ball.
Balls and their volumes do not see the difference between a domain and the whole manifold.

* `Riemannian.image_ball_eq_of_isometric`, `Riemannian.volumeMeasure_ball_eq_of_isometric`: balls
  of an open piece.
* `Riemannian.Surgery.exists_unscathed_domains`: the domains.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter MeasureTheory
open TopologicalSpace (Opens)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  {U : Opens M}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : U => TangentSpace (𝓡 n) x)}

/-- The inclusion takes the balls of an isometric open piece into those of the manifold. -/
theorem image_ball_subset_of_isometric
    (hiso : ∀ (x : U) v w, h.inner x (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w) = g.inner x v w) (p : U) (r : ℝ) :
    (Subtype.val : U → M) '' ball g p r ⊆ ball h p r := by
  have : Nonempty U := ⟨p⟩
  set Φ := (IsOpen.isOpenEmbedding_subtypeVal U.isOpen).toOpenPartialHomeomorph (Subtype.val : U → M)
  rintro _ ⟨q, hq, rfl⟩
  refine (riemannianEDist_map_le (Φ := Φ) (contMDiff_subtype_val (n := ∞)).contMDiffOn
    (C := 1) zero_le_one (fun x _ v => by rw [one_pow, one_mul]; exact (hiso x v v).le)
    (fun y _ => mem_univ y) (hq.trans_le le_rfl)).trans_lt ?_
  rw [ENNReal.ofReal_one, one_mul]
  exact hq

/-- **Balls of an open piece.** A ball of the manifold that is contained in a compact part of an
isometric open piece is the ball of the piece. -/
theorem image_ball_eq_of_isometric [T2Space M]
    (hiso : ∀ (x : U) v w, h.inner x (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w) = g.inner x v w) (p : U) {r : ℝ}
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) (hsub : ball h p r ⊆ K) :
    (Subtype.val : U → M) '' ball g p r = ball h p r := by
  have : Nonempty U := ⟨p⟩
  refine (image_ball_subset_of_isometric hiso p r).antisymm fun z hz => ?_
  set Φ := (IsOpen.isOpenEmbedding_subtypeVal U.isOpen).toOpenPartialHomeomorph (Subtype.val : U → M)
  have hK' : IsCompact ((Subtype.val : U → M) ⁻¹' K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])
  obtain ⟨q, hq, rfl⟩ := exists_preimage_of_riemannianEDist_lt (g := g) (h := h) (Φ := Φ) (p := p)
    (R := ENNReal.ofReal r) (z := z) (contMDiff_subtype_val (n := ∞)).contMDiffOn one_pos
    (fun x _ v => by rw [one_pow, one_mul]; exact (hiso x v v).ge) hK' (fun _ _ => mem_univ _)
    (fun y hy => hsub (image_ball_subset_of_isometric hiso p r ⟨y, hy, rfl⟩))
    (by rw [ENNReal.ofReal_one, one_mul]; exact hz)
  exact ⟨q, hq, rfl⟩

/-- Such balls have the same volume. -/
theorem volumeMeasure_ball_eq_of_isometric [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace U] [BorelSpace U]
    (hiso : ∀ (x : U) v w, h.inner x (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w) = g.inner x v w) (p : U) {r : ℝ}
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) (hsub : ball h p r ⊆ K) :
    Riemannian.volumeMeasure g (ball g p r) = Riemannian.volumeMeasure h (ball h p r) := by
  have : Nonempty U := ⟨p⟩
  rw [← image_ball_eq_of_isometric hiso p hK hKU hsub]
  exact (volumeMeasure_image_eq_of_isometricOn (g := g) (h := h)
    (Φ := (IsOpen.isOpenEmbedding_subtypeVal U.isOpen).toOpenPartialHomeomorph (Subtype.val : U → M))
    (contMDiff_subtype_val (n := ∞)).contMDiffOn isOpen_univ (fun _ _ => mem_univ _)
    (fun x _ => hiso x) (isOpen_ball g p r).measurableSet (subset_univ _)).symm

namespace Surgery

universe u

variable {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)}
  {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ} {I : Set ℝ}

/-- A scale whose product with the time that has passed tends to infinity is eventually positive. -/
theorem eventually_scale_pos (hH : ∀ k, (H k).IsBubblingOff (P k))
    (hQ : Tendsto (fun k => Q k * (S k).finish) atTop atTop) : ∀ᶠ k in atTop, 0 < Q k := by
  filter_upwards [hQ.eventually_gt_atTop 0] with k hk
  exact pos_of_mul_pos_left hk
    ((hH k).isValid.start_nonneg.trans (S k).start_lt_finish.le)

/-- In a set of times without a first one some sequence decreases below each of them. -/
theorem exists_seq_antitone_eventually_le (h0 : (0 : ℝ) ∈ I) (hleft : ∀ t ∈ I, ∃ s ∈ I, s < t) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ n, a n ∈ I ∧ a n < 0) ∧ ∀ t ∈ I, ∀ᶠ n in atTop, a n ≤ t := by
  classical
  obtain ⟨s₀, hs₀, hs₀0⟩ := hleft 0 h0
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  set b : ℕ → ℝ := fun i => if h : ∃ s ∈ I, s < 0 ∧ s ≤ (e i : ℝ) then h.choose else s₀
  have hb : ∀ i, b i ∈ I ∧ b i < 0 := fun i => by
    by_cases h : ∃ s ∈ I, s < 0 ∧ s ≤ (e i : ℝ)
    · rw [show b i = h.choose from dif_pos h]
      exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
    · rw [show b i = s₀ from dif_neg h]
      exact ⟨hs₀, hs₀0⟩
  let a : ℕ → ℝ := fun n => Nat.rec (b 0) (fun j r => min r (b (j + 1))) n
  have hanti : Antitone a := antitone_nat_of_succ_le fun n => min_le_left _ _
  have hle : ∀ n, a n ≤ b n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact min_le_right _ _
  refine ⟨a, hanti, fun n => ?_, fun t ht => ?_⟩
  · induction n with
    | zero => exact hb 0
    | succ n ih =>
      rcases min_choice (a n) (b (n + 1)) with h | h
      · exact (show a (n + 1) = a n from h) ▸ ih
      · exact (show a (n + 1) = b (n + 1) from h) ▸ hb (n + 1)
  · obtain ⟨s, hs, hst⟩ := hleft t ht
    obtain ⟨u, hu, hus⟩ : ∃ u ∈ I, u < 0 ∧ u ≤ s :=
      (lt_or_ge s 0).elim (fun h => ⟨s, hs, h, le_rfl⟩) fun h => ⟨s₀, hs₀, hs₀0, by linarith⟩
    obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
    obtain ⟨i, rfl⟩ := he q
    have h : ∃ v ∈ I, v < 0 ∧ v ≤ (e i : ℝ) := ⟨u, hu, hus.1, hus.2.trans hsq.le⟩
    filter_upwards [eventually_ge_atTop i] with n hn
    refine (hanti hn).trans ((hle i).trans ?_)
    rw [show b i = h.choose from dif_pos h]
    exact h.choose_spec.2.2.trans hqt.le

/-- **The domains.** If for each `t` of a set of times without a first one `R` at bounded distance
is at most a multiple of `Q` back to the time `t / Q`, then from some index on there are connected
open sets of points about the points, unscathed for times `τ / Q` with `-τ` eventually below each
`t`, that eventually contain the balls of every radius `A / √Q`. -/
theorem exists_unscathed_domains (hH : ∀ k, (H k).IsBubblingOff (P k))
    (hQ : Tendsto (fun k => Q k * (S k).finish) atTop atTop)
    (h0 : (0 : ℝ) ∈ I) (hleft : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (hback : ∀ t ∈ I, ∀ A : ℝ, 0 < A → ∃ K : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball
      ((S k).metric (S k).finish) (x k) (A / √(Q k)),
      (H k).ScalLEBack ((S k).finish + t / Q k) (fun _ => K * Q k) w) :
    ∃ (k₀ : ℕ) (τ : ℕ → ℝ) (U : ∀ k, Opens (S (k + k₀)).space.carrier),
      (∀ k, IsPreconnected (U k : Set (S (k + k₀)).space.carrier) ∧ x (k + k₀) ∈ U k ∧
        0 < Q (k + k₀) ∧ 0 < τ k ∧ τ k / Q (k + k₀) ≤ (S (k + k₀)).finish ∧
        ∀ z ∈ U k, (H (k + k₀)).IsUnscathed ((S (k + k₀)).finish - τ k / Q (k + k₀)) z) ∧
      (∀ A : ℝ, ∀ᶠ k in atTop, Riemannian.ball ((S (k + k₀)).metric (S (k + k₀)).finish)
        (x (k + k₀)) (A / √(Q (k + k₀))) ⊆ U k) ∧
      ∀ t ∈ I, ∀ᶠ k in atTop, -τ k ≤ t := by
  classical
  obtain ⟨a, hanti, ha, hcof⟩ := exists_seq_antitone_eventually_le h0 hleft
  choose K hK using fun n : ℕ => hback (a n) (ha n).1 ((n : ℝ) + 1) n.cast_add_one_pos
  set good : ℕ → ℕ → Prop := fun k n => 0 < Q k ∧ -a n ≤ Q k * (S k).finish ∧
    ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k) (((n : ℝ) + 1) / √(Q k)),
      (H k).ScalLEBack ((S k).finish + a n / Q k) (fun _ => K n * Q k) w
  have hev : ∀ n, ∀ᶠ k in atTop, good k n := fun n =>
    (eventually_scale_pos hH hQ).and ((hQ.eventually_ge_atTop _).and (hK n))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hev 0)
  set N : ℕ → ℕ := fun k => Nat.findGreatest (good (k + k₀)) (k + k₀)
  have hN : ∀ k, good (k + k₀) (N k) := fun k =>
    Nat.findGreatest_spec (Nat.zero_le _) (hk₀ (k + k₀) (Nat.le_add_left _ _))
  have hNge : ∀ n, ∀ᶠ k in atTop, n ≤ N k := fun n => by
    filter_upwards [(tendsto_add_atTop_nat k₀).eventually (hev n), eventually_ge_atTop n]
      with k hk hnk
    exact Nat.le_findGreatest (hnk.trans (Nat.le_add_right _ _)) hk
  let U : ∀ k, Opens (S (k + k₀)).space.carrier := fun k =>
    ⟨Riemannian.ball ((S (k + k₀)).metric (S (k + k₀)).finish) (x (k + k₀))
      (((N k : ℝ) + 1) / √(Q (k + k₀))), isOpen_ball _ _ _⟩
  refine ⟨k₀, fun k => -a (N k), U, fun k => ?_, fun A => ?_, fun t ht => ?_⟩
  · obtain ⟨hQ0, hfin, hb⟩ := hN k
    refine ⟨isPreconnected_ball _ _ _, mem_ball_self _ _ (div_pos (N k).cast_add_one_pos
      (Real.sqrt_pos.2 hQ0)), hQ0, neg_pos.2 (ha _).2, ?_, fun z hz => ?_⟩
    · rwa [div_le_iff₀ hQ0, mul_comm (S (k + k₀)).finish]
    · rw [neg_div, sub_neg_eq_add]
      exact (hb z hz).isUnscathed
  · obtain ⟨n, hn⟩ := exists_nat_ge A
    filter_upwards [hNge n] with k hk
    refine ball_subset_ball (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    linarith [show (n : ℝ) ≤ N k by exact_mod_cast hk]
  · obtain ⟨n, hn⟩ := eventually_atTop.1 (hcof t ht)
    filter_upwards [hNge n] with k hk
    rw [neg_neg]
    exact hn _ hk

end Surgery

end Riemannian
