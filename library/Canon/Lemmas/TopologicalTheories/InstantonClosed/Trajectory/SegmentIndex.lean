/-
The index used by fast times deep inside segments.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BubbleIndex

/-!
# Fast times in segments cost index

Let `f` be a gauge invariant function for which moving trajectories have index at least one.  If
on segments between settled times the velocity at times deep inside does not tend to zero, the
segments split there with index at least one in the middle, so the index of the segments is at
least one; it is at least two for two such times whose distance tends to infinity.

## Main results

* `FarTopology.InstantonClosed.exists_pieces_of_velocity`: the split at a fast time.
* `FarTopology.InstantonClosed.one_le_of_velocity`, `two_le_of_velocity`: the index used.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {P : PerturbationFamily e} {π : P.Element} {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  {A : ℕ → ℝ → Form M} {hA : ∀ n t, IsConnection (A n t)} {a b : ℕ → ℝ}
  (hseg : IsSegmentSeq P π A hA a b) (hlim : HasBubbleLimits P π A hA fun n => Icc (a n) (b n))
  {p q : Form M} {d : ℝ}
  (hd : Tendsto (fun n => perturbedChernSimons P π (A n (a n)) -
    perturbedChernSimons P π (A n (b n))) atTop (𝓝 d))

include hinv hone hseg hlim hd

/-- **The split at fast times.**  The middle piece has index at least one and, at a distance of
at most `ρ` from the times, the segments on both sides are settled. -/
theorem exists_pieces_of_velocity {τ ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop)
    (hin : ∀ n, a n ≤ τ n - ρ n ∧ τ n + ρ n ≤ b n) {ε : ℝ} (hε : 0 < ε)
    (hbad : ∀ n, ∃ i x, ε < ‖vectorField P π (A n (τ n)) i x‖) :
    ∃ (θ : ℕ → ℕ) (r : ℕ → ℝ) (p' q' : Form M) (hp' : p' ∈ criticalSet P π)
      (hq' : q' ∈ criticalSet P π) (d₁ d₂ : ℝ), StrictMono θ ∧
      (∀ k, 0 ≤ r k ∧ r k ≤ ρ (θ k)) ∧
      IsSettled P π (fun k => A (θ k)) (fun _ => hA _) (fun k => τ (θ k) - r k)
        (GaugeSpace.point p' hp'.1) ∧
      IsSettled P π (fun k => A (θ k)) (fun _ => hA _) (fun k => τ (θ k) + r k)
        (GaugeSpace.point q' hq'.1) ∧
      Tendsto (fun k => perturbedChernSimons P π (A (θ k) (a (θ k))) -
        perturbedChernSimons P π (A (θ k) (τ (θ k) - r k))) atTop (𝓝 d₁) ∧
      Tendsto (fun k => perturbedChernSimons P π (A (θ k) (τ (θ k) + r k)) -
        perturbedChernSimons P π (A (θ k) (b (θ k)))) atTop (𝓝 d₂) ∧
      1 + (f p - f p' + 8 * d₁) + (f q' - f q + 8 * d₂) ≤ f p - f q + 8 * d := by
  classical
  set CS := perturbedChernSimons P π
  have hlo : ∀ᶠ n in atTop, CS (A n (a n)) - CS (A n (b n)) ≤ d + 1 :=
    hd.eventually (eventually_le_nhds (lt_add_one d))
  -- the drops on the windows converge along a subsequence
  have hwin : ∀ᶠ n in atTop,
      CS (A n (τ n - ρ n)) - CS (A n (τ n + ρ n)) ∈ Icc 0 (d + 1) := by
    filter_upwards [hlo, hρ.eventually (eventually_ge_atTop 0)] with n hn hn'
    obtain ⟨h1, h2⟩ := hin n
    have hm : τ n - ρ n ∈ Icc (a n) (b n) := ⟨h1, by linarith⟩
    have hm' : τ n + ρ n ∈ Icc (a n) (b n) := ⟨by linarith, h2⟩
    have h3 := hseg.antitone n (left_mem_Icc.2 (hseg.le n)) hm h1
    have h4 := hseg.antitone n hm hm' (by linarith)
    have h5 := hseg.antitone n hm' (right_mem_Icc.2 (hseg.le n)) h2
    simp only [CS] at hn h3 h4 h5 ⊢
    exact ⟨by linarith, by linarith⟩
  obtain ⟨d', -, η, hη, hd'⟩ := isCompact_Icc.tendsto_subseq' hwin.frequently
  obtain ⟨ψ, p', q', w, h, S, ℓ, hψ, hp', hq', hl⟩ := hlim η (fun k => τ (η k)) hη fun R => by
    filter_upwards [hη.tendsto_atTop.eventually (hρ.eventually (eventually_ge_atTop R))] with k hk
    obtain ⟨h1, h2⟩ := hin (η k)
    exact Icc_subset_Icc (show a (η k) ≤ τ (η k) - R by linarith) (by linarith)
  set σ := η ∘ ψ
  have hσ : StrictMono σ := hη.comp hψ
  obtain ⟨θ, r, e₁, e₂, hθ, -, -, hsum, hsp, hsq, hr, ht₁, ht₂⟩ :=
    exists_split (A := fun n => A (σ n)) (fun n => hA (σ n)) h hp'.1 hq'.1
      (s := fun n => τ (σ n)) hl (a := fun n => τ (σ n) - ρ (σ n))
      (b := fun n => τ (σ n) + ρ (σ n))
      (fun n => (hseg.antitone (σ n)).mono (Icc_subset_Icc (hin _).1 (hin _).2))
      (fun R => (hσ.tendsto_atTop.eventually (hρ.eventually (eventually_ge_atTop R))).mono
        fun k hk => by linarith)
      (fun R => (hσ.tendsto_atTop.eventually (hρ.eventually (eventually_ge_atTop R))).mono
        fun k hk => by linarith)
      (hd'.comp hψ.tendsto_atTop)
  set D := CS p' - CS q' + ∑ i ∈ S, (ℓ i : ℝ)
  have hσθ := hσ.comp hθ
  have hr' : ∀ k, 0 ≤ r k ∧ r k ≤ ρ (σ (θ k)) := fun k =>
    ⟨by linarith [(hr k).2.1], by linarith [(hr k).1]⟩
  have hmid : Tendsto (fun k => CS (A (σ (θ k)) (τ (σ (θ k)) - r k)) -
      CS (A (σ (θ k)) (τ (σ (θ k)) + r k))) atTop (𝓝 D) := by
    have h := (((hd'.comp hψ.tendsto_atTop).comp hθ.tendsto_atTop).sub ht₁).sub ht₂
    rw [show d' - e₁ - e₂ = D by simp only [D, CS] at hsum ⊢; linarith] at h
    exact h.congr fun k => by simp only [Function.comp_apply, σ, CS]; ring
  -- and so do those before
  have hX : ∀ᶠ k in atTop,
      CS (A (σ (θ k)) (a (σ (θ k)))) - CS (A (σ (θ k)) (τ (σ (θ k)) - r k)) ∈ Icc 0 (d + 1) := by
    filter_upwards [hσθ.tendsto_atTop.eventually hlo] with k hk
    have hm : τ (σ (θ k)) - r k ∈ Icc (a (σ (θ k))) (b (σ (θ k))) :=
      ⟨by linarith [(hin (σ (θ k))).1, (hr' k).2],
        by linarith [(hin (σ (θ k))).2, (hr' k).1, (hr' k).2]⟩
    have h3 := hseg.antitone _ (left_mem_Icc.2 (hseg.le _)) hm hm.1
    have h5 := hseg.antitone _ hm (right_mem_Icc.2 (hseg.le _)) hm.2
    simp only [Function.comp_apply, CS] at hk h3 h5 ⊢
    exact ⟨by linarith, by linarith⟩
  obtain ⟨d₁, -, ι, hι, hd₁⟩ := isCompact_Icc.tendsto_subseq' hX.frequently
  have hd₂ : Tendsto (fun k => CS (A (σ (θ (ι k))) (τ (σ (θ (ι k))) + r (ι k))) -
      CS (A (σ (θ (ι k))) (b (σ (θ (ι k)))))) atTop (𝓝 (d - d₁ - D)) :=
    (((hd.comp (hσθ.comp hι).tendsto_atTop).sub hd₁).sub (hmid.comp hι.tendsto_atTop)).congr
      fun k => by simp only [Function.comp_apply, CS]; ring
  refine ⟨fun k => σ (θ (ι k)), fun k => r (ι k), p', q', hp', hq', d₁, d - d₁ - D, hσθ.comp hι,
    fun k => hr' (ι k), hsp.comp hι, hsq.comp hι, hd₁, hd₂, ?_⟩
  -- the middle moves
  suffices 1 ≤ f p' - f q' + 8 * D by linarith
  have hsum0 : 0 ≤ ∑ i ∈ S, (ℓ i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  rcases S.eq_empty_or_nonempty with hS | ⟨j, hj⟩
  · have hlt : CS q' < CS p' := by
      refine (perturbedChernSimons_le_of_isFlowLine h hp'.1 hq'.1).lt_of_ne fun heq => ?_
      obtain ⟨k, hk⟩ := (hl.velocity {0} isCompact_singleton (by simp [hS]) ε hε).exists
      obtain ⟨i, x, hix⟩ := hbad (σ k)
      have h0 := hk 0 rfl i x
      rw [eq_left_of_perturbedChernSimons_eq h hp'.1 hq'.1 heq.symm 0, hp'.2] at h0
      simp only [Function.comp_apply, add_zero, Pi.zero_apply, norm_zero, sub_zero,
        abs_norm, σ] at h0 hix
      exact absurd h0 (not_le.2 hix)
    have := hone p' hp' q' hq' w h hlt
    simp only [D, CS] at this ⊢
    linarith
  · have h1 : (1 : ℝ) ≤ ∑ i ∈ S, (ℓ i : ℝ) := le_trans (by exact_mod_cast hl.one_le j hj)
      (Finset.single_le_sum (f := fun i => (ℓ i : ℝ)) (fun i _ => Nat.cast_nonneg _) hj)
    have := nonneg_of_isFlowLine hinv (fun p hp q hq w hw hlt =>
      zero_le_one.trans (hone p hp q hq w hw hlt)) h hp' hq'
    simp only [D, CS] at this ⊢
    linarith

variable [Finite (CriticalClass P π)] {hp : p ∈ criticalSet P π} {hq : q ∈ criticalSet P π}
  (ha : IsSettled P π A hA a (GaugeSpace.point p hp.1))
  (hb : IsSettled P π A hA b (GaugeSpace.point q hq.1))

include ha hb

/-- **A fast time deep inside costs one.** -/
theorem one_le_of_velocity {τ : ℕ → ℝ} (hτa : Tendsto (fun n => τ n - a n) atTop atTop)
    (hτb : Tendsto (fun n => b n - τ n) atTop atTop) {ε : ℝ} (hε : 0 < ε)
    (hbad : ∀ n, ∃ i x, ε < ‖vectorField P π (A n (τ n)) i x‖) :
    1 ≤ f p - f q + 8 * d := by
  obtain ⟨θ, r, p', q', hp', hq', d₁, d₂, hθ, hr, hsp, hsq, ht₁, ht₂, hle⟩ :=
    exists_pieces_of_velocity hinv hone hseg hlim hd
      (τ := τ) (ρ := fun n => min (τ n - a n) (b n - τ n))
      (tendsto_atTop.2 fun R => ((tendsto_atTop.1 hτa R).and (tendsto_atTop.1 hτb R)).mono
        fun n hn => le_min hn.1 hn.2)
      (fun n => ⟨by linarith [min_le_left (τ n - a n) (b n - τ n)],
        by linarith [min_le_right (τ n - a n) (b n - τ n)]⟩) hε hbad (p := p) (q := q)
  have hm : ∀ k, a (θ k) ≤ τ (θ k) - r k ∧ τ (θ k) + r k ≤ b (θ k) := fun k =>
    ⟨by linarith [(hr k).2, min_le_left (τ (θ k) - a (θ k)) (b (θ k) - τ (θ k))],
      by linarith [(hr k).2, min_le_right (τ (θ k) - a (θ k)) (b (θ k) - τ (θ k))]⟩
  have hpos := fun p hp q hq w hw hlt => zero_le_one.trans (hone p hp q hq w hw hlt)
  have hl := nonneg_of_isSettled hinv hpos
    (hseg.comp θ (a' := fun k => a (θ k)) (b' := fun k => τ (θ k) - r k) (fun _ => le_rfl)
      (fun k => (hm k).1) fun k => by linarith [(hr k).1, (hm k).2])
    (hlim.comp hθ fun k => Icc_subset_Icc le_rfl (by linarith [(hr k).1, (hm k).2]))
    hp hp' (ha.comp hθ) hsp ht₁
  have hr' := nonneg_of_isSettled hinv hpos
    (hseg.comp θ (a' := fun k => τ (θ k) + r k) (b' := fun k => b (θ k))
      (fun k => by linarith [(hr k).1, (hm k).1]) (fun k => (hm k).2) fun _ => le_rfl)
    (hlim.comp hθ fun k => Icc_subset_Icc (by linarith [(hr k).1, (hm k).1]) le_rfl)
    hq' hq hsq (hb.comp hθ) ht₂
  linarith

/-- **Two fast times far apart cost two.** -/
theorem two_le_of_velocity {τ τ' : ℕ → ℝ} (hτa : Tendsto (fun n => τ n - a n) atTop atTop)
    (hτb : Tendsto (fun n => b n - τ' n) atTop atTop)
    (hsep : Tendsto (fun n => τ' n - τ n) atTop atTop) {ε : ℝ} (hε : 0 < ε)
    (hbad : ∀ n, ∃ i x, ε < ‖vectorField P π (A n (τ n)) i x‖)
    (hbad' : ∀ n, ∃ i x, ε < ‖vectorField P π (A n (τ' n)) i x‖) :
    2 ≤ f p - f q + 8 * d := by
  set ρ := fun n => min (min (τ n - a n) ((τ' n - τ n) / 2)) (b n - τ n) with hρdef
  have hρle : ∀ n, ρ n ≤ τ n - a n ∧ ρ n ≤ (τ' n - τ n) / 2 ∧ ρ n ≤ b n - τ n := fun n =>
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨θ, r, p', q', hp', hq', d₁, d₂, hθ, hr, hsp, hsq, ht₁, ht₂, hle⟩ :=
    exists_pieces_of_velocity hinv hone hseg hlim hd (τ := τ) (ρ := ρ)
      (tendsto_atTop.2 fun R => ((tendsto_atTop.1 hτa R).and ((tendsto_atTop.1 hτb R).and
        ((tendsto_atTop.1 hsep (2 * R)).and (tendsto_atTop.1 hsep 0)))).mono fun n hn =>
          le_min (le_min hn.1 (by linarith [hn.2.2.1])) (by linarith [hn.2.1, hn.2.2.2]))
      (fun n => ⟨by linarith [(hρle n).1], by linarith [(hρle n).2.2]⟩) hε hbad (p := p) (q := q)
  have hm : ∀ k, a (θ k) ≤ τ (θ k) - r k ∧ τ (θ k) + r k ≤ b (θ k) := fun k =>
    ⟨by linarith [(hr k).2, (hρle (θ k)).1], by linarith [(hr k).2, (hρle (θ k)).2.2]⟩
  have hl := nonneg_of_isSettled hinv
    (fun p hp q hq w hw hlt => zero_le_one.trans (hone p hp q hq w hw hlt))
    (hseg.comp θ (a' := fun k => a (θ k)) (b' := fun k => τ (θ k) - r k) (fun _ => le_rfl)
      (fun k => (hm k).1) fun k => by linarith [(hr k).1, (hm k).2])
    (hlim.comp hθ fun k => Icc_subset_Icc le_rfl (by linarith [(hr k).1, (hm k).2]))
    hp hp' (ha.comp hθ) hsp ht₁
  have hr' := one_le_of_velocity hinv hone
    (hseg.comp θ (a' := fun k => τ (θ k) + r k) (b' := fun k => b (θ k))
      (fun k => by linarith [(hr k).1, (hm k).1]) (fun k => (hm k).2) fun _ => le_rfl)
    (hlim.comp hθ fun k => Icc_subset_Icc (by linarith [(hr k).1, (hm k).1]) le_rfl)
    ht₂ (hp := hq') (hq := hq) hsq (hb.comp hθ) (τ := fun k => τ' (θ k))
    (tendsto_atTop_mono (fun k => by
        simp only [Function.comp_apply]
        linarith [(hr k).2, (hρle (θ k)).2.1])
      ((hsep.comp hθ.tendsto_atTop).atTop_div_const (show (0 : ℝ) < 2 by norm_num)))
    (hτb.comp hθ.tendsto_atTop) hε fun k => hbad' (θ k)
  linarith

end FarTopology.InstantonClosed

end
