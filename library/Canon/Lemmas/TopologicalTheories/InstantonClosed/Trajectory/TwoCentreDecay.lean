/-
Below the index two solutions decay about at most two centres.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CentredDecay
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.OneEscape
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SlowSegment

/-!
# Decay about at most two centres below the index two

Let the critical points of both ends have gaps and let solutions of interpolating data of index
less than two have, near each time, all derivatives bounded in some gauge and limits with bubbles
of index at least zero.  A subsequence is slow outside windows about the time `0` and about one
sequence of times, so all derivatives of its velocity decay exponentially about these two centres,
or about `0` alone.

## Main results

* `FarTopology.InstantonClosed.exists_velocity_le_of_slow_outside_frames`,
  `FarTopology.InstantonClosed.exists_velocity_le_of_slow_outside`: the decay of the velocity.
* `FarTopology.InstantonClosed.exists_subseq_decay_of_index_lt_two`: decay about the centres.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  [Finite (CriticalClass P π)] [Finite (CriticalClass P' π')]
  (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
    ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ * ∫ x,
      pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
  (hgap' : ∀ γ ∈ criticalSet P' π', ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
    ∫ x, pairInner u u x ∂Manifold.frameVolume e'.toFun ≤ C₀ * ∫ x,
      pairInner (hessian P' π' γ u) (hessian P' π' γ u) x ∂Manifold.frameVolume e'.toFun)

include hgap hgap'

/-- **The velocity decays away from the windows outside which it is small**, at one rate for all
paths of frames constant outside one interval. -/
theorem exists_velocity_le_of_slow_outside_frames (R₀ : ℝ) (B : ℕ → List (Fin 3) → ℝ) :
    ∃ δ > 0, ∃ ε > 0, ∀ T : ℝ, ∃ K : ℝ, ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t < -R₀, F t = e) → (∀ t > R₀, F t = e') → ∀ (A : ℝ → Form M) (α β : Form M),
      IsEndedSolution P π P' π' R₀ α β A →
      (∀ t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (fixedComponents e F A r)) s i) x‖ ≤
          B k u) →
      ∀ c : ℝ, (∀ t ≤ -T, T ≤ |t - c| → ∀ i x, ‖vectorField P π (A t) i x‖ ≤ ε) →
        (∀ t ≥ T, T ≤ |t - c| → ∀ i x, ‖vectorField P' π' (A t) i x‖ ≤ ε) →
        ∀ t i x, ‖formVelocity (fixedComponents e F A) t i x‖ ≤
          K * (Real.exp (-δ * |t - c|) + Real.exp (-δ * |t|)) := by
  obtain ⟨B', hB'⟩ := exists_windows_transition e e' B
  obtain ⟨δ₁, hδ₁, ε₁, hε₁, K₁, hl⟩ := exists_velocity_decay_of_slow hgap B
  obtain ⟨δ₂, hδ₂, ε₂, hε₂, K₂, hr⟩ := exists_velocity_decay_of_slow hgap' B'
  obtain ⟨Kt, hKt, hKt'⟩ := exists_norm_iteratedDeriv_matForm_le e e
    (contMDiff_transition e' e) 0
  obtain ⟨L, hL⟩ := exists_velocity_le_of_gauge (e := e) B
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨δ, hδ, min ε₁ ε₂, lt_min hε₁ hε₂, fun T => ?_⟩
  set T₁ := max (max T (R₀ + 1)) 1
  have hT : T ≤ T₁ ∧ R₀ + 1 ≤ T₁ ∧ 1 ≤ T₁ :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  refine ⟨(|K₁| + Kt * |K₂| + |L|) * Real.exp (δ * T₁),
    fun F hF hFl hFr A α β hA hwin c hslow hslow' t i x => ?_⟩
  have hD : IsSmoothPath (fixedComponents e F A) := isSmoothPath_fixedComponents hF hA.smooth
  set E := Real.exp (-δ * |t - c|) + Real.exp (-δ * |t|) with hE
  -- the common form of the bounds
  have hfin : ∀ {v Q m : ℝ}, 0 ≤ Q → Q ≤ |K₁| + Kt * |K₂| + |L| →
      min |t - c| |t| - T₁ ≤ m → v ≤ Q * Real.exp (-δ * m) →
      v ≤ (|K₁| + Kt * |K₂| + |L|) * Real.exp (δ * T₁) * E := by
    intro v Q m hQ hQle hm hv
    refine hv.trans ?_
    rw [mul_assoc]
    refine mul_le_mul hQle ?_ (Real.exp_pos _).le (hQ.trans hQle)
    rw [hE, mul_add, ← Real.exp_add, ← Real.exp_add]
    rcases min_choice |t - c| |t| with h | h <;> rw [h] at hm
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
    · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith))
  have hKK : 0 ≤ Kt * |K₂| := mul_nonneg hKt (abs_nonneg _)
  by_cases hnear : |t| < T₁ ∨ |t - c| < T₁
  · obtain ⟨h, hh, hb⟩ := hwin t
    refine hfin (Q := |L|) (m := 0) (abs_nonneg _) (by linarith [abs_nonneg K₁]) ?_ ?_
    · rcases hnear with h' | h'
      · linarith [min_le_right |t - c| |t|]
      · linarith [min_le_left |t - c| |t|]
    · rw [mul_zero, Real.exp_zero, mul_one]
      exact ((hL _ hD h hh t (hb t ⟨le_rfl, by linarith⟩)).1 i x).trans (le_abs_self L)
  push Not at hnear
  obtain ⟨ht, htc⟩ := hnear
  rcases le_total t 0 with ht0 | ht0
  · rw [abs_of_nonpos ht0] at ht
    obtain ⟨u, v, htu, htv, hv, huc, hm⟩ : ∃ u v, u ≤ t ∧ t ≤ v ∧ v ≤ -T₁ ∧
        (∀ s ∈ Icc u v, T₁ ≤ |s - c|) ∧ min |t - c| |t| - T₁ ≤ min (t - u) (v - t) := by
      have h2 := min_le_right |t - c| |t|
      have h3 := min_le_left |t - c| |t|
      rcases le_or_gt c t with hct | hct
      · rw [abs_of_nonneg (sub_nonneg.2 hct)] at htc
        refine ⟨max (c + T₁) (2 * t + T₁), -T₁, max_le (by linarith) (by linarith), by linarith,
          le_rfl, fun s hs => le_trans ?_ (le_abs_self _), le_min ?_ ?_⟩
        · linarith [le_max_left (c + T₁) (2 * t + T₁), hs.1]
        · rcases max_choice (c + T₁) (2 * t + T₁) with h | h <;> rw [h] <;>
            linarith [abs_of_nonneg (sub_nonneg.2 hct), abs_of_nonpos ht0]
        · linarith [abs_of_nonpos ht0]
      · rw [abs_of_neg (sub_neg.2 hct)] at htc
        refine ⟨2 * t - min (c - T₁) (-T₁), min (c - T₁) (-T₁), ?_, le_min (by linarith)
          (by linarith), min_le_right _ _, fun s hs => le_trans ?_ (neg_le_abs _), le_min ?_ ?_⟩
        · linarith [le_min (show t ≤ c - T₁ by linarith) (show t ≤ -T₁ by linarith)]
        · linarith [min_le_left (c - T₁) (-T₁), hs.2]
        all_goals
          rcases min_choice (c - T₁) (-T₁) with h | h <;> rw [h] <;>
            linarith [abs_of_neg (sub_neg.2 hct), abs_of_nonpos ht0]
    have hflow : ∀ s ∈ Icc u v, formVelocity A s = vectorField P π (A s) := fun s hs =>
      hA.flow_left s (by linarith [hs.2, hT.2.1])
    have hev : ∀ s ≤ v, ∀ᶠ r in 𝓝 s, fixedComponents e F A r = A r := fun s hs =>
      (eventually_lt_nhds (show s < -R₀ by linarith [hT.2.1])).mono fun r hr => by
        rw [fixedComponents, symmMatrix, hFl r hr, transition_self_eq_one, matForm_one]
    refine hfin (Q := |K₁|) (abs_nonneg _) (by linarith [abs_nonneg L]) hm ?_
    rw [show formVelocity (fixedComponents e F A) t = formVelocity A t from
      (eventually_formVelocity_iterate_eq (hev t htv) 1).self_of_nhds]
    refine (hl A hA.smooth hA.conn u v hflow (fun s hs => ?_) (fun s hs j y => ?_) t
      ⟨htu, htv⟩ i x).trans (mul_le_mul (le_abs_self _) ?_ (Real.exp_pos _).le (abs_nonneg _))
    · obtain ⟨h, hh, hb⟩ := hwin s
      refine ⟨h, hh, fun k w j y => ?_⟩
      have := hb s ⟨le_rfl, by linarith⟩ k w j y
      rwa [(eventually_formVelocity_iterate_eq (A := fun r => gaugeTransform e h (A r))
        (B := fun r => gaugeTransform e h (fixedComponents e F A r))
        ((hev s hs.2).mono fun r hr => by rw [hr]) k).self_of_nhds] at this
    · rw [hflow s hs]
      exact (hslow s (by linarith [hs.2]) (hT.1.trans (huc s hs)) j y).trans (min_le_left _ _)
    · exact Real.exp_le_exp.2 (by
        nlinarith [min_le_left δ₁ δ₂, le_min (sub_nonneg.2 htu) (sub_nonneg.2 htv)])
  · rw [abs_of_nonneg ht0] at ht
    obtain ⟨u, v, htu, htv, hu, huc, hm⟩ : ∃ u v, u ≤ t ∧ t ≤ v ∧ T₁ ≤ u ∧
        (∀ s ∈ Icc u v, T₁ ≤ |s - c|) ∧ min |t - c| |t| - T₁ ≤ min (t - u) (v - t) := by
      have h2 := min_le_right |t - c| |t|
      have h3 := min_le_left |t - c| |t|
      rcases le_or_gt t c with hct | hct
      · rw [abs_of_nonpos (sub_nonpos.2 hct)] at htc
        refine ⟨T₁, min (c - T₁) (2 * t - T₁), by linarith, le_min (by linarith) (by linarith),
          le_rfl, fun s hs => le_trans ?_ (neg_le_abs _), le_min ?_ ?_⟩
        · linarith [min_le_left (c - T₁) (2 * t - T₁), hs.2]
        · linarith [abs_of_nonneg ht0]
        · rcases min_choice (c - T₁) (2 * t - T₁) with h | h <;> rw [h] <;>
            linarith [abs_of_nonpos (sub_nonpos.2 hct), abs_of_nonneg ht0]
      · rw [abs_of_pos (sub_pos.2 hct)] at htc
        refine ⟨max (c + T₁) T₁, 2 * t - max (c + T₁) T₁, max_le (by linarith) (by linarith), ?_,
          le_max_right _ _, fun s hs => le_trans ?_ (le_abs_self _), le_min ?_ ?_⟩
        · linarith [max_le (show c + T₁ ≤ t by linarith) (show T₁ ≤ t by linarith)]
        · linarith [le_max_left (c + T₁) T₁, hs.1]
        all_goals
          rcases max_choice (c + T₁) T₁ with h | h <;> rw [h] <;>
            linarith [abs_of_pos (sub_pos.2 hct), abs_of_nonneg ht0]
    have hflow : ∀ s ∈ Icc u v, formVelocity A s = vectorField P' π' (A s) := fun s hs =>
      hA.flow_right s (by linarith [hs.1, hT.2.1])
    have hev : ∀ s ≥ u, ∀ᶠ r in 𝓝 s,
        fixedComponents e F A r = matForm (e'.transition e) (A r) := fun s hs =>
      (eventually_gt_nhds (show R₀ < s by linarith [hT.2.1])).mono fun r hr => by
        rw [fixedComponents, symmMatrix, hFr r hr]
    refine hfin (Q := Kt * |K₂|) hKK (by linarith [abs_nonneg K₁, abs_nonneg L]) hm ?_
    rw [show formVelocity (fixedComponents e F A) t =
        matForm (e'.transition e) (formVelocity A t) from
      ((eventually_formVelocity_iterate_eq (hev t htu) 1).self_of_nhds).trans
        (congrFun (formVelocity_iterate_matForm _ hA.smooth 1) t), mul_assoc]
    refine hKt' _ (fun k => contMDiff_slice (isSmoothPath_formVelocity hA.smooth k) t) x _
      (fun w hw k => ?_) [] le_rfl i
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    refine (hr A hA.smooth hA.conn u v hflow (fun s hs => ?_) (fun s hs j y => ?_) t
      ⟨htu, htv⟩ k x).trans (mul_le_mul (le_abs_self _) ?_ (Real.exp_pos _).le (abs_nonneg _))
    · obtain ⟨h, hh, hb⟩ := hB' A _ hA.smooth hD s
        (fun r hr => hev r (hs.1.trans hr.1)) (hwin s)
      exact ⟨h, hh, hb s ⟨le_rfl, by linarith⟩⟩
    · rw [hflow s hs]
      exact (hslow' s (by linarith [hs.1]) (hT.1.trans (huc s hs)) j y).trans (min_le_right _ _)
    · exact Real.exp_le_exp.2 (by
        nlinarith [min_le_right δ₁ δ₂, le_min (sub_nonneg.2 htu) (sub_nonneg.2 htv)])

/-- **The velocity decays away from the windows outside which it is small.** -/
theorem exists_velocity_le_of_slow_outside {F : ℝ → OrientedFrame o}
    (hF : IsSmoothFramePath e F) {R₀ : ℝ} (hFl : ∀ t < -R₀, F t = e)
    (hFr : ∀ t > R₀, F t = e') (B : ℕ → List (Fin 3) → ℝ) :
    ∃ δ > 0, ∃ ε > 0, ∀ T : ℝ, ∃ K : ℝ, ∀ (A : ℝ → Form M) (α β : Form M),
      IsEndedSolution P π P' π' R₀ α β A →
      (∀ t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (fixedComponents e F A r)) s i) x‖ ≤
          B k u) →
      ∀ c : ℝ, (∀ t ≤ -T, T ≤ |t - c| → ∀ i x, ‖vectorField P π (A t) i x‖ ≤ ε) →
        (∀ t ≥ T, T ≤ |t - c| → ∀ i x, ‖vectorField P' π' (A t) i x‖ ≤ ε) →
        ∀ t i x, ‖formVelocity (fixedComponents e F A) t i x‖ ≤
          K * (Real.exp (-δ * |t - c|) + Real.exp (-δ * |t|)) := by
  obtain ⟨δ, hδ, ε, hε, h⟩ := exists_velocity_le_of_slow_outside_frames hgap hgap' R₀ B
  exact ⟨δ, hδ, ε, hε, fun T => (h T).imp fun K hK => hK F hF hFl hFr⟩

/-- **Below the index two solutions decay about at most two centres**, along a subsequence. -/
theorem exists_subseq_decay_of_index_lt_two (H : Homotopy P π P' π') {f f' : Form M → ℝ}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hone' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w, IsFlowLine P' π' p q w →
      perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
        1 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))
    (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
      0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    {a b : Form M} (ha : a ∈ criticalSet P π) (hb : b ∈ criticalSet P' π') {g : ℕ → M → ℍ[ℝ]}
    (hg : ∀ n, g n ∈ gaugeGroup M) {A : ℕ → ℝ → Form M}
    (hA : ∀ n, H.IsFlowLine a (gaugeTransform e' (g n) b) (A n)) {N : ℝ}
    (hN : ∀ n, f a - f' b + 8 * (perturbedChernSimons P π a -
      perturbedChernSimons P' π' (gaugeTransform e' (g n) b)) ≤ N) (hN2 : N < 2)
    (hbefore : HasBubbleLimits P π A (fun n => (hA n).1) fun _ => Iic 0)
    (hafter : HasBubbleLimits P' π' A (fun n => (hA n).1) fun _ => Ici 1)
    (hzero : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M)
      (h : H.IsFlowLine p q w) (S : Finset ℝ) (ℓ : ℝ → ℕ), StrictMono χ ∧
      p ∈ criticalSet P π ∧ q ∈ criticalSet P' π' ∧
      IsContinuationBubbleLimit H (fun k => A (φ (χ k))) (fun _ => (hA _).1) w h.1 S ℓ)
    {B : ℕ → List (Fin 3) → ℝ}
    (hjets : ∀ n t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
      (formVelocity^[k] (fun r => gaugeTransform e h (fixedComponents e H.frame (A n) r)) s i) x‖ ≤
        B k u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
        C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))) := by
  have hbc : ∀ n, IsConnection (gaugeTransform e' (g n) b) := fun n =>
    isConnection_gaugeTransform e' (hg n) hb.1
  have hend := fun n => isEndedSolution_of_isFlowLine H (hA n) (hbc n)
  obtain ⟨φ, c, hφ, hc, hslow⟩ := exists_subseq_slow_outside hinv hinv' hone hone' hend
    (hbefore.comp strictMono_id fun _ => Iic_subset_Iic.2 (by norm_num)) hafter
    (fun _ => ha.1) hbc ha hb (fun _ => rfl)
    (fun n => GaugeSpace.point_gaugeTransform hb.1 (hg n)) hN hN2 fun ψ hψ => by
      obtain ⟨χ, p, q, w, hw, S, ℓ, hχ, hp, hq, hl⟩ := hzero ψ hψ
      obtain ⟨R, -, hl'⟩ := hl.exists_isOuterLimit
      exact ⟨χ, p, q, w, isEndedSolution_of_isFlowLine H hw hq.1, R, _, hχ,
        Finset.sum_nonneg fun r _ => Nat.cast_nonneg _, hp, hq, hnonneg p hp q hq w hw, hl'⟩
  have hF : IsSmoothFramePath e H.frame := ⟨H.smooth_frame, contMDiff_transition_from_frame H⟩
  have hFl : ∀ t < -(1 : ℝ), H.frame t = e := fun t ht => H.frame_left t (by linarith)
  have hFr : ∀ t > (1 : ℝ), H.frame t = e' := fun t ht => H.frame_right t ht.le
  obtain ⟨δ, hδ, ε, hε, hK⟩ := exists_velocity_le_of_slow_outside hgap hgap' hF hFl hFr B
  obtain ⟨T, hT⟩ := hslow ε hε
  obtain ⟨K, hK⟩ := hK T
  obtain ⟨C, hC⟩ := exists_jets_decay_of_fixedComponents hF hFl hFr ha.1 B hδ K
  have hδ' : 0 < δ / 12 := by positivity
  have hev : ∀ᶠ n in atTop, ∀ j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
        C j w * (Real.exp (-(δ / 12) * |t - c n|) + Real.exp (-(δ / 12) * |t|)) := by
    refine hT.mono fun n hn => ?_
    have hv := fun t i x => hK (A (φ n)) _ _ (hend (φ n)) (hjets (φ n)) (c n) hn.1 hn.2 t i x
    rcases le_total (c n) 0 with h0 | h0
    · simpa only [sub_zero] using hC (A (φ n)) (hA _).2.1 (hA _).1 (hA _).2.2.2.1 (hjets (φ n))
        (c n) 0 h0 (Or.inr rfl) (by simpa only [sub_zero] using hv)
    · intro j w t i x
      rw [add_comm (Real.exp (-(δ / 12) * |t - c n|))]
      simpa only [sub_zero] using hC (A (φ n)) (hA _).2.1 (hA _).1 (hA _).2.2.2.1 (hjets (φ n))
        0 (c n) h0 (Or.inl rfl) (fun t i x => (hv t i x).trans_eq (by rw [sub_zero, add_comm]))
        j w t i x
  rcases hc with hc | hc | hc
  · obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
    refine ⟨fun n => φ (n₀ + n), hφ.comp fun _ _ h => Nat.add_lt_add_left h n₀, δ / 12, hδ',
      fun j w => C j w * 2, Or.inl fun n j w t i x =>
        (hn₀ _ (Nat.le_add_right n₀ n) j w t i x).trans_eq ?_⟩
    rw [hc, sub_zero]
    ring
  · obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and (hc.eventually (eventually_le_atBot 0)))
    refine ⟨fun n => φ (n₀ + n), hφ.comp fun _ _ h => Nat.add_lt_add_left h n₀, δ / 12, hδ', C,
      Or.inr ⟨fun n => -c (n₀ + n), fun n => neg_nonneg.2 (hn₀ _ (Nat.le_add_right n₀ n)).2,
        tendsto_neg_atBot_atTop.comp (hc.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n n₀)
          tendsto_id)), Or.inl fun n j w t i x => ?_⟩⟩
    simpa only [← sub_eq_add_neg] using (hn₀ _ (Nat.le_add_right n₀ n)).1 j w t i x
  · obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and (hc.eventually (eventually_ge_atTop 0)))
    refine ⟨fun n => φ (n₀ + n), hφ.comp fun _ _ h => Nat.add_lt_add_left h n₀, δ / 12, hδ', C,
      Or.inr ⟨fun n => c (n₀ + n), fun n => (hn₀ _ (Nat.le_add_right n₀ n)).2,
        hc.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n n₀) tendsto_id),
        Or.inr fun n j w t i x => ?_⟩⟩
    rw [add_comm (Real.exp (-(δ / 12) * |t|))]
    exact (hn₀ _ (Nat.le_add_right n₀ n)).1 j w t i x

end FarTopology.InstantonClosed

end
