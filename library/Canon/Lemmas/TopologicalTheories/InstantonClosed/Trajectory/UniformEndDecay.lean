/-
Decay at the ends with constants that do not depend on the path.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.EndClass

/-!
# Uniform decay at an end

Let a path solve the flow equation on a half line, approach a connection with a gap exponentially
and have, near each time, all derivatives bounded in some gauge.  If its velocity there is small
enough it stays near the connection, so all derivatives of the velocity decay exponentially, and
those of the connections are bounded, with constants that depend on the bounds alone: the
bootstrap starts at the limit.  On intervals of bounded length the bounds spread from one end.

## Main results

* `FarTopology.InstantonClosed.exists_radius_stays_near`: a slow solution stays near.
* `FarTopology.InstantonClosed.exists_uniform_decay_atBot`, `exists_uniform_decay_atTop`: uniform
  decay at an end.
* `FarTopology.InstantonClosed.exists_jets_bound_Icc`: uniform bounds on intervals.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- Near an end the path is uniformly near a connection approached exponentially. -/
theorem eventually_norm_sub_le_of_isExpSmall {A : ℝ → Form M} {γ : Form M} {S : Set ℝ}
    {l : Filter ℝ} (hS : S ∈ l) (habs : Tendsto (fun t : ℝ => |t|) l atTop)
    (h : IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), A t - γ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ i x, ‖A t i x - γ i x‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨D, hD⟩ := h 0 []
  have hlim : Tendsto (fun t : ℝ => D * Real.exp (-δ * |t|)) l (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (habs.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul D
  filter_upwards [hS, hlim.eventually (eventually_le_nhds hε)] with t ht he i x
  exact ((hD t ht x).2 i).trans he

variable [T2Space M]

omit [T2Space M] in
/-- The energy density of a slow path. -/
theorem exists_l2Inner_le_sq (e : OrientedFrame o) : ∃ V : ℝ, 0 ≤ V ∧
    ∀ (b : Form M) (r : ℝ), 0 ≤ r → (∀ i x, ‖b i x‖ ≤ r) → l2Inner e b b ≤ V * r ^ 2 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  exact ⟨3 * (Manifold.frameVolume e.toFun).real univ, by positivity, fun b r hr hb =>
    ((le_abs_self _).trans (abs_l2Inner_le hr hb hb)).trans_eq (by ring)⟩

variable {P : PerturbationFamily e} {π : P.Element}

/-- **A slow solution stays near a connection with a gap**: if it is once near enough and its
speed is small, with the supremum of the velocity bounded by its square mean. -/
theorem exists_radius_stays_near {γ : Form M} {C₀ : ℝ} (hγ : IsConnection γ) (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C₀ * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    (K : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ ε > 0, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ c d,
      (∀ t ∈ Icc c d, formVelocity A t = vectorField P π (A t)) →
      (∀ t ∈ Icc c d, ∀ i x, ‖formVelocity A t i x‖ ^ 12 ≤
        K * l2Inner e (formVelocity A t) (formVelocity A t)) →
      (∀ t ∈ Icc c d, ∀ i x, ‖formVelocity A t i x‖ ≤ ε) →
      ∀ t₀ ∈ Icc c d, (∀ i x, ‖A t₀ i x - γ i x‖ ≤ ε) →
        ∀ q ∈ Icc c d, ∀ i x, ‖A q i x - γ i x‖ ≤ R ∧ ‖formVelocity A q i x‖ ≤ R := by
  obtain ⟨R₁, hR₁, hmove⟩ := exists_radius_moves_little (P := P) hγ hC₀ hgap K
  set ρ := min R R₁
  have hρ : 0 < ρ := lt_min hR hR₁
  obtain ⟨ε₁, hε₁, hmove⟩ := hmove (ρ / 4) (by positivity)
  obtain ⟨V, hV, hV'⟩ := exists_l2Inner_le_sq (M := M) e
  set ε := min (min (ρ / 4) 1) (ε₁ / (V + 1))
  have hε : 0 < ε := lt_min (lt_min (by positivity) one_pos) (by positivity)
  have hερ : ε ≤ ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hεV : V * ε ^ 2 ≤ ε₁ := by
    have h1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : ε * (V + 1) ≤ ε₁ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hV hε.le)]
  refine ⟨ε, hε, fun A hA hA' c d hflow hsup hslow t₀ ht₀ hnear₀ => ?_⟩
  have hstay : ∀ m : ℕ, ∀ q ∈ Icc c d, |q - t₀| ≤ m / 2 → ∀ i x, ‖A q i x - γ i x‖ ≤ ρ / 2 := by
    intro m
    induction m with
    | zero =>
      intro q _ hqm i x
      obtain rfl : q = t₀ := sub_eq_zero.1 (abs_nonpos_iff.1 (by simpa using hqm))
      exact (hnear₀ i x).trans (by linarith)
    | succ m ih =>
      intro q hq hqm i x
      set p' := max c (t₀ - ((m + 1 : ℕ) : ℝ) / 2)
      set q' := min d (t₀ + ((m + 1 : ℕ) : ℝ) / 2)
      have hsub : Icc p' q' ⊆ Icc c d := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
      have hm : (0 : ℝ) ≤ m / 2 := by positivity
      have hcast : ((m + 1 : ℕ) : ℝ) / 2 = m / 2 + 1 / 2 := by push_cast; ring
      have hnear : ∀ s ∈ Icc p' q', ∀ i x,
          ‖A s i x - γ i x‖ ≤ R₁ ∧ ‖formVelocity A s i x‖ ≤ R₁ := by
        intro s hs i x
        refine ⟨le_trans ?_ (min_le_right R R₁),
          (hslow s (hsub hs) i x).trans (le_trans (by linarith) (min_le_right R R₁))⟩
        rcases le_or_gt |s - t₀| (m / 2) with h | h
        · exact (ih s (hsub hs) h i x).trans (by linarith)
        have h1 := le_max_right c (t₀ - ((m + 1 : ℕ) : ℝ) / 2)
        have h2 := min_le_right d (t₀ + ((m + 1 : ℕ) : ℝ) / 2)
        rcases lt_abs.1 h with h | h
        · have hl : t₀ + m / 2 ∈ Icc c d := ⟨by linarith [ht₀.1], by linarith [(hsub hs).2]⟩
          have h3 := norm_sub_le_of_speed hA (show t₀ + m / 2 ≤ s by linarith) (i := i) (x := x)
            fun r hr => hslow r ⟨hl.1.trans hr.1, hr.2.trans (hsub hs).2⟩ i x
          have h4 := ih (t₀ + m / 2) hl (by rw [add_sub_cancel_left, abs_of_nonneg hm]) i x
          have h5 := norm_sub_le_norm_sub_add_norm_sub (A s i x) (A (t₀ + m / 2) i x) (γ i x)
          have h6 : ε * (s - (t₀ + m / 2)) ≤ ρ / 8 := by nlinarith [hs.2]
          linarith
        · have hl : t₀ - m / 2 ∈ Icc c d := ⟨by linarith [(hsub hs).1], by linarith [ht₀.2]⟩
          have h3 := norm_sub_le_of_speed hA (show s ≤ t₀ - m / 2 by linarith) (i := i) (x := x)
            fun r hr => hslow r ⟨(hsub hs).1.trans hr.1, hr.2.trans hl.2⟩ i x
          rw [norm_sub_rev] at h3
          have h4 := ih (t₀ - m / 2) hl
            (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hm]) i x
          have h5 := norm_sub_le_norm_sub_add_norm_sub (A s i x) (A (t₀ - m / 2) i x) (γ i x)
          have h6 : ε * (t₀ - m / 2 - s) ≤ ρ / 8 := by nlinarith [hs.1]
          linarith
      have h := hmove A hA hA' p' q' (fun s hs => hflow s (hsub hs)) hnear
        (fun s hs => hsup s (hsub hs))
        (fun s hs => (hV' _ ε hε.le (hslow s (hsub hs))).trans hεV) t₀
        ⟨max_le ht₀.1 (sub_le_self _ (by positivity)),
          le_min ht₀.2 (le_add_of_nonneg_right (by positivity))⟩ q
        ⟨max_le hq.1 (by linarith [(abs_le.1 hqm).1]),
          le_min hq.2 (by linarith [(abs_le.1 hqm).2])⟩ i x
      linarith [norm_sub_le_norm_sub_add_norm_sub (A q i x) (A t₀ i x) (γ i x), hnear₀ i x]
  intro q hq i x
  have hρR : ρ ≤ R := min_le_left _ _
  exact ⟨(hstay ⌈2 * |q - t₀|⌉₊ q hq (by linarith [Nat.le_ceil (2 * |q - t₀|)]) i x).trans
    (by linarith), (hslow q hq i x).trans (by linarith)⟩

variable [ConnectedSpace M]

omit [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives of a connection along each word are bounded. -/
theorem exists_norm_iteratedDeriv_connection_le (e : OrientedFrame o) {γ : Form M}
    (hγ : IsConnection γ) (w : List (Fin 3)) :
    ∃ G, ∀ i x, ‖e.iteratedDeriv w (γ i) x‖ ≤ G := by
  choose G hG using fun i : Fin 3 => isCompact_univ.exists_bound_of_continuousOn
    (e.contMDiff_iteratedDeriv w (hγ i).1).continuous.continuousOn
  exact ⟨∑ i, |G i|, fun i x => ((hG i x trivial).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |G i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))⟩

/-- One order more of the velocity in the given gauge, from a gauge with all orders. -/
theorem exists_step_of_windows (e : OrientedFrame o) (B : ℕ → List (Fin 3) → ℝ) (n : ℕ) (R : ℝ)
    {H : ℝ} (hH : 0 ≤ H) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ t E : ℝ, 0 < E → E ≤ 1 →
        (∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
          (formVelocity^[k] (fun r => gaugeTransform e h (A r)) s i) x‖ ≤ B k u) →
        (∀ v : List (Fin 3), v.length ≤ n → ∀ i x, ‖e.iteratedDeriv v (A t i) x‖ ≤ R) →
        (∀ s ∈ Icc t (t + 1), l2Inner e (formVelocity A s) (formVelocity A s) ≤ H * E ^ 24) →
          ∀ w : List (Fin 3), w.length ≤ n + 1 → ∀ i x,
            ‖e.iteratedDeriv w (formVelocity^[k + 1] A t i) x‖ ≤ C * E := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_iteratedDeriv_velocity_gauge_le e B n R (H := H) (K := 1) hH zero_le_one k
  refine ⟨C, hC0, fun A hA hA' t E hE hE1 ⟨h, hh, hB⟩ hR hmean => ?_⟩
  have hone : (fun _ : M => (1 : ℍ[ℝ])) ∈ gaugeGroup M :=
    ⟨contMDiff_const, fun _ => norm_one⟩
  have := hC A hA hA' _ hone h hh t E hE hE1 (by simpa only [gaugeTransform_const_one] using hR)
    hB hmean
  simpa only [gaugeTransform_const_one] using this

/-- **Uniform decay at minus infinity.**  The rate depends on the connection at the end alone, the
smallness of the velocity and the constants on the bounds in local gauges alone. -/
theorem exists_uniform_decay_atBot {γ : Form M} {C₀ : ℝ} (hγ : IsConnection γ) (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C₀ * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ δ > 0, ∀ B : ℕ → List (Fin 3) → ℝ, ∃ ε > 0, ∀ j w, ∃ C : ℝ, ∀ A : ℝ → Form M,
      IsSmoothPath A → (∀ t, IsConnection (A t)) →
      IsExpSmall e (Iic 0) (fun t => ((0 : M → ℍ[ℝ]), A t - γ)) → ∀ b,
      (∀ t ≤ b, formVelocity A t = vectorField P π (A t)) →
      (∀ t ≤ b, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (A r)) s i) x‖ ≤ B k u) →
      (∀ t ≤ b, ∀ i x, ‖formVelocity A t i x‖ ≤ ε) → ∀ t ≤ b - 1, ∀ i x,
        ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤
            C * Real.exp (-δ * (b - 1 - t)) ∧
          ‖e.iteratedDeriv w (A t i) x‖ ≤ C := by
  obtain ⟨R, hR, r, hr, hdec⟩ := exists_decay_atBot_near hγ hC₀ hgap
  obtain ⟨V, hV, hV'⟩ := exists_l2Inner_le_sq (M := M) e
  obtain ⟨G, hG⟩ := exists_norm_connection_le hγ
  refine ⟨r / 24, by positivity, fun B => ?_⟩
  obtain ⟨L, hL⟩ := exists_velocity_le_of_gauge (e := e) B
  obtain ⟨K, -, hK⟩ := exists_norm_pow_twelve_le e L
  obtain ⟨ε, hε, hstay⟩ := exists_radius_stays_near (P := P) hγ hC₀ hgap K hR
  refine ⟨ε, hε, ?_⟩
  set ι := {p : (ℝ → Form M) × ℝ // IsSmoothPath p.1 ∧ (∀ t, IsConnection (p.1 t)) ∧
    IsExpSmall e (Iic 0) (fun t => ((0 : M → ℍ[ℝ]), p.1 t - γ)) ∧
    (∀ t ≤ p.2, formVelocity p.1 t = vectorField P π (p.1 t)) ∧
    (∀ t ≤ p.2, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
      (formVelocity^[k] (fun r => gaugeTransform e h (p.1 r)) s i) x‖ ≤ B k u) ∧
    ∀ t ≤ p.2, ∀ i x, ‖formVelocity p.1 t i x‖ ≤ ε}
  -- the paths stay near
  have hall : ∀ a : ι, ∀ t ≤ a.1.2, ∀ i x,
      ‖a.1.1 t i x - γ i x‖ ≤ R ∧ ‖formVelocity a.1.1 t i x‖ ≤ R := by
    rintro ⟨⟨A, b⟩, hA, hA', hend, hflow, hwin, hslow⟩ t ht
    obtain ⟨p, hp, hpt⟩ := ((eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0)
      tendsto_abs_atBot_atTop hend hε).and (eventually_le_atBot t)).exists
    refine hstay A hA hA' p b (fun s hs => hflow s hs.2) (fun s hs => ?_)
      (fun s hs => hslow s hs.2) p ⟨le_rfl, hpt.trans ht⟩ hp t ⟨hpt, ht⟩
    obtain ⟨h, hh, hB⟩ := hwin s hs.2
    obtain ⟨h1, -, h3⟩ := hL A hA h hh s (hB s ⟨le_rfl, (lt_add_one s).le⟩)
    exact hK (A s) _ (hA' s) (isConnection_formVelocity hA hA' s) h1 h3
  refine And.elim ?_ (exists_jets_bound_of_step (e := e) (A := fun a : ι => a.1.1)
    (S := fun a => Iic (a.1.2 - 1))
    (E := fun a t => Real.exp (-(r / 24) * (a.1.2 - 1 - t))) (R := R + G)
    (fun a t ht i x => (norm_le_norm_add_norm_sub' _ (γ i x)).trans
      (by linarith [(hall a t (le_trans ht (sub_le_self _ zero_le_one)) i x).1, hG i x]))
    (fun w C => ?_) fun n R' k => ?_)
  · intro hjets hvel j w
    obtain ⟨C₁, hC₁⟩ := hjets w
    obtain ⟨C₂, hC₂⟩ := hvel j w
    refine ⟨max C₁ C₂, fun A hA hA' hend b hflow hwin hslow t ht i x => ?_⟩
    exact ⟨(hC₂ ⟨(A, b), hA, hA', hend, hflow, hwin, hslow⟩ t ht i x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le),
      (hC₁ ⟨(A, b), hA, hA', hend, hflow, hwin, hslow⟩ t ht i x).trans (le_max_left _ _)⟩
  · -- from the limit
    obtain ⟨Gw, hGw⟩ := exists_norm_iteratedDeriv_connection_le e hγ w
    refine ⟨Gw + |C| * (24 / r), ?_⟩
    rintro ⟨⟨A, b⟩, hA, hA', hend, _⟩ hb t (ht : t ≤ b - 1) i x
    have hlim := ((tendsto_iteratedDeriv_of_isExpSmall (e := e) (s := id) (S := Iic 0)
      (fun t i => contMDiff_slice (hA i) t) hγ (Iic_mem_atBot 0)
      tendsto_abs_atBot_atTop hend w i x).const_sub (e.iteratedDeriv w (A t i) x)).norm
    have h : ‖e.iteratedDeriv w (A t i) x - e.iteratedDeriv w (γ i) x‖ ≤ |C| * (24 / r) := by
      refine le_of_tendsto hlim ((eventually_le_atBot t).mono fun p hp => ?_)
      refine (norm_sub_le_of_exp_speed (κ := r / 24) (s₀ := b - 1) (C := |C|) (by positivity) hp
        (fun s _ => hasDerivAt_iteratedDeriv_family e (hA i) w s x) fun s hs => ?_).trans ?_
      · refine ((hb s (hs.2.trans ht) i x).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (Real.exp_pos _).le)).trans_eq (by ring_nf)
      · refine le_of_le_of_eq (mul_le_of_le_one_right (by positivity) ?_) (by field_simp)
        have : Real.exp (r / 24 * (t - (b - 1))) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        linarith [Real.exp_pos (r / 24 * (p - (b - 1)))]
    linarith [norm_le_norm_add_norm_sub' (e.iteratedDeriv w (A t i) x)
      (e.iteratedDeriv w (γ i) x), hGw i x]
  · obtain ⟨C, -, hC⟩ := exists_step_of_windows (M := M) e B n R' (H := V * R ^ 2) (by positivity) k
    refine ⟨C, ?_⟩
    rintro ⟨⟨A, b⟩, hA, hA', hend, hflow, hwin, hslow⟩ t (ht : t ≤ b - 1) hbd
    have hnear := hall ⟨(A, b), hA, hA', hend, hflow, hwin, hslow⟩
    refine hC A hA hA' t _ (Real.exp_pos _) (Real.exp_le_one_iff.2 (by nlinarith))
      (hwin t (by linarith)) hbd fun s hs => ?_
    rw [← exp_neg_eq_pow]
    have hsb : s ∈ Iic b := mem_Iic.2 (by linarith [hs.2])
    refine (hdec A hA hA' b (fun q hq => hflow q (le_of_lt hq)) (fun q hq => hnear q hq)
      s hsb).trans (mul_le_mul (hV' _ R hR.le fun i x => (hnear b le_rfl i x).2)
        (Real.exp_le_exp.2 (by nlinarith [hs.2])) (Real.exp_pos _).le (by positivity))

/-- **Uniform decay at plus infinity.** -/
theorem exists_uniform_decay_atTop {γ : Form M} {C₀ : ℝ} (hγ : IsConnection γ) (hC₀ : 0 < C₀)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C₀ * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ δ > 0, ∀ B : ℕ → List (Fin 3) → ℝ, ∃ ε > 0, ∀ j w, ∃ C : ℝ, ∀ A : ℝ → Form M,
      IsSmoothPath A → (∀ t, IsConnection (A t)) →
      IsExpSmall e (Ici 0) (fun t => ((0 : M → ℍ[ℝ]), A t - γ)) → ∀ a,
      (∀ t ≥ a, formVelocity A t = vectorField P π (A t)) →
      (∀ t ≥ a, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (A r)) s i) x‖ ≤ B k u) →
      (∀ t ≥ a, ∀ i x, ‖formVelocity A t i x‖ ≤ ε) → ∀ t ≥ a, ∀ i x,
        ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤ C * Real.exp (-δ * (t - a)) ∧
          ‖e.iteratedDeriv w (A t i) x‖ ≤ C := by
  obtain ⟨R, hR, r, hr, hdec⟩ := exists_decay_atTop_near hγ hC₀ hgap
  obtain ⟨V, hV, hV'⟩ := exists_l2Inner_le_sq (M := M) e
  obtain ⟨G, hG⟩ := exists_norm_connection_le hγ
  refine ⟨r / 24, by positivity, fun B => ?_⟩
  obtain ⟨L, hL⟩ := exists_velocity_le_of_gauge (e := e) B
  obtain ⟨K, -, hK⟩ := exists_norm_pow_twelve_le e L
  obtain ⟨ε, hε, hstay⟩ := exists_radius_stays_near (P := P) hγ hC₀ hgap K hR
  refine ⟨ε, hε, ?_⟩
  set ι := {p : (ℝ → Form M) × ℝ // IsSmoothPath p.1 ∧ (∀ t, IsConnection (p.1 t)) ∧
    IsExpSmall e (Ici 0) (fun t => ((0 : M → ℍ[ℝ]), p.1 t - γ)) ∧
    (∀ t ≥ p.2, formVelocity p.1 t = vectorField P π (p.1 t)) ∧
    (∀ t ≥ p.2, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
      (formVelocity^[k] (fun r => gaugeTransform e h (p.1 r)) s i) x‖ ≤ B k u) ∧
    ∀ t ≥ p.2, ∀ i x, ‖formVelocity p.1 t i x‖ ≤ ε}
  have hall : ∀ a : ι, ∀ t ≥ a.1.2, ∀ i x,
      ‖a.1.1 t i x - γ i x‖ ≤ R ∧ ‖formVelocity a.1.1 t i x‖ ≤ R := by
    rintro ⟨⟨A, a⟩, hA, hA', hend, hflow, hwin, hslow⟩ t ht
    obtain ⟨p, hp, hpt⟩ := ((eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop hend hε).and (eventually_ge_atTop t)).exists
    refine hstay A hA hA' a p (fun s hs => hflow s hs.1) (fun s hs => ?_)
      (fun s hs => hslow s hs.1) p ⟨ht.trans hpt, le_rfl⟩ hp t ⟨ht, hpt⟩
    obtain ⟨h, hh, hB⟩ := hwin s hs.1
    obtain ⟨h1, -, h3⟩ := hL A hA h hh s (hB s ⟨le_rfl, (lt_add_one s).le⟩)
    exact hK (A s) _ (hA' s) (isConnection_formVelocity hA hA' s) h1 h3
  refine And.elim ?_ (exists_jets_bound_of_step (e := e) (A := fun a : ι => a.1.1)
    (S := fun a => Ici a.1.2) (E := fun a t => Real.exp (-(r / 24) * (t - a.1.2))) (R := R + G)
    (fun a t ht i x => (norm_le_norm_add_norm_sub' _ (γ i x)).trans
      (by linarith [(hall a t ht i x).1, hG i x]))
    (fun w C => ?_) fun n R' k => ?_)
  · intro hjets hvel j w
    obtain ⟨C₁, hC₁⟩ := hjets w
    obtain ⟨C₂, hC₂⟩ := hvel j w
    refine ⟨max C₁ C₂, fun A hA hA' hend a hflow hwin hslow t ht i x => ?_⟩
    exact ⟨(hC₂ ⟨(A, a), hA, hA', hend, hflow, hwin, hslow⟩ t ht i x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le),
      (hC₁ ⟨(A, a), hA, hA', hend, hflow, hwin, hslow⟩ t ht i x).trans (le_max_left _ _)⟩
  · obtain ⟨Gw, hGw⟩ := exists_norm_iteratedDeriv_connection_le e hγ w
    refine ⟨Gw + |C| * (24 / r), ?_⟩
    rintro ⟨⟨A, a⟩, hA, hA', hend, _⟩ hb t (ht : a ≤ t) i x
    have hlim := ((tendsto_iteratedDeriv_of_isExpSmall (e := e) (s := id) (S := Ici 0)
      (fun t i => contMDiff_slice (hA i) t) hγ (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop hend w i x).sub_const (e.iteratedDeriv w (A t i) x)).norm
    have h : ‖e.iteratedDeriv w (γ i) x - e.iteratedDeriv w (A t i) x‖ ≤ |C| * (24 / r) := by
      refine le_of_tendsto hlim ((eventually_ge_atTop t).mono fun p hp => ?_)
      refine (norm_sub_le_of_exp_speed (κ := -(r / 24)) (s₀ := a) (C := |C|)
        (neg_ne_zero.2 (by positivity)) hp
        (fun s _ => hasDerivAt_iteratedDeriv_family e (hA i) w s x) fun s hs => ?_).trans ?_
      · exact (hb s (ht.trans hs.1) i x).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (Real.exp_pos _).le)
      · rw [div_neg, neg_mul, ← mul_neg, neg_sub]
        refine le_of_le_of_eq (mul_le_of_le_one_right (by positivity) ?_) (by field_simp)
        have : Real.exp (-(r / 24) * (t - a)) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        linarith [Real.exp_pos (-(r / 24) * (p - a))]
    linarith [norm_le_norm_add_norm_sub (e.iteratedDeriv w (γ i) x)
      (e.iteratedDeriv w (A t i) x), hGw i x]
  · obtain ⟨C, -, hC⟩ := exists_step_of_windows (M := M) e B n R' (H := V * R ^ 2) (by positivity) k
    refine ⟨C, ?_⟩
    rintro ⟨⟨A, a⟩, hA, hA', hend, hflow, hwin, hslow⟩ t (ht : a ≤ t) hbd
    have hnear := hall ⟨(A, a), hA, hA', hend, hflow, hwin, hslow⟩
    refine hC A hA hA' t _ (Real.exp_pos _) (Real.exp_le_one_iff.2 (by nlinarith))
      (hwin t ht) hbd fun s hs => ?_
    rw [← exp_neg_eq_pow]
    have hsa : s ∈ Ici a := le_trans ht hs.1
    refine (hdec A hA hA' a (fun q hq => hflow q (le_of_lt hq)) (fun q hq => hnear q hq)
      s hsa).trans (mul_le_mul (hV' _ R hR.le fun i x => (hnear a le_rfl i x).2)
        (Real.exp_le_exp.2 (by nlinarith [hs.1])) (Real.exp_pos _).le (by positivity))

/-- **Uniform bounds on an interval**: bounds at its left end and in local gauges near each of its
times bound all derivatives, by constants that depend on the bounds and the length alone. -/
theorem exists_jets_bound_Icc (e : OrientedFrame o) (B : ℕ → List (Fin 3) → ℝ) (L : ℝ)
    (G : List (Fin 3) → ℝ) (j : ℕ) (w : List (Fin 3)) :
    ∃ C : ℝ, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ c d, d - c ≤ L →
      (∀ t ∈ Icc c d, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (A r)) s i) x‖ ≤ B k u) →
      (∀ v i x, ‖e.iteratedDeriv v (A c i) x‖ ≤ G v) →
        ∀ t ∈ Icc c d, ∀ i x, ‖e.iteratedDeriv w (formVelocity^[j] A t i) x‖ ≤ C := by
  obtain ⟨V, hV, hV'⟩ := exists_l2Inner_le_sq (M := M) e
  obtain ⟨L₁, hL₁⟩ := exists_velocity_le_of_gauge (e := e) B
  set ι := {p : (ℝ → Form M) × ℝ × ℝ // IsSmoothPath p.1 ∧ (∀ t, IsConnection (p.1 t)) ∧
    p.2.2 - p.2.1 ≤ L ∧
    (∀ t ∈ Icc p.2.1 p.2.2, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x,
      ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (p.1 r)) s i) x‖ ≤ B k u) ∧
    ∀ v i x, ‖e.iteratedDeriv v (p.1 p.2.1 i) x‖ ≤ G v}
  refine And.elim ?_ (exists_jets_bound_of_step (e := e) (A := fun a : ι => a.1.1)
    (S := fun a => Icc a.1.2.1 a.1.2.2) (E := fun _ _ => (1 : ℝ)) (R := G [] + |L₁| * L)
    (fun a t ht i x => ?_) (fun v C => ⟨G v + |C| * L, ?_⟩) fun n R' k => ?_)
  · intro hjets hvel
    cases j with
    | zero =>
      exact (hjets w).imp fun C hC A hA hA' c d hcd hwin hG =>
        hC ⟨(A, c, d), hA, hA', hcd, hwin, hG⟩
    | succ j =>
      exact (hvel j w).imp fun C hC A hA hA' c d hcd hwin hG t ht i x =>
        (hC ⟨(A, c, d), hA, hA', hcd, hwin, hG⟩ t ht i x).trans_eq (mul_one C)
  · obtain ⟨⟨A, c, d⟩, hA, hA', hcd, hwin, hG⟩ := a
    have h1 := norm_sub_le_of_speed hA ht.1 (i := i) (x := x) (R := |L₁|) fun s hs => by
      obtain ⟨h, hh, hB⟩ := hwin s ⟨hs.1, hs.2.trans ht.2⟩
      exact ((hL₁ A hA h hh s (hB s ⟨le_rfl, (lt_add_one s).le⟩)).1 i x).trans (le_abs_self _)
    have h2 : ‖A c i x‖ ≤ G [] := hG [] i x
    have h3 := mul_le_mul_of_nonneg_left (show t - c ≤ L by linarith [ht.2]) (abs_nonneg L₁)
    linarith [norm_le_norm_add_norm_sub' (A t i x) (A c i x)]
  · rintro ⟨⟨A, c, d⟩, hA, hA', hcd, _, hG⟩ hb t ht i x
    have h1 : ‖e.iteratedDeriv v (A t i) x - e.iteratedDeriv v (A c i) x‖ ≤ |C| * (t - c) := by
      have h := (convex_Icc c t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => e.iteratedDeriv v (A s i) x)
        (fun s _ => (hasDerivAt_iteratedDeriv_family e (hA i) v s x).hasDerivWithinAt)
        (fun s hs => ((hb s ⟨hs.1, hs.2.trans ht.2⟩ i x).trans_eq (mul_one C)).trans
          (le_abs_self C)) (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1)] at h
    have h3 := mul_le_mul_of_nonneg_left (show t - c ≤ L by linarith [ht.2]) (abs_nonneg C)
    linarith [norm_le_norm_add_norm_sub' (e.iteratedDeriv v (A t i) x)
      (e.iteratedDeriv v (A c i) x), hG v i x]
  · obtain ⟨C, -, hC⟩ := exists_step_of_windows (M := M) e B n R' (H := V * |B 1 []| ^ 2)
      (by positivity) k
    refine ⟨C, ?_⟩
    rintro ⟨⟨A, c, d⟩, hA, hA', hcd, hwin, hG⟩ t ht hbd w hw i x
    obtain ⟨h, hh, hB⟩ := hwin t ht
    refine hC A hA hA' t 1 one_pos le_rfl ⟨h, hh, hB⟩ hbd (fun s hs => ?_) w hw i x
    rw [one_pow, mul_one]
    refine hV' _ _ (abs_nonneg _) fun i x => ?_
    have h1 := hB s hs 1 [] i x
    rw [show (1 : ℕ) = 0 + 1 from rfl, formVelocity_iterate_gaugeTransform (e := e) hA hh 0] at h1
    exact le_trans (by simpa [OrientedFrame.iteratedDeriv, norm_star_mul_mul hh] using h1)
      (le_abs_self _)

end FarTopology.InstantonClosed

end
