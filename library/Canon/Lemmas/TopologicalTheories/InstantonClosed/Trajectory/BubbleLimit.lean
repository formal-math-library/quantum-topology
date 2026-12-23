/-
Sequences of solutions with bounded energy have bubbled limits.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BadTimes
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BoundedLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.Bubbles
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.LocalLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityMeanValue

/-!
# Bubbled limits

Let paths that eventually solve the flow equation on each interval of times have bounded energy.
A subsequence has finitely many bad times, off which small energy bounds the velocity, so it has a
piecewise limit.  The limit is a solution of finite energy on the whole line, so its velocity is
bounded, and with jet bounds in local gauges it runs between critical points.  It is then a bubbled
limit.

## Main results

* `FarTopology.InstantonClosed.exists_velocity_le_of_small`: small energy on a window bounds the
  velocity at its middle.
* `FarTopology.InstantonClosed.exists_isBubbleLimit`: a subsequence has a bubbled limit.
* `FarTopology.InstantonClosed.hasBubbleLimits_segments`: segments of bounded drop have them.
* `FarTopology.InstantonClosed.hasBubbleLimits_of_isFlowLine`: trajectories of bounded drop have
  bubbled limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  (P : PerturbationFamily e) (π : P.Element)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A time off a finite set is the middle of an interval off it. -/
theorem exists_Icc_disjoint {S : Finset ℝ} {t : ℝ} (ht : t ∉ S) :
    ∃ η > 0, Disjoint (Icc (t - η) (t + η)) (S : Set ℝ) := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 S.finite_toSet.isClosed.isOpen_compl t ht
  refine ⟨η / 2, half_pos hη, disjoint_left.2 fun s hs hsS => hball ?_ hsS⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- What holds eventually on intervals around all times off a finite set holds eventually on
compact sets off it. -/
theorem eventually_forall_of_intervals {S : Finset ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hd : Disjoint K (S : Set ℝ)) {q : ℕ → ℝ → Prop}
    (h : ∀ t, ∀ η > 0, Disjoint (Icc (t - η) (t + η)) (S : Set ℝ) →
      ∀ᶠ n in atTop, ∀ s ∈ Icc (t - η) (t + η), q n s) :
    ∀ᶠ n in atTop, ∀ s ∈ K, q n s := by
  refine hK.induction_on (p := fun L => ∀ᶠ n in atTop, ∀ s ∈ L, q n s) (.of_forall fun _ s hs =>
    absurd hs (notMem_empty s)) (fun L L' hL hL' => hL'.mono fun n hn s hs => hn s (hL hs))
    (fun L L' hL hL' => by
      filter_upwards [hL, hL'] with n hn hn' s hs using hs.elim (hn s) (hn' s)) fun t ht => ?_
  obtain ⟨η, hη, hdis⟩ := exists_Icc_disjoint (disjoint_left.1 hd ht)
  exact ⟨Icc (t - η) (t + η), mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)),
    h t η hη hdis⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Velocities bounded eventually on intervals off a finite set are bounded eventually on compact
sets off it. -/
theorem exists_bound_of_intervals {S : Finset ℝ} {v : ℕ → ℝ → Form M}
    (h : ∀ t, ∀ η > 0, Disjoint (Icc (t - η) (t + η)) (S : Set ℝ) →
      ∃ C, ∀ᶠ n in atTop, ∀ s ∈ Icc (t - η) (t + η), ∀ i x, ‖v n s i x‖ ≤ C)
    {K : Set ℝ} (hK : IsCompact K) (hd : Disjoint K (S : Set ℝ)) :
    ∃ C, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ i x, ‖v n t i x‖ ≤ C := by
  refine hK.induction_on (p := fun L => ∃ C, ∀ᶠ n in atTop, ∀ t ∈ L, ∀ i x, ‖v n t i x‖ ≤ C)
    ⟨0, .of_forall fun _ t ht => absurd ht (notMem_empty t)⟩
    (fun L L' hL ⟨C, hC⟩ => ⟨C, hC.mono fun n hn t ht => hn t (hL ht)⟩)
    (fun L L' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', ?_⟩) fun t ht => ?_
  · filter_upwards [hC, hC'] with n hn hn' t ht i x
    rcases ht with ht | ht
    exacts [(hn t ht i x).trans (le_max_left _ _), (hn' t ht i x).trans (le_max_right _ _)]
  · obtain ⟨η, hη, hdis⟩ := exists_Icc_disjoint (disjoint_left.1 hd ht)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)),
      h t η hη hdis⟩

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The energy of a slice is the integral of the density of the velocity. -/
theorem integral_velocityDensity_eq_l2Inner (b : Form M) :
    ∫ x, velocityDensity b x ∂Manifold.frameVolume e.toFun = l2Inner e b b :=
  integral_congr_ae (.of_forall fun _ => Finset.sum_congr rfl fun _ _ =>
    (real_inner_self_eq_norm_sq _).symm)

omit [ConnectedSpace M] in
/-- **Small energy on a window bounds the velocity at its middle**, for every smooth path of
connections that solves the equation on the window. -/
theorem exists_velocity_le_of_small : ∃ ε : ℝ, 0 < ε ∧ ∀ r > 0, ∃ V, ∀ A : ℝ → Form M,
    IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ t₀,
    (∀ t ∈ Icc (t₀ - r) (t₀ + r), formVelocity A t = vectorField P π (A t)) →
    (∫ s in (t₀ - r)..(t₀ + r), l2Inner e (formVelocity A s) (formVelocity A s)) ≤ ε →
    ∀ i x, ‖formVelocity A t₀ i x‖ ≤ V := by
  obtain ⟨ε, C, hε, hC, hsmall⟩ := exists_velocityDensity_le_of_integral_le P π
  refine ⟨ε, hε, fun r hr =>
    ⟨√(C * ε * (((r / 2) ^ 4)⁻¹ + 1)), fun A hA hA' t₀ hflow hle i x => ?_⟩⟩
  have hnear : ∀ s, |s - t₀| ≤ r / 2 →
      ∀ᶠ q in 𝓝 s, formVelocity A q = vectorField P π (A q) := fun s hs => by
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    exact eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) hflow
  have hhalf : (∫ s in (t₀ - r / 2)..(t₀ + r / 2),
      l2Inner e (formVelocity A s) (formVelocity A s)) ≤ ε :=
    (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (.of_forall fun s => l2Inner_self_nonneg _)
        ((continuous_energy e hA).intervalIntegrable _ _)).trans hle
  simp only [← integral_velocityDensity_eq_l2Inner] at hhalf
  refine Real.le_sqrt_of_sq_le ((Finset.single_le_sum
    (f := fun i => ‖formVelocity A t₀ i x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans ((hsmall hA hA' t₀ (r / 2) (half_pos hr) hnear hhalf t₀ x
        (by rw [sub_self, abs_zero]; linarith)).trans ?_))
  gcongr

variable {P π}

omit [ConnectedSpace M] in
/-- The drop of a solution is nonnegative and at most its energy allows. -/
theorem drop_mem_Icc {A : ℝ → Form M} (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    {a b E : ℝ} (hab : a ≤ b) (hflow : ∀ t ∈ Icc a b, formVelocity A t = vectorField P π (A t))
    (hE : ∫ t in Icc a b, l2Inner e (formVelocity A t) (formVelocity A t) ≤ E) :
    perturbedChernSimons P π (A a) - perturbedChernSimons P π (A b) ∈
      Icc 0 (E / (2 * Real.pi ^ 2)) := by
  have hπ : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
  have h0 : 0 ≤ ∫ t in Icc a b, l2Inner e (formVelocity A t) (formVelocity A t) :=
    setIntegral_nonneg measurableSet_Icc fun t _ => l2Inner_self_nonneg _
  rw [integral_Icc_energy hA hA' hab hflow] at h0 hE
  exact ⟨nonneg_of_mul_nonneg_right h0 hπ, by rw [le_div_iff₀ hπ, mul_comm]; exact hE⟩

/-- **Paths of bounded energy have bubbled limits.**  Paths that eventually solve the equation on
each interval of times, with eventually bounded energy there, have a subsequence with a bubbled
limit, given jet bounds (`hjet`), continuation across a bad time
(`hcross`), the gap at critical points (`hgap`) and small energy bounds on the velocity (`hreg`). -/
theorem exists_isBubbleLimit
    (hjet : HasJetBounds P π) (hcross : HasContinuations P π)
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    {A : ℕ → ℝ → Form M} (hA : ∀ n, IsSmoothPath (A n)) (hA' : ∀ n t, IsConnection (A n t))
    (hflow : ∀ a b, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, formVelocity (A n) t = vectorField P π (A n t))
    {E ε : ℝ} (hε : 0 < ε) (hE : ∀ a b, a ≤ b → ∀ᶠ n in atTop,
      ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E)
    (hreg : ∀ r > 0, ∃ V, ∀ a b, ∀ᶠ n in atTop, ∀ t₀ ∈ Icc a b,
      (∫ s in (t₀ - r)..(t₀ + r), l2Inner e (formVelocity (A n) s) (formVelocity (A n) s)) ≤ ε →
      ∀ i x, ‖formVelocity (A n) t₀ i x‖ ≤ V) :
    ∃ (ψ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M) (h : IsFlowLine P π p q w) (S : Finset ℝ)
      (ℓ : ℝ → ℕ), StrictMono ψ ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
        IsBubbleLimit P π (fun n => A (ψ n)) (fun n => hA' (ψ n)) w h.1 S ℓ := by
  obtain ⟨φ, S, hφ, hgood, hconc⟩ := exists_badTimes (fun n => continuous_energy e (hA n))
    (fun n t => l2Inner_self_nonneg _) hε hE
  -- off the bad times the velocities are bounded
  have hVint : ∀ t, ∀ η > 0, Disjoint (Icc (t - η) (t + η)) (S : Set ℝ) →
      ∃ C, ∀ᶠ n in atTop, ∀ s ∈ Icc (t - η) (t + η), ∀ i x,
        ‖formVelocity (A (φ n)) s i x‖ ≤ C := fun t η hη hd => by
    obtain ⟨r, hr, hsmall⟩ := hgood _ _ hd
    obtain ⟨V, hV⟩ := hreg r hr
    refine ⟨V, ?_⟩
    filter_upwards [hsmall, hφ.tendsto_atTop.eventually (hV (t - η) (t + η))] with n hn hf s hs
    exact hf s hs (hn s hs)
  have hVK : ∀ K ⊆ univ \ (S : Set ℝ), IsCompact K →
      ∃ C, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ i x, ‖formVelocity (A (φ n)) t i x‖ ≤ C := fun K hK hKc =>
    exists_bound_of_intervals hVint hKc (disjoint_left.2 fun t ht => (hK ht).2)
  obtain ⟨φ₂, hφ₂, w, g, u, l, H⟩ := exists_piecewise_limit P π
    (isFlowField_vectorField P π) (isDescentFamily_vectorField P π)
    (fun _ _ => hasLocalLimits (isFlowField_vectorField P π).isFieldLimit hjet.uniform)
    (fun _ _ => hcross)
    (fun n => hA (φ n)) (fun n => hA' (φ n))
    (fun a b => hφ.tendsto_atTop.eventually (hflow a b)) hε
    (fun a b hab => hφ.tendsto_atTop.eventually (hE a b hab)) S isOpen_univ ordConnected_univ
    univ_nonempty (subset_univ _) hVK hconc
  set ψ := φ ∘ φ₂ with hψdef
  have hψ : StrictMono ψ := hφ.comp hφ₂
  have hflow' : ∀ a b, ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      formVelocity (A (ψ n)) t = vectorField P π (A (ψ n) t) := fun a b =>
    hψ.tendsto_atTop.eventually (hflow a b)
  -- the limit solves the equation on the whole line
  have hw : IsSmoothPath w := fun i =>
    contMDiffOn_univ.1 (by simpa using H.isSolutionOn.smooth i)
  have hw' : ∀ t, IsConnection (w t) := fun t => H.isSolutionOn.isConnection t trivial
  have hwflow : ∀ t, formVelocity w t = vectorField P π (w t) := fun t =>
    H.isSolutionOn.flow t trivial
  -- the norms of the velocities converge off the bad times
  have hvel : ∀ K : Set ℝ, IsCompact K → Disjoint K ↑S → ∀ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ a x,
      |‖vectorField P π (A (ψ n) t) a x‖ - ‖vectorField P π (w t) a x‖| ≤ δ := by
    refine fun K hK hd δ hδ => eventually_forall_of_intervals hK hd fun t η hη hdis => ?_
    have hab : t - η ≤ t + η := by linarith
    have hc := H.converges _ _ hab fun s hs => ⟨trivial, disjoint_left.1 hdis hs⟩
    have hu := H.mem_gaugeGroup_limit (t - η)
    filter_upwards [hc.eventually_norm_vectorField (P := P) (π := π) (fun n => hA (ψ n))
      (H.mem_gaugeGroup _) Subset.rfl isCompact_Icc (hflow' _ _)
      (fun s _ => (formVelocity_gaugeTransform hw hw' hu (hwflow s)).1) hδ] with n hn s hs a x
    have h := hn s hs a x
    rw [norm_vectorField_gaugeTransform P π (hw' s) hu] at h
    exact h
  -- its functional is bounded
  set F : ℝ → ℝ := fun t => perturbedChernSimons P π (w t) with hF
  have hanti : Antitone F := antitone_of_hasDerivAt_nonpos
    (fun t => hasDerivAt_perturbedChernSimons_of_solution hw hw' (hwflow t))
    fun t => by
      simp only [Pi.zero_apply, neg_nonpos]
      exact mul_nonneg (by positivity) (l2Inner_self_nonneg _)
  have hdrop : ∀ a b, a ≤ b → a ∉ S → b ∉ S → Tendsto (fun n =>
      perturbedChernSimons P π (A (ψ n) a) - perturbedChernSimons P π (A (ψ n) b)) atTop
      (𝓝 (F a - F b + ∑ s ∈ S.filter (fun s => a < s ∧ s < b), (l s : ℝ))) :=
    fun a b hab ha hb => by
    rcases hab.eq_or_lt with rfl | hlt
    · simp [Finset.filter_false_of_mem fun s _ (h : a < s ∧ s < a) => lt_asymm h.1 h.2]
    have h := H.tendsto_drop a ⟨trivial, ha⟩ b ⟨trivial, hb⟩ hlt
    rw [Nat.cast_sum] at h
    exact h
  set D := E / (2 * Real.pi ^ 2)
  have hFle : ∀ a b, a ≤ b → a ∉ S → b ∉ S → F a - F b ≤ D := fun a b hab ha hb => by
    have h := le_of_tendsto (hdrop a b hab ha hb) (b := D) (by
      filter_upwards [hflow' a b, hψ.tendsto_atTop.eventually (hE a b hab)] with n hf he
      exact (drop_mem_Icc (hA _) (hA' _) hab hf he).2)
    have : (0 : ℝ) ≤ ∑ s ∈ S.filter (fun s => a < s ∧ s < b), (l s : ℝ) :=
      Finset.sum_nonneg fun s _ => Nat.cast_nonneg _
    linarith
  have hbd : ∀ t, |F t - F 0| ≤ D := fun t => by
    obtain ⟨a, ha, haS⟩ := ((Iio_infinite (min t 0)).sdiff S.finite_toSet).nonempty
    obtain ⟨b, hb, hbS⟩ := ((Ioi_infinite (max t 0)).sdiff S.finite_toSet).nonempty
    have ha' := lt_min_iff.1 (show a < min t 0 from ha)
    have hb' := max_lt_iff.1 (show max t 0 < b from hb)
    have h := hFle a b (by linarith [ha'.2, hb'.2]) haS hbS
    rw [abs_le]
    constructor <;> linarith [hanti ha'.1.le, hanti ha'.2.le, hanti hb'.1.le, hanti hb'.2.le]
  -- far out its energy is small, so its velocity is bounded
  obtain ⟨V₁, hV₁⟩ := hreg 1 one_pos
  have hfar : ∃ T : ℝ, ∀ t, T ≤ |t| → ∀ i x, ‖formVelocity w t i x‖ ≤ V₁ := by
    have hbelow : BddBelow (range F) := ⟨F 0 - D, by
      rintro _ ⟨t, rfl⟩
      linarith [(abs_le.1 (hbd t)).1]⟩
    have habove : BddAbove (range F) := ⟨F 0 + D, by
      rintro _ ⟨t, rfl⟩
      linarith [(abs_le.1 (hbd t)).2]⟩
    have htop := tendsto_atTop_ciInf hanti hbelow
    have hbot := tendsto_atBot_ciSup hanti habove
    have hlim : Tendsto (fun t => F (t - 1) - F (t + 1)) (atBot ⊔ atTop) (𝓝 0) := by
      refine tendsto_sup.2 ⟨?_, ?_⟩
      · simpa [Function.comp_def, sub_eq_add_neg] using
          (hbot.comp (tendsto_atBot_add_const_right _ (-1) tendsto_id)).sub
            (hbot.comp (tendsto_atBot_add_const_right _ 1 tendsto_id))
      · simpa [Function.comp_def, sub_eq_add_neg] using
          (htop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).sub
            (htop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
    obtain ⟨T₁, T₂, hT⟩ : ∃ T₁ T₂ : ℝ, ∀ t, t ≤ T₁ ∨ T₂ ≤ t →
        F (t - 1) - F (t + 1) < ε / (2 * Real.pi ^ 2) := by
      have h := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * Real.pi ^ 2) by positivity))
      obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 (eventually_sup.1 h).1
      obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (eventually_sup.1 h).2
      exact ⟨T₁, T₂, fun t ht => ht.elim (hT₁ t) (hT₂ t)⟩
    refine ⟨max (max (-T₁) T₂) (∑ s ∈ S, |s| + 2), fun t ht => ?_⟩
    have ht₁ : -T₁ ≤ |t| ∧ T₂ ≤ |t| :=
      max_le_iff.1 ((le_max_left _ _).trans ht)
    have hsum : ∑ s ∈ S, |s| + 2 ≤ |t| := (le_max_right _ _).trans ht
    have hd : Disjoint (Icc (t - 1) (t + 1)) (S : Set ℝ) := disjoint_left.2 fun s hs hsS => by
      have h := Finset.single_le_sum (f := fun y : ℝ => |y|) (fun _ _ => abs_nonneg _) hsS
      have h' : |t| ≤ |s| + 1 := by
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2, le_abs_self s, neg_abs_le s]
      linarith
    have hsmall : F (t - 1) - F (t + 1) < ε / (2 * Real.pi ^ 2) := hT t (by
      rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inr (by linarith [ht₁.2])
      · exact Or.inl (by linarith [ht₁.1]))
    have hlim' := hdrop (t - 1) (t + 1) (by linarith)
      (disjoint_left.1 hd ⟨le_rfl, by linarith⟩) (disjoint_left.1 hd ⟨by linarith, le_rfl⟩)
    rw [Finset.filter_false_of_mem fun s hs h => disjoint_left.1 hd ⟨h.1.le, h.2.le⟩ hs,
      Finset.sum_empty, add_zero] at hlim'
    intro i x
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, ⟨⟨hn, hf⟩, hVn'⟩, hk⟩ := ((((hlim'.eventually (gt_mem_nhds hsmall)).and
      (hflow' (t - 1) (t + 1))).and (hψ.tendsto_atTop.eventually (hV₁ t t))).and
        (hvel {t} isCompact_singleton (disjoint_singleton_left.2
          (disjoint_left.1 hd ⟨by linarith, by linarith⟩)) δ hδ)).exists
    have hVn := hVn' t ⟨le_rfl, le_rfl⟩ (by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
        integral_Icc_energy (hA _) (hA' _) (by linarith) hf]
      rw [lt_div_iff₀ (by positivity)] at hn
      linarith) i x
    rw [hf t ⟨by linarith, by linarith⟩] at hVn
    rw [hwflow t]
    linarith [(abs_le.1 (hk t rfl i x)).1]
  obtain ⟨T, hT⟩ := hfar
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, ∀ t ∈ Icc (-T) T, ∀ i x, ‖formVelocity w t i x‖ ≤ C₀ := by
    choose C hC using fun i => ((isCompact_Icc (a := -T) (b := T)).prod
      isCompact_univ).exists_bound_of_continuousOn
        ((isSmoothPath_formVelocity hw i).continuous.continuousOn)
    exact ⟨∑ i, |C i|, fun t ht i x => (hC i (t, x) ⟨ht, mem_univ x⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))⟩
  have hV : ∀ t i x, ‖formVelocity w t i x‖ ≤ max V₁ C₀ := fun t i x => by
    rcases le_or_gt T |t| with h | h
    exacts [(hT t h i x).trans (le_max_left _ _),
      (hC₀ t (abs_le.1 h.le) i x).trans (le_max_right _ _)]
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_isFlowLine_of_bounded_velocity hjet hgap hw hw' hwflow hV
    (m := |F 0| + D) (fun t => by
      have := (abs_sub_abs_le_abs_sub (F t) (F 0)).trans (hbd t)
      linarith)
  refine ⟨ψ, p, q, w, hpq, S, l, hψ, hp, hq, ⟨?_, hvel, hdrop, H.one_le⟩⟩
  -- the points converge
  refine fun K hK hd δ hδ => eventually_forall_of_intervals hK hd fun t η hη hdis => ?_
  have hab : t - η ≤ t + η := by linarith
  have hu := H.mem_gaugeGroup_limit (t - η)
  filter_upwards [(H.converges _ _ hab fun s hs => ⟨trivial, disjoint_left.1 hdis hs⟩)
    |>.eventually_dist_point_le (fun n => hA' (ψ n)) (H.mem_gaugeGroup _) Subset.rfl isCompact_Icc
      (fun s _ => isConnection_gaugeTransform e hu (hpq.1 s)) hδ] with n hn s hs
  rw [← GaugeSpace.point_gaugeTransform (hpq.1 s) hu]
  exact hn s hs

/-- **Trajectories of bounded drop have bubbled limits**, given jet bounds, continuation
across a bad time and the gap at critical points. -/
theorem hasBubbleLimits_of_isFlowLine
    (hjet : HasJetBounds P π) (hcross : HasContinuations P π)
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    (E : ℝ) (α β : ℕ → Form M) (A : ℕ → ℝ → Form M)
    (hA : ∀ n, IsFlowLine P π (α n) (β n) (A n)) (hα : ∀ n, α n ∈ criticalSet P π)
    (hβ : ∀ n, β n ∈ criticalSet P π)
    (hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E) :
    HasBubbleLimits P π A (fun n => (hA n).1) fun _ => univ := by
  obtain ⟨ε, hε, hsmall⟩ := exists_velocity_le_of_small P π
  intro φ τ hφ _
  set Z : ℕ → ℝ → Form M := fun k t => A (φ k) (τ k + t)
  have hZ : ∀ k, IsFlowLine P π (α (φ k)) (β (φ k)) (Z k) := fun k => by
    have h := isFlowLine_translate (hA (φ k)) (hα _).1 (hβ _).1 (τ k)
    simpa only [Z, add_comm (τ k)] using h
  obtain ⟨ψ, p, q, w, h, S, ℓ, hψ, hp, hq, hl⟩ := exists_isBubbleLimit hjet hcross hgap
    (fun k => isSmoothPath_of_isFlowLine (hZ k)) (fun k => (hZ k).1)
    (fun a b => .of_forall fun k t _ => formVelocity_of_isFlowLine (hZ k) t) hε
    (E := 2 * Real.pi ^ 2 * E) (fun a b _ => .of_forall fun k => by
      obtain ⟨hint, heq⟩ := integral_energy (hZ k) (hα _).1 (hβ _).1
      refine (setIntegral_le_integral hint (.of_forall fun t => l2Inner_self_nonneg _)).trans ?_
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hE _) (by positivity))
    (fun r hr => (hsmall r hr).imp fun V hV a b => .of_forall fun n t₀ _ =>
      hV (Z n) (isSmoothPath_of_isFlowLine (hZ n)) (hZ n).1 t₀ fun t _ =>
        formVelocity_of_isFlowLine (hZ n) t)
  exact ⟨ψ, p, q, w, h, S, ℓ, hψ, hp, hq, hl⟩

/-- **Segments of bounded drop have bubbled limits**, deep inside: there the translates eventually
solve the equation on each interval with bounded energy. -/
theorem hasBubbleLimits_segments
    (hjet : HasJetBounds P π) (hcross : HasContinuations P π)
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    {A : ℕ → ℝ → Form M} (hA : ∀ n, IsSmoothPath (A n)) (hA' : ∀ n t, IsConnection (A n t))
    {a b : ℕ → ℝ}
    (hflow : ∀ n, ∀ t ∈ Icc (a n) (b n), formVelocity (A n) t = vectorField P π (A n t)) {E : ℝ}
    (hE : ∀ n, perturbedChernSimons P π (A n (a n)) - perturbedChernSimons P π (A n (b n)) ≤ E) :
    HasBubbleLimits P π A hA' fun n => Icc (a n) (b n) := by
  obtain ⟨ε, hε, hsmall⟩ := exists_velocity_le_of_small P π
  intro φ τ hφ hτ
  set Z : ℕ → ℝ → Form M := fun k t => A (φ k) (τ k + t)
  have hZ : ∀ k, IsSmoothPath (Z k) := fun k i =>
    (hA (φ k) i).comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
  have hin : ∀ u v : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc u v,
      τ k + t ∈ Icc (a (φ k)) (b (φ k)) := fun u v =>
    (hτ (max |u| |v|)).mono fun k hk t ht => hk
      ⟨by linarith [ht.1, neg_abs_le u, le_max_left |u| |v|],
        by linarith [ht.2, le_abs_self v, le_max_right |u| |v|]⟩
  have hvel : ∀ k t, τ k + t ∈ Icc (a (φ k)) (b (φ k)) →
      formVelocity (Z k) t = vectorField P π (Z k t) := fun k t ht =>
    (funext fun i => funext fun x => deriv_comp_const_add (fun s => A (φ k) s i x) (τ k) t).trans
      (hflow (φ k) _ ht)
  refine exists_isBubbleLimit hjet hcross hgap hZ (fun k t => hA' _ _)
    (fun u v => (hin u v).mono fun k hk t ht => hvel k t (hk t ht)) hε
    (E := 2 * Real.pi ^ 2 * E) (fun u v huv => (hin u v).mono fun k hk => ?_)
    fun r hr => (hsmall r hr).imp fun V hV u v => (hin (u - r) (v + r)).mono fun k hk t₀ ht₀ =>
      hV (Z k) (hZ k) (fun t => hA' _ _) t₀ fun t ht =>
        hvel k t (hk t ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩)
  rw [integral_Icc_energy (hZ k) (fun t => hA' _ _) huv fun t ht => hvel k t (hk t ht)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hE (φ k))) (by positivity)
  obtain ⟨hu, hu'⟩ := hk u ⟨le_rfl, huv⟩
  obtain ⟨hv, hv'⟩ := hk v ⟨huv, le_rfl⟩
  have hdrop : ∀ p q, a (φ k) ≤ p → p ≤ q → q ≤ b (φ k) →
      perturbedChernSimons P π (A (φ k) q) ≤ perturbedChernSimons P π (A (φ k) p) :=
    fun p q hp hpq hq => sub_nonneg.1 (drop_mem_Icc (hA _) (hA' _) hpq
      (fun t ht => hflow _ t ⟨hp.trans ht.1, ht.2.trans hq⟩) le_rfl).1
  linarith [hdrop _ _ le_rfl hu hu', hdrop _ _ hv hv' le_rfl]

end FarTopology.InstantonClosed
