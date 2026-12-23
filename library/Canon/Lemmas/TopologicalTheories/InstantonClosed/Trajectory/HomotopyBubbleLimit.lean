/-
Sequences of solutions of interpolating data with bounded energy have bubbled limits.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionComposite
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationDescent
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBubbleIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyLimit

/-!
# Bubbled limits of solutions of interpolating data

Let solutions of interpolating data have drops bounded above, so their components in the first
frame have bounded energy.  A subsequence has a piecewise limit off finitely many bad times.  The
limit has finite energy, so small energy bounds its velocity far out and it runs between critical
points: it is a limit with bubbles of the solutions.  Deep inside the two ends the translates are
paths that eventually solve the flow equation with bounded energy, so they have bubbled limits.

## Main results

* `FarTopology.InstantonClosed.exists_isContinuationBubbleLimit_of_eventually`,
  `FarTopology.InstantonClosed.exists_isContinuationBubbleLimit`: a subsequence has a limit with
  bubbles.
* `FarTopology.InstantonClosed.hasBubbleLimits_continuation`: the translates in the two ends have
  bubbled limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- Bounded matrices move close forms to close forms. -/
theorem norm_matForm_sub_le {T : M → Matrix (Fin 3) (Fin 3) ℝ} {C : ℝ} {x : M}
    (hC : 0 ≤ C) (hT : ∀ a b, |T x a b| ≤ C) {V W : Form M} {r : ℝ}
    (h : ∀ b, ‖V b x - W b x‖ ≤ r) (a : Fin 3) :
    ‖matForm T V a x - matForm T W a x‖ ≤ 3 * C * r := by
  rw [show matForm T V a x - matForm T W a x = matForm T (V - W) a x by
    simp [matForm, smul_sub, Finset.sum_sub_distrib]]
  exact ((norm_matForm_le hT (V - W) a).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun b _ => h b) hC)).trans_eq (by simp; ring)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A smooth path has all derivatives bounded on compact intervals. -/
theorem exists_jets_bound_of_isSmoothPath {A : ℝ → Form M} (hA : IsSmoothPath A)
    (f : OrientedFrame o) (a b : ℝ) : ∃ B : ℕ → List (Fin 3) → ℝ, ∀ t ∈ Icc a b, ∀ k w i x,
      ‖f.iteratedDeriv w (formVelocity^[k] A t i) x‖ ≤ B k w := by
  choose C hC using fun k w i => ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (isSmoothFamily_iteratedDeriv f
        (isSmoothPath_formVelocity_iterate hA k i) w).continuous.continuousOn
  exact ⟨fun k w => ∑ i, |C k w i|, fun t ht k w i x =>
    (hC k w i (t, x) ⟨ht, mem_univ x⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C k w i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)))⟩

omit [T2Space M] in
/-- Off `(0, 1)` the velocity of a solution in the moving frame is the vector field of the end. -/
theorem movingVelocity_eq_vectorField {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {t : ℝ} (hflow : ∀ s ∈ Icc (t - 1) (t + 1), formVelocity A s =
      matForm (H.frameVelocity s) (A s) + starCurvature (H.frame s) (A s) + H.gradient s (A s)) :
    (t ≤ 0 → movingVelocity e H.frame A t = formVelocity A t ∧
      formVelocity A t = vectorField P π (A t)) ∧
    (1 ≤ t → movingVelocity e H.frame A t = formVelocity A t ∧
      formVelocity A t = vectorField P' π' (A t)) := by
  have hmv : t ∉ Ioo (0 : ℝ) 1 → movingVelocity e H.frame A t = formVelocity A t := fun ht => by
    rw [movingVelocity_eq_of_flow H hA hA' (hflow t ⟨by linarith, by linarith⟩),
      frameVelocity_eq_zero_of_notMem_Ioo H ht, matForm_zero, sub_zero]
  exact ⟨fun ht => ⟨hmv fun h => h.1.not_ge ht, formVelocity_eq_of_closure hA hA'
      (S := Ioo (t - 1) t) (fun s hs => (hflow s ⟨hs.1.le, by linarith [hs.2]⟩).trans
        (flowField_of_neg H (hs.2.trans_le ht) _))
      t (by rw [closure_Ioo (by linarith)]; exact ⟨by linarith, le_rfl⟩)⟩,
    fun ht => ⟨hmv fun h => h.2.not_ge ht, formVelocity_eq_of_closure hA hA'
      (S := Ioo t (t + 1)) (fun s hs => (hflow s ⟨by linarith [hs.1], hs.2.le⟩).trans
        (flowField_of_one_lt H (ht.trans_lt hs.1) _))
      t (by rw [closure_Ioo (by linarith)]; exact ⟨le_rfl, by linarith⟩)⟩⟩

variable [ConnectedSpace M]

/-- **Paths of bounded energy have limits with bubbles.**  Paths which eventually solve the
equation of interpolating data on each interval of times, with bounded energy of the components
there, have a subsequence with a limit with bubbles between critical points, given jet bounds and
continuation across a bad time for the field of the data, jet bounds at the two ends and the gaps
at critical points. -/
theorem exists_isContinuationBubbleLimit_of_eventually
    (hjet : HasJetBounds P π) (hjet' : HasJetBounds P' π')
    (hjetH : HasFieldJetBounds e (continuationField H))
    (hcross : HasFieldContinuations e (continuationField H))
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    (hgap' : ∀ γ ∈ criticalSet P' π', ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e'.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P' π' γ u) (hessian P' π' γ u) x ∂Manifold.frameVolume e'.toFun)
    {A : ℕ → ℝ → Form M} (hAs : ∀ n, IsSmoothPath (A n)) (hA : ∀ n t, IsConnection (A n t))
    (hflowA : ∀ a b : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, formVelocity (A n) t =
      matForm (H.frameVelocity t) (A n t) + starCurvature (H.frame t) (A n t) +
        H.gradient t (A n t))
    {E' : ℝ} (hE' : ∀ a b : ℝ, a ≤ b → ∀ᶠ n in atTop,
      ∫ t in Icc a b, l2Inner e (formVelocity (fixedComponents e H.frame (A n)) t)
        (formVelocity (fixedComponents e H.frame (A n)) t) ≤ E') :
    ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M) (h : H.IsFlowLine p q w) (S : Finset ℝ)
      (ℓ : ℝ → ℕ), StrictMono χ ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P' π' ∧
        IsContinuationBubbleLimit H (fun k => A (χ k)) (fun _ => hA _) w h.1 S ℓ := by
  have hF := isSmoothFramePath_homotopy H
  obtain ⟨C₀, hC₀, hFb⟩ := exists_isFramePathBounded_homotopy H
  have hT : ∀ t x a b, |pathMatrix e H.frame t x a b| ≤ C₀ := fun t x a b =>
    (hFb.entries t x a b).1
  set B : ℕ → ℝ → Form M := fun n => fixedComponents e H.frame (A n) with hBdef
  have hB : ∀ n, IsSmoothPath (B n) := fun n => isSmoothPath_fixedComponents hF (hAs n)
  have hB' : ∀ n t, IsConnection (B n t) := fun n => isConnection_fixedComponents (hA n)
  have hflowB : ∀ a b : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      formVelocity (B n) t = continuationField H t (B n t) := fun a b =>
    (hflowA a b).mono fun n hn t ht => (formVelocity_fixedComponents_eq_iff H isOpen_univ
      (fun i => (hAs n i).contMDiffOn) (fun s _ => hA n s) (mem_univ t)).2 (hn t ht)
  -- bounded energy, so finitely many bad times
  obtain ⟨ε, hε, hreg⟩ := exists_components_velocity_le H
  obtain ⟨φ, S, hφ, hgood, hconc⟩ := exists_badTimes (fun n => continuous_energy e (hB n))
    (fun n t => l2Inner_self_nonneg _) hε hE'
  have hVint : ∀ t, ∀ η > 0, Disjoint (Icc (t - η) (t + η)) (S : Set ℝ) →
      ∃ C, ∀ᶠ n in atTop, ∀ s ∈ Icc (t - η) (t + η), ∀ i x,
        ‖formVelocity (B (φ n)) s i x‖ ≤ C := fun t η _ hd => by
    obtain ⟨r, hr, hsmall⟩ := hgood _ _ hd
    obtain ⟨V, hV⟩ := hreg r hr
    refine ⟨V, ?_⟩
    filter_upwards [hsmall, hφ.tendsto_atTop.eventually (hflowA (t - η - r - 1) (t + η + r + 1))]
      with n hn hf s hs
    refine hV (A (φ n)) (hAs _) (hA _) s (fun q hq => ?_) (hn s hs)
    obtain ⟨h1, h2⟩ := abs_le.1 hq
    exact eventually_of_mem (Icc_mem_nhds (show t - η - r - 1 < q by linarith [hs.1])
      (show q < t + η + r + 1 by linarith [hs.2])) hf
  obtain ⟨φ₂, hφ₂, wB, g, u, l, L⟩ := exists_piecewise_limit P P.zero
    (isFlowField_continuationField H) (isDescentFamily_continuationField H)
    (fun _ _ => hasLocalLimits (isFlowField_continuationField H).isFieldLimit hjetH.uniform)
    (fun _ _ => hcross) (fun n => hB (φ n)) (fun n => hB' (φ n))
    (fun a b => hφ.tendsto_atTop.eventually (hflowB a b)) hε
    (fun a b hab => hφ.tendsto_atTop.eventually (hE' a b hab)) S isOpen_univ ordConnected_univ
    univ_nonempty (subset_univ _)
    (fun K hK hKc => exists_bound_of_intervals hVint hKc (disjoint_left.2 fun t ht => (hK ht).2))
    hconc
  set χ := φ ∘ φ₂
  have hχ : StrictMono χ := hφ.comp hφ₂
  -- the limit solves the equation
  have hwB : IsSmoothPath wB := fun i =>
    contMDiffOn_univ.1 (by simpa using L.isSolutionOn.smooth i)
  have hwB' : ∀ t, IsConnection (wB t) := fun t => L.isSolutionOn.isConnection t trivial
  set w : ℝ → Form M := fun t => matForm (pathMatrix e H.frame t) (wB t) with hwdef
  have hw : IsSmoothPath w := isSmoothPath_matForm hF.smooth hwB
  have hw' : ∀ t, IsConnection (w t) := fun t => isConnection_matForm e (H.frame t) (hwB' t)
  have hfix : fixedComponents e H.frame w = wB := funext fun t =>
    matForm_transition_symm e (H.frame t) (wB t)
  have hflow : ∀ t, formVelocity w t =
      matForm (H.frameVelocity t) (w t) + starCurvature (H.frame t) (w t) + H.gradient t (w t) :=
    fun t => (formVelocity_fixedComponents_eq_iff H isOpen_univ (fun i => (hw i).contMDiffOn)
      (fun s _ => hw' s) (mem_univ t)).1 (by rw [hfix]; exact L.isSolutionOn.flow t trivial)
  have hends := fun t => movingVelocity_eq_vectorField H hw hw' (t := t) fun s _ => hflow s
  -- convergence off the bad times
  have hconv : ∀ K : Set ℝ, IsCompact K → Disjoint K ↑S → ∀ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ K,
      (∀ f : OrientedFrame o, H.frame t = f → dist
        (GaugeSpace.point (e := f) (A (χ n) t) (hA _ t)) (GaugeSpace.point (w t) (hw' t)) ≤ δ) ∧
      ∀ i x, |‖movingVelocity e H.frame (A (χ n)) t i x‖ -
        ‖movingVelocity e H.frame w t i x‖| ≤ δ := by
    refine fun K hK hd δ hδ => eventually_forall_of_intervals hK hd fun t η hη hdis => ?_
    have hab : t - η ≤ t + η := by linarith
    have hc := L.converges _ _ hab fun s hs => ⟨trivial, disjoint_left.1 hdis hs⟩
    have hu := L.mem_gaugeGroup_limit (t - η)
    have hgn := L.mem_gaugeGroup (t - η)
    have hδ' : 0 < δ / (3 * C₀ + 1) := by positivity
    have hδ'le : 3 * C₀ * (δ / (3 * C₀ + 1)) ≤ δ := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    filter_upwards [eventually_all.2 fun i => Metric.tendstoUniformlyOn_iff.1
      (hc _ Subset.rfl isCompact_Icc 0 [] i) _ hδ', eventually_all.2 fun i =>
        Metric.tendstoUniformlyOn_iff.1 (hc _ Subset.rfl isCompact_Icc 1 [] i) _ hδ']
      with n h0 h1 s hs
    refine ⟨fun f hf => ?_, fun i x => ?_⟩
    · subst hf
      rw [← GaugeSpace.point_gaugeTransform (hA _ s) (hgn n),
        ← GaugeSpace.point_gaugeTransform (hw' s) hu]
      refine GaugeSpace.dist_point_le _ _ hδ.le fun a x => ?_
      simp only [← fixedComponents_symm (e := e) (F := H.frame) (A (χ n)) s, hwdef, pathMatrix,
        gaugeTransform_matForm e (H.frame s)]
      refine (norm_matForm_sub_le hC₀ (hT s x) (fun b => ?_) a).trans hδ'le
      rw [← dist_eq_norm, dist_comm]
      exact (h0 b (s, x) ⟨hs, mem_univ x⟩).le
    · have e1 : ∀ (Z : ℝ → Form M) (c : M → ℍ[ℝ]), c ∈ gaugeGroup M →
          ‖matForm (pathMatrix e H.frame s) (formVelocity Z s) i x‖ =
            ‖matForm (pathMatrix e H.frame s)
              (fun a y => star (c y) * formVelocity Z s a y * c y) i x‖ := fun Z c hc => by
        rw [matForm_conj, norm_star_mul_mul hc]
      rw [movingVelocity, movingVelocity, e1 _ (g (t - η) n) (hgn n), e1 _ (u (t - η)) hu, hfix]
      refine (abs_norm_sub_norm_le _ _).trans
        ((norm_matForm_sub_le hC₀ (hT s x) (fun b => ?_) i).trans hδ'le)
      have h := h1 b (s, x) ⟨hs, mem_univ x⟩
      rw [dist_comm, dist_eq_norm] at h
      rw [← (isSmoothPath_gaugeTransform hwB hu).2,
        ← (isSmoothPath_gaugeTransform (e := e) (hB (χ n)) (hgn n)).2]
      exact h.le
  -- the limit has bounded energy off the bad times
  set hW := fun t => l2Inner e (formVelocity wB t) (formVelocity wB t)
  have hWc : Continuous hW := continuous_energy e hwB
  have hEw : ∀ a b, a ≤ b → Disjoint (Icc a b) (S : Set ℝ) → ∫ t in Icc a b, hW t ≤ E' := by
    intro a b hab hd
    have hc := L.converges a b hab fun s hs => ⟨trivial, disjoint_left.1 hd hs⟩
    have hlim := fun δ (hδ : (0 : ℝ) < δ) =>
      hc.eventually_norm_formVelocity (fun n => hB (χ n)) (L.mem_gaugeGroup a) Subset.rfl
        isCompact_Icc hδ
    choose C hC using fun i => ((isCompact_Icc (a := a) (b := b)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn
        (isSmoothPath_formVelocity hwB i).continuous.continuousOn
    have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
    have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
      ⟨(isCompact_univ (X := M)).measure_lt_top⟩
    set vol := (Manifold.frameVolume e.toFun).real univ
    set D := 2 * (|C 0| + |C 1| + |C 2|) with hD
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hQ : 0 ≤ D * vol * (b - a) := mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
      (by linarith)
    set η := δ / (D * vol * (b - a) + 1) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨n, hn, hEn⟩ :=
      ((hlim η hη0).and (hχ.tendsto_atTop.eventually (hE' a b hab))).exists
    have hpt : ∀ t ∈ Icc a b, hW t ≤
        l2Inner e (formVelocity (B (χ n)) t) (formVelocity (B (χ n)) t) + D * vol * η := by
      intro t ht
      have hvc : ∀ (Z : ℝ → Form M), IsSmoothPath Z → ∀ i, Continuous (formVelocity Z t i) :=
        fun Z hZ i => (contMDiff_slice (isSmoothPath_formVelocity hZ i) t).continuous
      have hi := fun Z hZ => integrable_inner_forms e (hvc Z hZ) (hvc Z hZ)
      refine (integral_mono (hi wB hwB) ((hi _ (hB (χ n))).add (integrable_const (D * η)))
        fun x => ?_).trans_eq ?_
      · have h2 : ∀ i, ‖formVelocity wB t i x‖ ^ 2 ≤
            ‖formVelocity (B (χ n)) t i x‖ ^ 2 + 2 * |C i| * η := fun i => by
          have h := hn t ht i x
          rw [(isSmoothPath_gaugeTransform hwB (L.mem_gaugeGroup_limit a)).2,
            norm_star_mul_mul (L.mem_gaugeGroup_limit a)] at h
          replace h : |‖formVelocity (B (χ n)) t i x‖ - ‖formVelocity wB t i x‖| ≤ η := h
          have hCi : ‖formVelocity wB t i x‖ ≤ |C i| :=
            (hC i (t, x) ⟨ht, mem_univ x⟩).trans (le_abs_self _)
          have h0 := norm_nonneg (formVelocity wB t i x)
          have h1 := mul_le_mul_of_nonneg_right hCi hη0.le
          rcases le_or_gt ‖formVelocity wB t i x‖ η with hle | hlt
          · nlinarith [mul_le_mul_of_nonneg_left hle h0,
              sq_nonneg ‖formVelocity (B (χ n)) t i x‖]
          · nlinarith [(abs_le.1 h).1, mul_self_le_mul_self (sub_nonneg.2 hlt.le)
              (show ‖formVelocity wB t i x‖ - η ≤ ‖formVelocity (B (χ n)) t i x‖ by
                linarith [(abs_le.1 h).1])]
        simp only [Pi.add_apply, Fin.sum_univ_three, real_inner_self_eq_norm_sq, hD]
        linarith [h2 0, h2 1, h2 2]
      · rw [integral_add' (hi _ (hB (χ n))) (integrable_const _), integral_const, smul_eq_mul]
        simp only [l2Inner, vol]
        ring
    refine (setIntegral_mono_on hWc.integrableOn_Icc
      ((continuous_energy e (hB (χ n))).integrableOn_Icc.add
        (continuous_const.integrableOn_Icc)) measurableSet_Icc hpt).trans ?_
    rw [integral_add' (continuous_energy e (hB (χ n))).integrableOn_Icc
      continuous_const.integrableOn_Icc, setIntegral_const, Real.volume_real_Icc_of_le hab,
      smul_eq_mul]
    have hle : (b - a) * (D * vol * η) ≤ δ := by
      rw [hη, ← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    linarith [hEn]
  -- so far out its velocity is bounded, hence everywhere
  set T := ∑ s ∈ S, |s| + 1
  have hST : ∀ s ∈ S, -T < s ∧ s < T := fun s hs => abs_lt.1 (lt_of_le_of_lt
    (Finset.single_le_sum (f := fun y : ℝ => |y|) (fun _ _ => abs_nonneg _) hs) (lt_add_one _))
  have hT1 : 1 ≤ T := le_add_of_nonneg_left (Finset.sum_nonneg fun s _ => abs_nonneg s)
  have hoff : ∀ a b, (b ≤ -T ∨ T ≤ a) → Disjoint (Icc a b) (S : Set ℝ) := fun a b h =>
    disjoint_left.2 fun s hs hsS => h.elim
      (fun h => by linarith [(hST s hsS).1, hs.2]) fun h => by linarith [(hST s hsS).2, hs.1]
  have hWi : ∀ a b, IntervalIntegrable hW volume a b := fun a b => hWc.intervalIntegrable a b
  have hsmall : ∀ᶠ t in atBot ⊔ atTop, (∫ s in (t - 1)..(t + 1), hW s) ≤ ε := by
    have hmono : ∀ c : ℝ, Monotone fun x => ∫ s in c..x, hW s := fun c x y hxy => by
      dsimp only
      rw [← intervalIntegral.integral_add_adjacent_intervals (hWi c x) (hWi x y)]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hxy
        fun s _ => l2Inner_self_nonneg (e := e) (formVelocity wB s)]
    have htop : BddAbove (range fun x => ∫ s in T..x, hW s) := ⟨E', by
      rintro _ ⟨x, rfl⟩
      refine (hmono T (le_max_left x T)).trans ?_
      dsimp only
      rw [intervalIntegral.integral_of_le (le_max_right x T), ← integral_Icc_eq_integral_Ioc]
      exact hEw _ _ (le_max_right x T) (hoff _ _ (Or.inr le_rfl))⟩
    have hbot : BddBelow (range fun x => ∫ s in (-T)..x, hW s) := ⟨-E', by
      rintro _ ⟨x, rfl⟩
      refine le_trans ?_ (hmono (-T) (min_le_left x (-T)))
      dsimp only
      rw [intervalIntegral.integral_symm, neg_le_neg_iff,
        intervalIntegral.integral_of_le (min_le_right x (-T)), ← integral_Icc_eq_integral_Ioc]
      exact hEw _ _ (min_le_right x (-T)) (hoff _ _ (Or.inl le_rfl))⟩
    have hdiff : ∀ c t : ℝ, (∫ s in c..(t + 1), hW s) - (∫ s in c..(t - 1), hW s) =
        ∫ s in (t - 1)..(t + 1), hW s := fun c t =>
      intervalIntegral.integral_interval_sub_left (hWi _ _) (hWi _ _)
    refine eventually_sup.2 ⟨?_, ?_⟩
    · have h := tendsto_atBot_ciInf (hmono (-T)) hbot
      have h' := (h.comp (tendsto_atBot_add_const_right _ (1 : ℝ) tendsto_id)).sub
        (h.comp (tendsto_atBot_add_const_right _ (-1 : ℝ) tendsto_id))
      rw [sub_self] at h'
      filter_upwards [h'.eventually (ge_mem_nhds hε)] with t ht
      simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg] at ht
      rwa [hdiff] at ht
    · have h := tendsto_atTop_ciSup (hmono T) htop
      have h' := (h.comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_id)).sub
        (h.comp (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_id))
      rw [sub_self] at h'
      filter_upwards [h'.eventually (ge_mem_nhds hε)] with t ht
      simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg] at ht
      rwa [hdiff] at ht
  obtain ⟨V₁, hV₁⟩ := hreg 1 one_pos
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 (eventually_sup.1 hsmall).1
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (eventually_sup.1 hsmall).2
  obtain ⟨B₂, hB₂⟩ := exists_jets_bound_of_isSmoothPath hwB e T₁ T₂
  set V := max V₁ (B₂ 1 [])
  have hV : ∀ t i x, ‖formVelocity wB t i x‖ ≤ V := fun t i x => by
    by_cases ht : t ≤ T₁ ∨ T₂ ≤ t
    · refine le_trans ?_ (le_max_left _ _)
      have := hV₁ w hw hw' t (fun _ _ => .of_forall hflow)
        (by rw [hfix]; exact ht.elim (hT₁ t) (hT₂ t)) i x
      rwa [hfix] at this
    · push Not at ht
      exact (hB₂ t ⟨ht.1.le, ht.2.le⟩ 1 [] i x).trans (le_max_right _ _)
  set W := 3 * C₀ * |V| with hWWdef
  have hmov : ∀ t i x, ‖movingVelocity e H.frame w t i x‖ ≤ W := fun t i x => by
    rw [movingVelocity, hfix]
    exact ((norm_matForm_le (hT t x) _ i).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b _ => (hV t b x).trans (le_abs_self V)) hC₀)).trans_eq
        (by simp [hWWdef]; ring)
  -- the energy of the ends in their frames
  obtain ⟨K₂, hK₂, hcomp⟩ := exists_energy_comparison_components H
  have hendE : ∀ (f : OrientedFrame o) a b, a ≤ b → Disjoint (Icc a b) (S : Set ℝ) →
      (∀ s ∈ Icc a b, H.frame s = f ∧ movingVelocity e H.frame w s = formVelocity w s) →
      ∫ s in Icc a b, l2Inner f (formVelocity w s) (formVelocity w s) ≤ K₂ * E' := by
    intro f a b hab hd hf
    refine (setIntegral_mono_on (continuous_energy f hw).integrableOn_Icc
      (hWc.const_mul K₂).integrableOn_Icc measurableSet_Icc fun s hs => ?_).trans ?_
    · obtain ⟨rfl, hmv⟩ := hf s hs
      simpa only [hfix] using (hcomp w hw hw' s hmv).2
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hEw a b hab hd) hK₂.le
  have hπ : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
  have hcont : ∀ (f : OrientedFrame o) (Q : PerturbationFamily f) (ρ : Q.Element),
      Continuous fun t => perturbedChernSimons Q ρ (w t) := fun f Q ρ =>
    continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_perturbedChernSimons (P := Q) (π := ρ) hw hw' t).continuousAt
  obtain ⟨m₀, hm₀⟩ := (isCompact_Icc (a := -T) (b := 0)).exists_bound_of_continuousOn
    (hcont e P π).continuousOn
  obtain ⟨m₁, hm₁⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hcont e' P' π').continuousOn
  set D := |K₂ * E'| / (2 * Real.pi ^ 2)
  have hD : 0 ≤ D := by positivity
  have hm : ∀ t ≤ 0, perturbedChernSimons P π (w t) ≤ m₀ + D := fun t ht => by
    rcases le_or_gt (-T) t with h | h
    · have := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hm₀ t ⟨h, ht⟩))
      linarith
    · have he := (hendE e t (-T) h.le (hoff _ _ (Or.inl le_rfl)) fun s hs =>
        ⟨H.frame_left s (by linarith [hs.2]), ((hends s).1 (by linarith [hs.2])).1⟩).trans
          (le_abs_self _)
      rw [integral_Icc_energy hw hw' h.le fun s hs => ((hends s).1 (by linarith [hs.2])).2,
        mul_comm, ← le_div_iff₀ hπ] at he
      have := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        (hm₀ (-T) ⟨le_rfl, by linarith⟩))
      linarith
  have hm' : ∀ t ≥ 1, -(m₁ + D) ≤ perturbedChernSimons P' π' (w t) := fun t ht => by
    rcases le_or_gt t T with h | h
    · have := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hm₁ t ⟨ht, h⟩))).1
      linarith
    · have he := (hendE e' T t h.le (hoff _ _ (Or.inr le_rfl)) fun s hs =>
        ⟨H.frame_right s (by linarith [hs.1]), ((hends s).2 (by linarith [hs.1])).1⟩).trans
          (le_abs_self _)
      rw [integral_Icc_energy hw hw' h.le fun s hs => ((hends s).2 (by linarith [hs.1])).2,
        mul_comm, ← le_div_iff₀ hπ] at he
      have := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hm₁ T ⟨hT1, le_rfl⟩))).1
      linarith
  -- bounded derivatives in gauges at the ends
  obtain ⟨J, hJ⟩ := hjet W 3 1 one_pos
  obtain ⟨J', hJ'⟩ := hjet' W 3 1 one_pos
  obtain ⟨B₃, hB₃⟩ := exists_jets_bound_of_isSmoothPath hw e (-3) 1
  obtain ⟨B₄, hB₄⟩ := exists_jets_bound_of_isSmoothPath hw e' 1 5
  have hone : ∀ f : OrientedFrame o,
      (fun r => gaugeTransform f (fun _ => (1 : ℍ[ℝ])) (w r)) = w := fun f =>
    funext fun r => gaugeTransform_const_one _
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_isFlowLine_homotopy_of_bounded H hw hw' hflow
    (B := fun k v => max (J k v) (B₃ k v)) (fun t ht => by
      rcases le_or_gt t (-3) with h | h
      · obtain ⟨c, hc, hcB⟩ := hJ w hw hw' (t - 1) (t + 2) (by linarith)
          (fun s hs => ((hends s).1 (by linarith [hs.2])).2) fun s hs i x => by
            rw [← ((hends s).1 (by linarith [hs.2])).1]
            exact hmov s i x
        exact ⟨c, hc, fun s hs k v i x => (hcB s ⟨by linarith [hs.1], by linarith [hs.2]⟩ k v i
          x).trans (le_max_left _ _)⟩
      · refine ⟨fun _ => 1, (gaugeGroup M).one_mem, fun s hs k v i x => ?_⟩
        rw [hone]
        exact (hB₃ s ⟨by linarith [hs.1], by linarith [hs.2]⟩ k v i x).trans (le_max_right _ _))
    (B' := fun k v => max (J' k v) (B₄ k v)) (fun t ht => by
      rcases le_or_gt 4 t with h | h
      · obtain ⟨c, hc, hcB⟩ := hJ' w hw hw' (t - 1) (t + 2) (by linarith)
          (fun s hs => ((hends s).2 (by linarith [hs.1])).2) fun s hs i x => by
            rw [← ((hends s).2 (by linarith [hs.1])).1]
            exact hmov s i x
        exact ⟨c, hc, fun s hs k v i x => (hcB s ⟨by linarith [hs.1], by linarith [hs.2]⟩ k v i
          x).trans (le_max_left _ _)⟩
      · refine ⟨fun _ => 1, (gaugeGroup M).one_mem, fun s hs k v i x => ?_⟩
        rw [hone]
        exact (hB₄ s ⟨by linarith [hs.1], by linarith [hs.2]⟩ k v i x).trans (le_max_right _ _))
    hm hm' hgap hgap'
  -- the limit with bubbles
  have hflowχ : ∀ K : Set ℝ, IsCompact K → ∀ᶠ n in atTop, ∀ t ∈ K, ∀ s ∈ Icc (t - 1) (t + 1),
      formVelocity (A (χ n)) s = matForm (H.frameVelocity s) (A (χ n) s) +
        starCurvature (H.frame s) (A (χ n) s) + H.gradient s (A (χ n) s) := fun K hK => by
    obtain ⟨a, ha⟩ := hK.bddBelow
    obtain ⟨b, hb⟩ := hK.bddAbove
    filter_upwards [hχ.tendsto_atTop.eventually (hflowA (a - 1) (b + 1))] with n hn t ht s hs
    exact hn s ⟨by linarith [ha ht, hs.1], by linarith [hb ht, hs.2]⟩
  have hnear : ∀ t, t ∉ S → ∀ᶠ n in atTop, ∀ i x,
      ‖movingVelocity e H.frame (A (χ n)) t i x‖ ≤ W + 1 := fun t ht =>
    (hconv {t} isCompact_singleton (by simpa using ht) 1 one_pos).mono fun n hn i x => by
      linarith [(abs_le.1 ((hn t rfl).2 i x)).2, hmov t i x]
  refine ⟨χ, p, q, w, hpq, S, l, hχ, hp, hq, ⟨fun K hK hKs hd δ hδ => ?_,
    fun K hK hKs hd δ hδ => ?_, fun K hK hd => ⟨W + 1, ?_⟩, fun s hs t ht hsS htS => ?_,
    L.one_le⟩⟩
  · filter_upwards [hconv K hK hd δ hδ, hflowχ K hK] with n hn hf t ht
    refine ⟨(hn t ht).1 e (H.frame_left t (hKs ht)), fun i x => ?_⟩
    have hA0 := (movingVelocity_eq_vectorField H (hAs _) (hA _) (hf t ht)).1 (hKs ht)
    have h := (abs_le.1 ((hn t ht).2 i x)).2
    rw [hA0.1, hA0.2, ((hends t).1 (hKs ht)).1,
      ((hends t).1 (hKs ht)).2] at h
    linarith
  · filter_upwards [hconv K hK hd δ hδ, hflowχ K hK] with n hn hf t ht
    refine ⟨(hn t ht).1 e' (H.frame_right t (hKs ht)), fun i x => ?_⟩
    have hA1 := (movingVelocity_eq_vectorField H (hAs _) (hA _) (hf t ht)).2 (hKs ht)
    have h := (abs_le.1 ((hn t ht).2 i x)).2
    rw [hA1.1, hA1.2, ((hends t).2 (hKs ht)).1,
      ((hends t).2 (hKs ht)).2] at h
    linarith
  · filter_upwards [hconv K hK hd 1 one_pos, hflowχ K hK] with n hn hf t ht i x
    rw [show starCurvature (H.frame t) (A (χ n) t) + H.gradient t (A (χ n) t) =
        movingVelocity e H.frame (A (χ n)) t by
      have hft := hf t ht t ⟨by linarith, by linarith⟩
      rw [movingVelocity_eq_of_flow H (hAs _) (hA _) hft, hft]
      abel]
    linarith [(abs_le.1 ((hn t ht).2 i x)).2, hmov t i x]
  -- the drop
  have hu := L.mem_gaugeGroup_limit
  have hdrop := L.tendsto_drop s ⟨trivial, hsS⟩ t ⟨trivial, htS⟩ (by linarith)
  have hcv := fun r (hr : r ∉ S) => (L.converges r r le_rfl fun x hx => ⟨trivial, by
    rw [Icc_self, mem_singleton_iff] at hx; exact hx ▸ hr⟩).tendstoUniformly (t := r)
      ⟨le_rfl, le_rfl⟩
  have hfs : ∀ (Z : ℝ → Form M), fixedComponents e H.frame Z s = Z s := fun Z => by
    rw [fixedComponents, symmMatrix, H.frame_left s hs, transition_self_eq_one, matForm_one]
  have hws : wB s = w s := by rw [← hfs w, hfix]
  have hl := tendsto_perturbation_value P π (fun n => hA (χ n) s) (hw' s)
    (L.mem_gaugeGroup s) (hu s) (V := W + 1) (by
      filter_upwards [hnear s hsS, hflowχ {s} isCompact_singleton] with n hn hf
      have h0 := (movingVelocity_eq_vectorField H (hAs _) (hA _) (hf s rfl)).1 hs
      rwa [h0.1, h0.2] at hn) fun i => by
    have h := hcv s hsS i
    simp only [hBdef, hfs, hws] at h
    exact h
  have hft : ∀ (Z : ℝ → Form M), matForm (e.transition e') (fixedComponents e H.frame Z t) =
      Z t := fun Z => by
    rw [fixedComponents, symmMatrix, H.frame_right t ht, matForm_transition_symm]
  have hcs : ∀ (Z : ℝ → Form M), (∀ r, IsConnection (Z r)) →
      chernSimons e (fixedComponents e H.frame Z t) = chernSimons e' (Z t) := fun Z hZ => by
    rw [fixedComponents, symmMatrix, H.frame_right t ht, chernSimons_matForm e' e (hZ t)]
  have hr := tendsto_perturbation_value P' π' (fun n => hA (χ n) t) (hw' t)
    (L.mem_gaugeGroup t) (hu t) (V := W + 1) (by
      filter_upwards [hnear t htS, hflowχ {t} isCompact_singleton] with n hn hf
      have h1 := (movingVelocity_eq_vectorField H (hAs _) (hA _) (hf t rfl)).2 ht
      rwa [h1.1, h1.2] at hn) fun i => by
    have h := tendstoUniformly_matForm e e' (hcv t htS) i
    simp only [← gaugeTransform_matForm, hBdef, ← hfix, hft] at h
    exact h
  have h := (hdrop.add hl).sub hr
  simp only [perturbedChernSimons_zero_element, hBdef, ← hfix, hfs, hcs _ hw',
    fun n => hcs (A n) (hA n), Function.comp_apply, χ] at h
  convert h using 2 with n
  · simp only [χ, Function.comp_apply]
    ring
  · simp only [Nat.cast_sum, mem_Ioo]
    ring

/-- **Solutions of bounded drop have limits with bubbles**, as their components have bounded
energy. -/
theorem exists_isContinuationBubbleLimit
    (hjet : HasJetBounds P π) (hjet' : HasJetBounds P' π')
    (hjetH : HasFieldJetBounds e (continuationField H))
    (hcross : HasFieldContinuations e (continuationField H))
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    (hgap' : ∀ γ ∈ criticalSet P' π', ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e'.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P' π' γ u) (hessian P' π' γ u) x ∂Manifold.frameVolume e'.toFun)
    {A : ℕ → ℝ → Form M} {α β : ℕ → Form M} (hA : ∀ n, H.IsFlowLine (α n) (β n) (A n))
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {E : ℝ}
    (hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n) ≤ E) :
    ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M) (h : H.IsFlowLine p q w) (S : Finset ℝ)
      (ℓ : ℝ → ℕ), StrictMono χ ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P' π' ∧
        IsContinuationBubbleLimit H (fun k => A (χ k)) (fun _ => (hA _).1) w h.1 S ℓ := by
  obtain ⟨K₁, C₁, hK₁, hen⟩ := exists_components_energy_le H
  exact exists_isContinuationBubbleLimit_of_eventually H hjet hjet' hjetH hcross hgap hgap'
    (fun n => (hA n).2.1) (fun n => (hA n).1)
    (fun a b => .of_forall fun n t _ => funext fun i => funext fun x => (hA n).2.2.1 t i x)
    (E' := K₁ * (E + C₁)) fun a b hab => .of_forall fun n =>
      (hen _ _ _ (hα n) (hβ n) (hA n) a b hab).trans
        (mul_le_mul_of_nonneg_left (by linarith [hE n]) hK₁)

/-- Deep inside a set of times on which the solutions solve the flow equation of an end, the
translates of solutions of bounded drop have bubbled limits. -/
theorem hasBubbleLimits_end {f : OrientedFrame o} {Q : PerturbationFamily f} {ρ : Q.Element}
    (hjet : HasJetBounds Q ρ) (hcross : HasContinuations Q ρ)
    (hgap : ∀ γ ∈ criticalSet Q ρ, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume f.toFun ≤ C₀ *
        ∫ x, pairInner (hessian Q ρ γ u) (hessian Q ρ γ u) x ∂Manifold.frameVolume f.toFun)
    {A : ℕ → ℝ → Form M} {α β : ℕ → Form M} (hA : ∀ n, H.IsFlowLine (α n) (β n) (A n))
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {E : ℝ}
    (hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n) ≤ E)
    {I : Set ℝ} (hI : ∀ n, ∀ t ∈ I, H.frame t = f ∧
      movingVelocity e H.frame (A n) t = formVelocity (A n) t ∧
      formVelocity (A n) t = vectorField Q ρ (A n t)) :
    HasBubbleLimits Q ρ A (fun n => (hA n).1) fun _ => I := by
  obtain ⟨K₁, C₁, hK₁, hen⟩ := exists_components_energy_le H
  obtain ⟨K, hK, hcomp⟩ := exists_energy_comparison_components H
  obtain ⟨ε, hε, hreg⟩ := exists_components_velocity_le H
  obtain ⟨C₀, hC₀, hFb⟩ := exists_isFramePathBounded_homotopy H
  intro φ τ hφ hτ
  set Z : ℕ → ℝ → Form M := fun k t => A (φ k) (τ k + t)
  have hZ : ∀ k, IsSmoothPath (Z k) := fun k i =>
    ((hA (φ k)).2.1 i).comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
  have hvel : ∀ k t, formVelocity (Z k) t = formVelocity (A (φ k)) (τ k + t) := fun k t =>
    funext fun i => funext fun x => deriv_comp_const_add (fun s => A (φ k) s i x) (τ k) t
  have hin : ∀ a b : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc a b, τ k + t ∈ I := fun a b =>
    (hτ (max |a| |b|)).mono fun k hk t ht => hk
      ⟨by linarith [ht.1, neg_abs_le a, le_max_left |a| |b|],
        by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
  have hh : ∀ k, Continuous fun s => l2Inner e (formVelocity (fixedComponents e H.frame (A k)) s)
      (formVelocity (fixedComponents e H.frame (A k)) s) := fun k =>
    continuous_energy e (isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) (hA k).2.1)
  have hle : ∀ k, ∀ t, τ k + t ∈ I →
      l2Inner f (formVelocity (Z k) t) (formVelocity (Z k) t) ≤
          K * l2Inner e (formVelocity (fixedComponents e H.frame (A (φ k))) (τ k + t))
            (formVelocity (fixedComponents e H.frame (A (φ k))) (τ k + t)) ∧
        l2Inner e (formVelocity (fixedComponents e H.frame (A (φ k))) (τ k + t))
            (formVelocity (fixedComponents e H.frame (A (φ k))) (τ k + t)) ≤
          K * l2Inner f (formVelocity (Z k) t) (formVelocity (Z k) t) := fun k t ht => by
    obtain ⟨rfl, hmv, -⟩ := hI (φ k) _ ht
    rw [hvel]
    exact (hcomp _ (hA _).2.1 (hA _).1 _ hmv).symm
  refine exists_isBubbleLimit hjet hcross hgap (A := Z) hZ (fun k t => (hA _).1 _) (fun a b => ?_)
    (ε := ε / K) (div_pos hε hK) (E := K * (K₁ * (E + C₁))) (fun a b hab => ?_) fun r hr => ?_
  · filter_upwards [hin a b] with k hk t ht
    rw [hvel]
    exact (hI (φ k) _ (hk t ht)).2.2
  · filter_upwards [hin a b] with k hk
    refine (setIntegral_mono_on (continuous_energy f (hZ k)).integrableOn_Icc
      (((hh (φ k)).comp (continuous_const.add continuous_id)).const_mul K).integrableOn_Icc
      measurableSet_Icc fun t ht => (hle k t (hk t ht)).1).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    simp only [Function.comp_apply, Pi.add_apply, id_eq]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_add_left
        (fun s => l2Inner e (formVelocity (fixedComponents e H.frame (A (φ k))) s)
          (formVelocity (fixedComponents e H.frame (A (φ k))) s)) (τ k),
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact (hen _ _ _ (hα _) (hβ _) (hA (φ k)) _ _ (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hE (φ k)]) hK₁)
  · obtain ⟨V, hV⟩ := hreg r hr
    refine ⟨3 * C₀ * |V|, fun a b => ?_⟩
    filter_upwards [hin (a - r) (b + r)] with k hk t₀ ht₀ hsmall i x
    have hwin : ∀ t ∈ Icc (t₀ - r) (t₀ + r), τ k + t ∈ I := fun t ht =>
      hk t ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩
    have hb := hV (A (φ k)) (hA _).2.1 (hA _).1 (τ k + t₀)
      (fun _ _ => .of_forall fun t => funext fun i => funext fun x => (hA (φ k)).2.2.1 t i x) (by
        rw [show τ k + t₀ - r = τ k + (t₀ - r) by ring,
          show τ k + t₀ + r = τ k + (t₀ + r) by ring, ← intervalIntegral.integral_comp_add_left]
        refine (intervalIntegral.integral_mono_on (by linarith)
          (((hh (φ k)).comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
          (((continuous_energy f (hZ k)).const_mul K).intervalIntegrable _ _)
          fun t ht => (hle k t (hwin t ht)).2).trans ?_
        rw [intervalIntegral.integral_const_mul, mul_comm]
        exact (le_div_iff₀ hK).1 hsmall)
    rw [hvel, ← (hI (φ k) _ (hwin t₀ ⟨by linarith, by linarith⟩)).2.1]
    exact ((norm_matForm_le (fun a b => (hFb.entries _ x a b).1) _ i).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hb j x).trans (le_abs_self V))
        hC₀)).trans_eq (by simp; ring)

/-- **The translates in the two ends have bubbled limits**, for solutions of bounded drop, given
jet bounds, continuation across a bad time and gaps at critical points for both ends. -/
theorem hasBubbleLimits_continuation
    (hjet : HasJetBounds P π) (hjet' : HasJetBounds P' π')
    (hcross : HasContinuations P π) (hcross' : HasContinuations P' π')
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    (hgap' : ∀ γ ∈ criticalSet P' π', ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e'.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P' π' γ u) (hessian P' π' γ u) x ∂Manifold.frameVolume e'.toFun)
    {A : ℕ → ℝ → Form M} {α β : ℕ → Form M} (hA : ∀ n, H.IsFlowLine (α n) (β n) (A n))
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {E : ℝ}
    (hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P' π' (β n) ≤ E) :
    HasBubbleLimits P π A (fun n => (hA n).1) (fun _ => Iic 0) ∧
      HasBubbleLimits P' π' A (fun n => (hA n).1) fun _ => Ici 1 := by
  have h := fun n t => movingVelocity_eq_vectorField H (hA n).2.1 (hA n).1 (t := t)
    fun s _ => funext fun i => funext fun x => (hA n).2.2.1 s i x
  exact ⟨hasBubbleLimits_end H hjet hcross hgap hA hα hβ hE
      fun n t ht => ⟨H.frame_left t ht, (h n t).1 ht⟩,
    hasBubbleLimits_end H hjet' hcross' hgap' hA hα hβ hE
      fun n t ht => ⟨H.frame_right t ht, (h n t).2 ht⟩⟩

end FarTopology.InstantonClosed

end
