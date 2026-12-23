/-
Limits of solutions of converging paths of frames and gradients with bounded drop.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GradientFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ComponentsDescent
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBubbleLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VanishingField

/-!
# Limits with bubbles in a window of moving frames

Let the frames be the first and the gradients those of one perturbation outside a window, and let
solutions at converging parameters have bounded drop.  Their components have bounded energy.  So
on the line a subsequence converges off finitely many bad times to a solution at the limit
parameters between critical points, seen outside an interval as a limit which loses what the
bubbles carry.  If it loses less than one, no bubbles form and the velocity in fixed components is
bounded on every window.

## Main results

* `FarTopology.InstantonClosed.isFieldLimit_componentsField`: the fields converge.
* `FarTopology.InstantonClosed.exists_window_energy_le`: the components have bounded energy.
* `FarTopology.InstantonClosed.exists_windowLimit`: the limit outside an interval.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {R : ℝ}

omit [T2Space M] in
/-- **Outside the window**, also at its ends, the components of a solution have its velocity and
it solves the equation of the perturbation. -/
theorem pathSolution_outside {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
    (hF : IsSmoothFramePath e F) (hFe : ∀ t, R ≤ |t| → F t = e)
    (hGe : ∀ t, R < |t| → G t = P.gradient π) {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t))
    (hflow : ∀ t, formVelocity A t = pathField e F G t (A t)) {t : ℝ} (ht : R ≤ |t|) :
    fixedComponents e F A t = A t ∧
      formVelocity (fixedComponents e F A) t = formVelocity A t ∧
      formVelocity A t = vectorField P π (A t) := by
  have hfix : ∀ s, R ≤ |s| → fixedComponents e F A s = A s := fun s hs => by
    rw [fixedComponents, symmMatrix, hFe s hs, transition_self_eq_one]
    exact matForm_one _
  obtain ⟨U, hU, htU⟩ : ∃ U : Set ℝ, (∀ s ∈ U, R < |s|) ∧ t ∈ closure U := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      exact ⟨Ioi t, fun s hs => ht.trans_lt (lt_of_lt_of_le hs (le_abs_self s)),
        by simp [closure_Ioi]⟩
    · rw [abs_of_nonpos h] at ht
      exact ⟨Iio t, fun s hs => ht.trans_lt (lt_of_lt_of_le (neg_lt_neg hs) (neg_le_abs s)),
        by simp [closure_Iio]⟩
  refine ⟨hfix t ht, funext fun i => funext fun x => ?_, formVelocity_eq_of_closure hA hA'
    (fun s hs => (hflow s).trans (pathField_of_lt_abs hFe hGe (hU s hs) _)) t htU⟩
  refine EqOn.closure (f := fun s => formVelocity (fixedComponents e F A) s i x)
    (g := fun s => formVelocity A s i x) (fun s hs => ?_)
    (contDiff_time (isSmoothPath_formVelocity (isSmoothPath_fixedComponents hF hA) i) x).continuous
    (contDiff_time (isSmoothPath_formVelocity hA i) x).continuous htU
  have hev : ∀ᶠ r in 𝓝 s, fixedComponents e F A r = A r :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds (hU s hs))).mono fun r hr =>
      hfix r hr.le
  exact congrFun (congrFun (eventually_formVelocity_iterate_eq hev 1).self_of_nhds i) x

variable {F : ℝ → ℝ → OrientedFrame o}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  {X : Type*} [TopologicalSpace X] {G : X → ℝ → Form M → Form M}
  {s : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))

include hF hs

omit [T2Space M] [CompactSpace M] in
/-- **The fields along converging parameters converge**, if the limit is a flow field. -/
theorem isFieldLimit_componentsField (hG : IsGradientFamily P π R G) {q : ℕ → X} {x₀ : X}
    (hq : Tendsto q atTop (𝓝 x₀)) (hX : IsFlowField e (componentsField e (F s₀) (G x₀))) :
    IsFieldLimit e (fun n => componentsField e (F (s n)) (G (q n)))
      (componentsField e (F s₀) (G x₀)) where
  isFlowField := hX
  covariant n t B g hB hg := componentsField_gaugeTransform hg t hB (hG.covariant _ g hg t B hB)
  tendsto φ hφ t x B L hB hL h0 h1 a := by
    have hf : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × M => e.transition (F p.1 t) p.2 a b := fun a b =>
      (hF a b).comp (f := fun p : ℝ × M => ((p.1, t), p.2))
        (((contDiff_id.prodMk contDiff_const).comp_contMDiff contMDiff_fst).prodMk contMDiff_snd)
    have hp := isSmoothFramePath_of_smooth (F := fun r => F r t) hf
    have hpar : Tendsto (fun n => s (φ n)) atTop (𝓝 s₀) := hs.comp hφ.tendsto_atTop
    refine tendsto_componentsField_frames t x (fun b c => ?_) (fun b c => ?_)
      (fun b => (h0 b).tendsto_at x) h1
      (fun b => hG.tendsto (fun n => q (φ n)) x₀ (hq.comp hφ.tendsto_atTop) t B L hB hL h0 b x) a
    · exact ((contDiff_time (hp.smooth_cofactor b c) x).continuous.tendsto s₀).comp hpar
    · exact ((contDiff_time (hp.smooth_symm b c) x).continuous.tendsto s₀).comp hpar

variable {L : ℝ} (hGb : ∀ x, IsBoundedGradient e (G x) L) (hR : 0 ≤ R)
  (hFe : ∀ r t, R ≤ |t| → F r t = e) (hGe : ∀ x t, R < |t| → G x t = P.gradient π)

include hGb hR hFe hGe

omit [TopologicalSpace X] in
/-- Solutions at converging parameters with bounded drop have components of bounded energy. -/
theorem exists_window_energy_le {q : ℕ → X} {α β : ℕ → Form M} {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsPathSolution e (F (s n)) (G (q n)) (α n) (β n) (A n))
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {E : ℝ}
    (hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E) :
    ∃ E', ∀ n a b, a ≤ b → ∫ t in Icc a b,
      l2Inner e (formVelocity (fixedComponents e (F (s n)) (A n)) t)
        (formVelocity (fixedComponents e (F (s n)) (A n)) t) ≤ E' := by
  obtain ⟨C, hC, hFb⟩ := exists_isFramePathBounded_family (e₀ := e) (e₁ := e) hF
    hs.isCompact_insert_range (c := -R) (d := R)
    (fun r _ t ht => hFe r t (by linarith [neg_le_abs t]))
    fun r _ t ht => hFe r t (by linarith [le_abs_self t])
  obtain ⟨K, C', hK, hen⟩ := exists_pathSolution_energy_le (e := e) π (L := L) hC hR
  exact ⟨K * (E + C'), fun n a b hab => (hen _ _ (hFb _ (mem_insert_of_mem _ (mem_range_self n)))
    (hGb _).bound (hFe _) (hGe _) _ _ _ (hα n) (hβ n) (hA n) a b hab).trans
      (mul_le_mul_of_nonneg_left (by linarith [hE n]) hK)⟩

variable [ConnectedSpace M]

/-- **A subsequence of solutions of bounded drop converges outside an interval** to a solution at
the limit parameters between critical points; if it loses less than one, the velocity in fixed
components is bounded on every window. -/
theorem exists_windowLimit (hG : IsGradientFamily P π R G) (hjet : HasJetBounds P π)
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    {q : ℕ → X} {x₀ : X} (hq : Tendsto q atTop (𝓝 x₀))
    (hX : IsFlowField e (componentsField e (F s₀) (G x₀)))
    (hL : 0 ≤ L)
    (hjetF : HasUniformJetBounds e fun n => componentsField e (F (s n)) (G (q n)))
    (hcrossF : ∀ φ : ℕ → ℕ, StrictMono φ → HasContinuationsAlong e
      (fun n => componentsField e (F (s (φ n))) (G (q (φ n)))) (componentsField e (F s₀) (G x₀)))
    {α β : ℕ → Form M} {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsPathSolution e (F (s n)) (G (q n)) (α n) (β n) (A n))
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {E : ℝ}
    (hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E) :
    ∃ (χ : ℕ → ℕ) (p p' : Form M) (w : ℝ → Form M)
      (hw : IsPathSolution e (F s₀) (G x₀) p p' w) (R' L' : ℝ),
      StrictMono χ ∧ 0 ≤ L' ∧ p ∈ criticalSet P π ∧ p' ∈ criticalSet P π ∧
      IsOuterLimit P π P π (fun n => A (χ n)) (fun n => (hA (χ n)).1) w hw.1 R' L' ∧
      (L' < 1 → ∀ T : ℝ, ∃ V, ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T, ∀ i x,
        ‖formVelocity (fixedComponents e (F (s (χ n))) (A (χ n))) t i x‖ ≤ V) := by
  obtain ⟨E', hE'⟩ := exists_window_energy_le hF hs hGb hR hFe hGe hA hα hβ hE
  obtain ⟨c, hc⟩ := hs.isCompact_insert_range.bddBelow
  obtain ⟨d, hd⟩ := hs.isCompact_insert_range.bddAbove
  have hmem : ∀ n, s n ∈ Icc c d := fun n =>
    ⟨hc (mem_insert_of_mem _ (mem_range_self n)), hd (mem_insert_of_mem _ (mem_range_self n))⟩
  have hleft : ∀ r ∈ Icc c d, ∀ t < -R, F r t = e := fun r _ t ht =>
    hFe r t (by linarith [neg_le_abs t])
  have hright : ∀ r ∈ Icc c d, ∀ t, R < t → F r t = e := fun r _ t ht =>
    hFe r t (by linarith [le_abs_self t])
  obtain ⟨C₀, hC₀, hFb⟩ := exists_isFramePathBounded_family hF isCompact_Icc hleft hright
  obtain ⟨ε, hε, hreg⟩ := exists_components_velocity_le_family hF hleft hright hL
  have hp := fun r => isSmoothFramePath_member (e := e) hF r
  set B : ℕ → ℝ → Form M := fun n => fixedComponents e (F (s n)) (A n) with hBdef
  have hB : ∀ n, IsSmoothPath (B n) := fun n => isSmoothPath_fixedComponents (hp _) (hA n).2.1
  have hB' : ∀ n t, IsConnection (B n t) := fun n => isConnection_fixedComponents (hA n).1
  have hflowB : ∀ n t, formVelocity (B n) t =
      componentsField e (F (s n)) (G (q n)) t (B n t) := fun n t =>
    (formVelocity_eq_componentsField_iff (hp _) (hA n).2.1 (hA n).1 t).2
      (funext fun i => funext fun x => (hA n).2.2.1 t i x)
  -- bounded energy, so finitely many bad times
  obtain ⟨φ, S, hφ, hgood, hconc⟩ := exists_badTimes (fun n => continuous_energy e (hB n))
    (fun n t => l2Inner_self_nonneg _) hε fun a b hab => .of_forall fun n => hE' n a b hab
  have hVint : ∀ t, ∀ η > 0, Disjoint (Icc (t - η) (t + η)) (S : Set ℝ) →
      ∃ C, ∀ᶠ n in atTop, ∀ r ∈ Icc (t - η) (t + η), ∀ i x,
        ‖formVelocity (B (φ n)) r i x‖ ≤ C := fun t η _ hdis => by
    obtain ⟨r, hr, hsmall⟩ := hgood _ _ hdis
    obtain ⟨V, hV⟩ := hreg r hr
    exact ⟨V, hsmall.mono fun n hn τ hτ => hV _ (hmem _) _ (A (φ n)) (hGb _) (hA _).2.1 (hA _).1
      τ (fun _ _ => .of_forall (hflowB _)) (hn τ hτ)⟩
  obtain ⟨φ₂, hφ₂, wB, g, u, l, W⟩ := exists_piecewise_limit P P.zero hX
    (Xs := fun n => componentsField e (F (s (φ n))) (G (q (φ n))))
    (isDescentFamily_componentsField (F := fun n => F (s (φ n))) (G := fun n => G (q (φ n))) hC₀
      (fun n => hFb _ (hmem _)) fun n => (hGb _).bound)
    (fun ψ hψ => hasLocalLimits ((isFieldLimit_componentsField hF hs hG hq hX).comp (hφ.comp hψ))
      fun V L δ hδ => (hjetF V L δ hδ).imp fun B hB n => hB (φ (ψ n)))
    (fun ψ hψ => hcrossF (φ ∘ ψ) (hφ.comp hψ)) (fun n => hB (φ n)) (fun n => hB' (φ n))
    (fun a b => .of_forall fun n t _ => hflowB (φ n) t) hε
    (fun a b hab => .of_forall fun n => hE' (φ n) a b hab) S isOpen_univ ordConnected_univ
    univ_nonempty (subset_univ _)
    (fun K hK hKc => exists_bound_of_intervals hVint hKc (disjoint_left.2 fun t ht => (hK ht).2))
    hconc
  set χ := φ ∘ φ₂
  have hχ : StrictMono χ := hφ.comp hφ₂
  -- the limit solves the equation
  have hwB : IsSmoothPath wB := fun i =>
    contMDiffOn_univ.1 (by simpa using W.isSolutionOn.smooth i)
  have hwB' : ∀ t, IsConnection (wB t) := fun t => W.isSolutionOn.isConnection t trivial
  set w : ℝ → Form M := fun t => matForm (pathMatrix e (F s₀) t) (wB t) with hwdef
  have hw : IsSmoothPath w := isSmoothPath_matForm (hp s₀).smooth hwB
  have hw' : ∀ t, IsConnection (w t) := fun t => isConnection_matForm e (F s₀ t) (hwB' t)
  have hfix : fixedComponents e (F s₀) w = wB := funext fun t =>
    matForm_transition_symm e (F s₀ t) (wB t)
  have hflow : ∀ t, formVelocity w t = pathField e (F s₀) (G x₀) t (w t) := fun t =>
    (formVelocity_eq_componentsField_iff (hp s₀) hw hw' t).1
      (by rw [hfix]; exact W.isSolutionOn.flow t trivial)
  have houtw := fun t (ht : R ≤ |t|) =>
    pathSolution_outside (hp s₀) (hFe _) (hGe _) hw hw' hflow ht
  have houtA := fun n t (ht : R ≤ |t|) => pathSolution_outside (hp (s n)) (hFe _) (hGe _)
    (hA n).2.1 (hA n).1 (fun r => funext fun i => funext fun x => (hA n).2.2.1 r i x) ht
  -- convergence outside an interval which contains the bad times
  set T₀ := R + ∑ r ∈ S, |r| + 1 with hT₀def
  have hST : ∀ r ∈ S, |r| < T₀ := fun r hr => by
    linarith [Finset.single_le_sum (f := fun y : ℝ => |y|) (fun _ _ => abs_nonneg _) hr]
  have hT₀ : R < T₀ := by
    linarith [Finset.sum_nonneg fun r (_ : r ∈ S) => abs_nonneg r]
  have hoff : ∀ K : Set ℝ, (∀ t ∈ K, T₀ ≤ |t|) → Disjoint K (S : Set ℝ) := fun K hK =>
    disjoint_left.2 fun t ht hts => (hST t hts).not_ge (hK t ht)
  have hnorm : ∀ K : Set ℝ, IsCompact K → (∀ t ∈ K, T₀ ≤ |t|) → ∀ δ > 0,
      ∀ᶠ n in atTop, ∀ t ∈ K,
        dist (GaugeSpace.point (e := e) (A (χ n) t) ((hA _).1 t))
          (GaugeSpace.point (w t) (hw' t)) ≤ δ ∧
        ∀ i x, |‖vectorField P π (A (χ n) t) i x‖ - ‖vectorField P π (w t) i x‖| ≤ δ := by
    intro K hK hKT δ hδ
    refine (eventually_forall_of_intervals (q := fun n t => T₀ ≤ |t| →
        dist (GaugeSpace.point (e := e) (A (χ n) t) ((hA _).1 t))
          (GaugeSpace.point (w t) (hw' t)) ≤ δ ∧
        ∀ i x, |‖vectorField P π (A (χ n) t) i x‖ - ‖vectorField P π (w t) i x‖| ≤ δ)
      hK (hoff K hKT) fun t η hη hdis => ?_).mono fun n hn t ht => hn t ht (hKT t ht)
    have hab : t - η ≤ t + η := by linarith
    have hcv := W.converges _ _ hab fun r hr => ⟨trivial, disjoint_left.1 hdis hr⟩
    have hu := W.mem_gaugeGroup_limit (t - η)
    have hgn := W.mem_gaugeGroup (t - η)
    filter_upwards [hcv.eventually_dist_point_le (fun n => hB' (χ n)) hgn Subset.rfl isCompact_Icc
        (fun r _ => isConnection_gaugeTransform e hu (hwB' r)) hδ,
      hcv.eventually_norm_formVelocity (fun n => hB (χ n)) hgn Subset.rfl isCompact_Icc hδ]
      with n h0 h1 r hr hrT
    have hrR : R ≤ |r| := hT₀.le.trans hrT
    obtain ⟨e1, e2, e3⟩ := houtA (χ n) r hrR
    obtain ⟨w1, w2, w3⟩ := houtw r hrR
    rw [hfix] at w1 w2
    refine ⟨?_, fun i x => ?_⟩
    · have h := h0 r hr
      rw [GaugeSpace.point_gaugeTransform (hwB' r) hu] at h
      simp only [χ, Function.comp_apply] at e1 ⊢
      simp only [hBdef, e1, w1] at h
      exact h
    · have h := h1 r hr i x
      rw [(isSmoothPath_gaugeTransform hwB hu).2, norm_star_mul_mul hu] at h
      simp only [w2, w3, hBdef] at h
      change |‖formVelocity (fixedComponents e (F (s (χ n))) (A (χ n))) r i x‖ - _| ≤ δ at h
      rwa [e2, e3] at h
  -- the drops of the perturbed functional
  set Φ : ℝ → ℝ := fun t => perturbedChernSimons P π (w t)
  have hdrop : ∀ a b : ℝ, a < b → T₀ ≤ |a| → T₀ ≤ |b| → Tendsto (fun n =>
      perturbedChernSimons P π (A (χ n) a) - perturbedChernSimons P π (A (χ n) b)) atTop
      (𝓝 (Φ a - Φ b + ∑ r ∈ S.filter (· ∈ Ioo a b), (l r : ℝ))) := by
    intro a b hab ha hb
    have hvalue : ∀ t, T₀ ≤ |t| → Tendsto (fun n =>
        perturbedChernSimons P π (A (χ n) t) - chernSimons e (A (χ n) t)) atTop
        (𝓝 (Φ t - chernSimons e (w t))) := fun t ht => by
      obtain ⟨V, hV⟩ : ∃ V, ∀ i x, ‖vectorField P π (w t) i x‖ ≤ V :=
        ⟨_, fun i x => norm_le_supNorm
          (fun j => (isConnection_vectorField P π (hw' t) j).1.continuous) i x⟩
      refine tendsto_perturbation_value P π (fun n => (hA (χ n)).1 t) (hw' t)
        (W.mem_gaugeGroup t) (W.mem_gaugeGroup_limit t) (V := V + 1)
        ((hnorm {t} isCompact_singleton (by simpa using ht) 1 one_pos).mono fun n hn i x => by
          linarith [(abs_le.1 ((hn t rfl).2 i x)).2, hV i x]) fun i => ?_
      have h := ((W.converges t t le_rfl fun x hx => ⟨trivial, by
        rw [Icc_self, mem_singleton_iff] at hx
        exact fun hS => (hST _ (hx ▸ hS)).not_ge ht⟩).tendstoUniformly (t := t) ⟨le_rfl, le_rfl⟩) i
      have w1 := (houtw t (hT₀.le.trans ht)).1
      rw [hfix] at w1
      simp only [hBdef, w1, fun n => (houtA (φ (φ₂ n)) t (hT₀.le.trans ht)).1] at h
      exact h
    have hcs := W.tendsto_drop a ⟨trivial, fun hS => (hST _ hS).not_ge ha⟩ b
      ⟨trivial, fun hS => (hST _ hS).not_ge hb⟩ hab
    have w1 := fun t ht => (houtw t ht).1
    simp only [hfix] at w1
    have h := (hcs.add (hvalue a ha)).sub (hvalue b hb)
    simp only [perturbedChernSimons_zero_element, hBdef, w1 a (hT₀.le.trans ha),
      w1 b (hT₀.le.trans hb), fun n => (houtA (φ (φ₂ n)) a (hT₀.le.trans ha)).1,
      fun n => (houtA (φ (φ₂ n)) b (hT₀.le.trans hb)).1, χ, Function.comp_apply] at h
    simp only [Φ, χ, Function.comp_apply]
    convert h using 2 with n
    · ring
    · push_cast
      ring
  -- so on each side the functional of the limit is bounded
  set D := E' / (2 * Real.pi ^ 2)
  have hside : ∀ a b : ℝ, a < b → (b ≤ -T₀ ∨ T₀ ≤ a) → Φ a - Φ b ≤ D := by
    intro a b hab hor
    have habs : ∀ t ∈ Icc a b, T₀ ≤ |t| := fun t ht => by
      rcases hor with h | h
      exacts [by linarith [ht.2, neg_le_abs t], by linarith [ht.1, le_abs_self t]]
    have hlim := hdrop a b hab (habs a ⟨le_rfl, hab.le⟩) (habs b ⟨hab.le, le_rfl⟩)
    rw [Finset.filter_false_of_mem fun r hr hrab => (hST r hr).not_ge
      (habs r (Ioo_subset_Icc_self hrab)), Finset.sum_empty, add_zero] at hlim
    refine le_of_tendsto hlim (.of_forall fun n => (drop_mem_Icc (hA _).2.1 (hA _).1 hab.le
      (fun t ht => (houtA _ t (hT₀.le.trans (habs t ht))).2.2)
      (le_of_eq_of_le (setIntegral_congr_fun measurableSet_Icc fun t ht => ?_)
        (hE' (χ n) a b hab.le))).2)
    simp only [(houtA _ t (hT₀.le.trans (habs t ht))).2.1]
  have hflowout : ∀ t, T₀ ≤ |t| → formVelocity w t = vectorField P π (w t) := fun t ht =>
    (houtw t (hT₀.le.trans ht)).2.2
  have hanti : ∀ a b : ℝ, a ≤ b → (b ≤ -T₀ ∨ T₀ ≤ a) → Φ b ≤ Φ a := fun a b hab hor =>
    sub_nonneg.1 (drop_mem_Icc hw hw' hab (fun t ht => hflowout t (by
      rcases hor with h | h
      exacts [by linarith [ht.2, neg_le_abs t], by linarith [ht.1, le_abs_self t]])) le_rfl).1
  have hT0 : 0 ≤ T₀ := hR.trans hT₀.le
  have hD : 0 ≤ D := div_nonneg ((integral_nonneg fun t => l2Inner_self_nonneg _).trans
    (hE' 0 0 0 le_rfl)) (by positivity)
  have hm : ∀ t ≤ -T₀, Φ t ≤ Φ (-T₀) + D := fun t ht => by
    rcases ht.eq_or_lt with rfl | hlt
    exacts [le_add_of_nonneg_right hD, by linarith [hside t _ hlt (Or.inl le_rfl)]]
  have hm' : ∀ t ≥ T₀, Φ T₀ - D ≤ Φ t := fun t ht => by
    rcases (show T₀ ≤ t from ht).eq_or_lt with rfl | hlt
    exacts [sub_le_self _ hD, by linarith [hside _ t hlt (Or.inr le_rfl)]]
  -- far out its velocity is bounded, so it runs between critical points
  obtain ⟨ε₁, hε₁, hsmall⟩ := exists_velocity_le_of_small P π
  obtain ⟨V₁, hV₁⟩ := hsmall 1 one_pos
  obtain ⟨T₁, hT₁, hvel⟩ : ∃ T₁ ≥ T₀, ∀ t, T₁ ≤ |t| → ∀ i x, ‖formVelocity w t i x‖ ≤ V₁ := by
    have hlo : Antitone fun t => Φ (min t (-T₀)) := fun a b hab =>
      hanti _ _ (min_le_min_right _ hab) (Or.inl (min_le_right _ _))
    have hhi : Antitone fun t => Φ (max t T₀) := fun a b hab =>
      hanti _ _ (max_le_max_right _ hab) (Or.inr (le_max_right _ _))
    have hbot := tendsto_atBot_ciSup hlo ⟨Φ (-T₀) + D, by
      rintro _ ⟨t, rfl⟩
      exact hm _ (min_le_right _ _)⟩
    have htop := tendsto_atTop_ciInf hhi ⟨Φ T₀ - D, by
      rintro _ ⟨t, rfl⟩
      exact hm' _ (le_max_right _ _)⟩
    have hδ : 0 < ε₁ / (2 * Real.pi ^ 2) := by positivity
    have hbot' := ((hbot.comp (tendsto_atBot_add_const_right _ (-1) tendsto_id)).sub
      (hbot.comp (tendsto_atBot_add_const_right _ 1 tendsto_id))).eventually
        (gt_mem_nhds (by rwa [sub_self]))
    have htop' := ((htop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).sub
      (htop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))).eventually
        (gt_mem_nhds (by rwa [sub_self]))
    obtain ⟨a, ha⟩ := eventually_atBot.1 hbot'
    obtain ⟨b, hb⟩ := eventually_atTop.1 htop'
    refine ⟨max (T₀ + 1) (max (-a) b), (lt_add_one T₀).le.trans (le_max_left _ _),
      fun t ht i x => ?_⟩
    have ht0 : T₀ + 1 ≤ |t| := (le_max_left _ _).trans ht
    have hta : -a ≤ |t| ∧ b ≤ |t| := max_le_iff.1 ((le_max_right _ _).trans ht)
    have hwin : ∀ r ∈ Icc (t - 1) (t + 1), T₀ ≤ |r| := fun r hr => by
      rcases lt_abs.1 (show T₀ < |t| by linarith) with h | h
      · rw [abs_of_pos (show 0 < t by linarith)] at ht0
        linarith [hr.1, le_abs_self r]
      · rw [abs_of_neg (show t < 0 by linarith)] at ht0
        linarith [hr.2, neg_le_abs r]
    refine hV₁ w hw hw' t (fun r hr => hflowout r (hwin r hr)) ?_ i x
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      integral_Icc_energy hw hw' (by linarith) fun r hr => hflowout r (hwin r hr)]
    have hdiff : Φ (t - 1) - Φ (t + 1) ≤ ε₁ / (2 * Real.pi ^ 2) := by
      rcases le_total t 0 with h | h
      · rw [abs_of_nonpos h] at ht0 hta
        have := ha t (by linarith [hta.1])
        simp only [Function.comp_apply, id_eq] at this
        rw [min_eq_left (by linarith), min_eq_left (by linarith), ← sub_eq_add_neg] at this
        exact this.le
      · rw [abs_of_nonneg h] at ht0 hta
        have := hb t hta.2
        simp only [Function.comp_apply, id_eq] at this
        rw [max_eq_left (by linarith), max_eq_left (by linarith), ← sub_eq_add_neg] at this
        exact this.le
    rw [le_div_iff₀ (by positivity)] at hdiff
    linarith
  obtain ⟨J, hJ⟩ := hjet V₁ 3 1 one_pos
  have hjets : ∀ t, (t ≤ -T₁ - 3 ∨ T₁ + 3 ≤ t) → ∃ h ∈ gaugeGroup M, ∀ r ∈ Icc t (t + 1),
      ∀ k v i x, ‖e.iteratedDeriv v
        (formVelocity^[k] (fun r => gaugeTransform e h (w r)) r i) x‖ ≤ J k v := fun t ht => by
    have habs : ∀ r ∈ Icc (t - 1) (t + 2), T₁ ≤ |r| := fun r hr => by
      rcases ht with h | h
      exacts [by linarith [hr.2, neg_le_abs r], by linarith [hr.1, le_abs_self r]]
    obtain ⟨h, hh, hhB⟩ := hJ w hw hw' (t - 1) (t + 2) (by linarith)
      (fun r hr => hflowout r ((show T₀ ≤ T₁ from hT₁).trans (habs r hr)))
      fun r hr => hvel r (habs r hr)
    exact ⟨h, hh, fun r hr => hhB r ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  have hT₁' : T₀ ≤ T₁ := hT₁
  obtain ⟨p, hp', hps⟩ := exists_end_atBot (b := -T₁ - 3) hw hw'
    (fun t ht => hflowout t (by linarith [neg_le_abs t])) (fun t ht => hjets t (Or.inl ht))
    (m := Φ (-T₀) + D) (fun t ht => hm t (by linarith)) (fun r hr =>
      exists_gauge_near_critical_along (S := Iic (-T₁ - 3)) hw'
        ⟨J 0, fun t ht => (hjets t (Or.inl ht)).imp fun h hh =>
          ⟨hh.1, fun v i x => hh.2 t ⟨le_rfl, (lt_add_one t).le⟩ 0 v i x⟩⟩ hr) hgap
  obtain ⟨p', hp'', hps'⟩ := exists_end_atTop (a := T₁ + 3) hw hw'
    (fun t ht => hflowout t (by linarith [le_abs_self t])) (fun t ht => hjets t (Or.inr ht))
    (m := Φ T₀ - D) (fun t ht => hm' t (by linarith)) (fun r hr =>
      exists_gauge_near_critical_along (S := Ici (T₁ + 3)) hw'
        ⟨J 0, fun t ht => (hjets t (Or.inr ht)).imp fun h hh =>
          ⟨hh.1, fun v i x => hh.2 t ⟨le_rfl, (lt_add_one t).le⟩ 0 v i x⟩⟩ hr) hgap
  -- the limit outside the interval
  refine ⟨χ, p, p', w, ⟨hw', hw, fun t a x => congrFun (congrFun (hflow t) a) x, hps, hps'⟩, T₀,
    ∑ r ∈ S, (l r : ℝ), hχ, Finset.sum_nonneg fun r _ => Nat.cast_nonneg _, hp', hp'',
    ⟨fun K hK hKc δ hδ => ?_, fun K hK hKc δ hδ => ?_, fun a ha b hb => ?_⟩, fun hlt T => ?_⟩
  · refine (hnorm K hKc (fun t ht => ?_) δ hδ).mono fun n hn t ht =>
      ⟨(hn t ht).1, fun i x => by linarith [(abs_le.1 ((hn t ht).2 i x)).2]⟩
    linarith [mem_Iio.1 (hK ht), neg_le_abs t]
  · refine (hnorm K hKc (fun t ht => ?_) δ hδ).mono fun n hn t ht =>
      ⟨(hn t ht).1, fun i x => by linarith [(abs_le.1 ((hn t ht).2 i x)).2]⟩
    linarith [mem_Ioi.1 (hK ht), le_abs_self t]
  · have h := hdrop a b (by linarith) (by linarith [neg_le_abs a]) (by linarith [le_abs_self b])
    rwa [Finset.filter_true_of_mem fun r hr => show r ∈ Ioo a b from
      ⟨by linarith [(abs_lt.1 (hST r hr)).1], by linarith [(abs_lt.1 (hST r hr)).2]⟩] at h
  · have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => hlt.not_ge
      (le_trans (by exact_mod_cast W.one_le r hr)
        (Finset.single_le_sum (f := fun r => (l r : ℝ)) (fun r _ => Nat.cast_nonneg _) hr))
    obtain ⟨V, hV⟩ := exists_bound_of_intervals hVint (isCompact_Icc (a := -T) (b := T))
      (by simp [hS])
    exact ⟨V, hφ₂.tendsto_atTop.eventually hV⟩

end FarTopology.InstantonClosed

end
