/-
Solutions of interpolating data in the components of the first frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationFlowField
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking

/-!
# Ends of solutions in fixed components

A smooth path which solves the equation of interpolating data in the components of the first frame
and whose velocities decay exponentially with all derivatives is, in the moving components, a
solution between critical points.  Conversely the velocity in fixed components of every solution
decays exponentially.  The field of the equation passes to uniform limits.

## Main results

* `FarTopology.InstantonClosed.tendsto_continuationField`: limits of the field.
* `FarTopology.InstantonClosed.exists_isFlowLine_of_components_decay`: the solution.
* `FarTopology.InstantonClosed.exists_norm_velocity_components_le`: decay of every solution.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

/-- Up to the time zero the components in the first frame are the components. -/
theorem fixedComponents_of_nonpos (A : ℝ → Form M) {t : ℝ} (ht : t ≤ 0) :
    fixedComponents e H.frame A t = A t := by
  rw [fixedComponents, symmMatrix, H.frame_left t ht, transition_self_eq_one]
  exact matForm_one _

variable [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
/-- A solution solves the equation of the field in the components of the first frame. -/
theorem formVelocity_components_of_isFlowLine {α β : Form M} {A : ℝ → Form M}
    (h : H.IsFlowLine α β A) (t : ℝ) :
    formVelocity (fixedComponents e H.frame A) t =
      continuationField H t (fixedComponents e H.frame A t) :=
  (formVelocity_fixedComponents_eq_iff H isOpen_univ (fun i => (h.2.1 i).contMDiffOn)
    (fun s _ => h.1 s) (mem_univ t)).2 (funext fun a => funext fun x => h.2.2.1 t a x)

/-- **The field passes to limits** of connections converging uniformly and, with their first
derivatives, at a point. -/
theorem tendsto_continuationField (t : ℝ) {B : ℕ → Form M} (hB : ∀ n, IsConnection (B n))
    {L : Form M} (hL : IsConnection L) (x : M)
    (hd : ∀ i j, Tendsto (fun n => e.deriv i (B n j) x) atTop (𝓝 (e.deriv i (L j) x)))
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i y, ‖B n i y - L i y‖ ≤ ε) (a : Fin 3) :
    Tendsto (fun n => continuationField H t (B n) a x) atTop
      (𝓝 (continuationField H t L a x)) := by
  obtain ⟨K, hK⟩ := (isFlowField_continuationField H).lipschitz t 0 a x (∑ i, ‖L i x‖ + 1)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set η := min 1 (ε / (|K| + 1))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hd' : ∀ᶠ n in atTop, ∀ b j, ‖e.deriv b (B n j) x - e.deriv b (L j) x‖ ≤ η :=
    eventually_all.2 fun b => eventually_all.2 fun j =>
      ((tendsto_iff_norm_sub_tendsto_zero.1 (hd b j)).eventually (ge_mem_nhds hη))
  filter_upwards [hd', hunif η hη] with n hn hn'
  have hR : ∀ j, ‖L j x‖ ≤ ∑ i, ‖L i x‖ := fun j =>
    Finset.single_le_sum (f := fun i => ‖L i x‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
  have h := hK t (B n) L η (by simp) (hB n) hL hη hn' hn
    (fun j => (norm_le_norm_add_norm_sub' _ (L j x)).trans
      (add_le_add (hR j) ((hn' j x).trans (min_le_left _ _))))
    fun j => (hR j).trans (le_add_of_nonneg_right zero_le_one)
  rw [dist_eq_norm]
  refine h.trans_lt ((mul_le_mul (le_abs_self K) (min_le_right _ _) hη.le (abs_nonneg _)).trans_lt ?_)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [abs_nonneg K]

variable [ConnectedSpace M]

/-- **A decaying path of components is a solution.** -/
theorem exists_isFlowLine_of_components_decay {L : ℝ → Form M} (hL : IsSmoothPath L)
    (hL' : ∀ t, IsConnection (L t)) (hflow : ∀ t, formVelocity L t = continuationField H t (L t))
    {δ : ℝ} (hδ : 0 < δ) {C : ℕ → List (Fin 3) → ℝ}
    (hdec : ∀ j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] L t i) x‖ ≤
      C j w * Real.exp (-δ * |t|)) :
    ∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P' π',
      H.IsFlowLine α β fun t => matForm (pathMatrix e H.frame t) (L t) := by
  set A := fun t => matForm (pathMatrix e H.frame t) (L t)
  have hA : IsSmoothPath A := isSmoothPath_matForm (isSmoothFramePath_homotopy H).smooth hL
  have hA' : ∀ t, IsConnection (A t) := fun t => isConnection_matForm e (H.frame t) (hL' t)
  have hcomp : fixedComponents e H.frame A = L := funext fun t =>
    matForm_transition_symm e (H.frame t) (L t)
  have hmove : ∀ t, formVelocity A t =
      matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) + H.gradient t (A t) :=
    fun t => (formVelocity_fixedComponents_eq_iff H isOpen_univ (fun i => (hA i).contMDiffOn)
      (fun s _ => hA' s) (mem_univ t)).1 (by rw [hcomp]; exact hflow t)
  have hC : ∀ j w, 0 ≤ C j w := fun j w => by
    obtain ⟨x⟩ : Nonempty M := inferInstance
    simpa using (norm_nonneg _).trans (hdec j w 0 0 x)
  obtain ⟨α, hα, hαs⟩ := exists_end_atBot_of_decay (P := P) (π := π) hA hA' (b := -1) hδ
    (fun t ht => (hmove t).trans (flowField_of_neg H (by linarith) _))
    fun j w => ⟨C j w, fun t ht i x => by
      have hev : ∀ᶠ s in 𝓝 t, A s = L s :=
        (eventually_lt_nhds (show t < (0 : ℝ) by linarith)).mono fun s hs => by
          simp only [A, pathMatrix, H.frame_left s hs.le, transition_self_eq_one, matForm_one]
      rw [(eventually_formVelocity_iterate_eq hev (j + 1)).self_of_nhds]
      refine (hdec j w t i x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hC j w))
      rw [abs_of_nonpos (by linarith)]
      nlinarith⟩
  obtain ⟨β, hβ, hβs⟩ := exists_end_atTop_of_decay (P := P') (π := π') hA hA' (a := 2) hδ
    (fun t ht => (hmove t).trans (flowField_of_one_lt H (by linarith) _))
    fun j w => by
      obtain ⟨K, hK, hK'⟩ :=
        exists_norm_iteratedDeriv_matForm_le e e' (contMDiff_transition e e') w.length
      refine ⟨K * ∑ v ∈ (List.finite_length_le (Fin 3) w.length).toFinset, |C j v|,
        fun t ht i x => ?_⟩
      have hev : ∀ᶠ s in 𝓝 t, A s = matForm (e.transition e') (L s) :=
        (eventually_gt_nhds (show (1 : ℝ) < t by linarith)).mono fun s hs => by
          simp only [A, pathMatrix, H.frame_right s hs.le]
      rw [(eventually_formVelocity_iterate_eq hev (j + 1)).self_of_nhds,
        formVelocity_iterate_matForm _ hL]
      refine (hK' _ (fun b => contMDiff_slice (isSmoothPath_formVelocity_iterate hL (j + 1) b) t) x
        ((∑ v ∈ (List.finite_length_le (Fin 3) w.length).toFinset, |C j v|) *
          Real.exp (-δ * (t - 2)))
        (fun v hv b => (hdec j v t b x).trans (mul_le_mul (le_sum_of_length_le (C j) hv)
          (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))) w le_rfl i).trans_eq
        (mul_assoc _ _ _).symm
      rw [abs_of_nonneg (by linarith)]
      nlinarith
  refine ⟨α, hα, β, hβ, hA', hA, fun t a x => congrFun (congrFun (hmove t) a) x, hαs, ?_⟩
  have h := isExpSmall_turnPair (e := e') (e' := e) (T := fun _ => 1)
    (fun _ _ => contMDiff_const) (isSmoothPairPath_sub hA hβ.1) hβs
  simpa only [turnPair, matForm_one] using h

omit [T2Space M] [ConnectedSpace M] in
/-- **The velocity in fixed components of a solution decays exponentially.** -/
theorem exists_norm_velocity_components_le {α β : Form M} {A : ℝ → Form M}
    (h : H.IsFlowLine α β A) :
    ∃ δ > 0, ∃ C : ℝ, ∀ t i x, ‖formVelocity (fixedComponents e H.frame A) t i x‖ ≤
      C * Real.exp (-δ * |t|) := by
  have hA : IsSmoothPath A := h.2.1
  have hF := isSmoothFramePath_homotopy H
  have hc := isSmoothPath_formVelocity (isSmoothPath_fixedComponents hF hA)
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.2.2.2.1
  obtain ⟨δ₂, hδ₂, h₂⟩ := h.2.2.2.2
  obtain ⟨C₁, hC₁⟩ := h₁ 1 []
  obtain ⟨C₂, hC₂⟩ := h₂ 1 []
  have hv : ∀ (γ : Form M) t i x,
      e.iteratedDeriv [] ((timeDeriv^[1] (fun s => ((0 : M → ℍ[ℝ]), A s - γ)) t).2 i) x =
        formVelocity A t i x := fun γ t i x => by
    show deriv (fun s => A s i x - γ i x) t = _
    rw [deriv_sub_const]
    rfl
  choose G hG using fun i => (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M)) |>.exists_bound_of_continuousOn (hc i).continuous.continuousOn
  choose S hS using fun p : Fin 3 × Fin 3 => isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_transition e' e p.1 p.2).continuous.continuousOn
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨δ, hδ, |C₁| + (∑ p, |S p|) * (3 * |C₂|) + (∑ i, |G i|) * Real.exp δ, fun t i x => ?_⟩
  have hE := (Real.exp_pos (-δ * |t|)).le
  have hS0 : 0 ≤ (∑ p, |S p|) * (3 * |C₂|) := by positivity
  have hG0 : 0 ≤ (∑ i, |G i|) * Real.exp δ := by positivity
  rcases lt_or_ge t 0 with ht | ht
  · rw [show formVelocity (fixedComponents e H.frame A) t = formVelocity A t from
      (eventually_formVelocity_iterate_eq ((eventually_lt_nhds ht).mono fun s hs =>
        fixedComponents_of_nonpos H A hs.le) 1).self_of_nhds]
    refine (hv α t i x ▸ (hC₁ t ht.le x).2 i).trans ((mul_le_mul (le_abs_self _)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg _)))
      (Real.exp_pos _).le (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right ?_ hE))
    linarith
  rcases le_or_gt t 1 with ht' | ht'
  · refine ((hG i (t, x) ⟨⟨ht, ht'⟩, trivial⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |G i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (add_nonneg (abs_nonneg _) hS0)) hE)
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
    rw [abs_of_nonneg ht]
    nlinarith
  · have hev : ∀ᶠ s in 𝓝 t, fixedComponents e H.frame A s = matForm (e'.transition e) (A s) :=
      (eventually_gt_nhds ht').mono fun s hs => by
        rw [fixedComponents, symmMatrix, H.frame_right s hs.le]
    rw [show formVelocity (fixedComponents e H.frame A) t =
        matForm (e'.transition e) (formVelocity A t) from
      (eventually_formVelocity_iterate_eq hev 1).self_of_nhds.trans
        (congrFun (formVelocity_iterate_matForm _ hA 1) t)]
    refine (norm_matForm_le (C := ∑ p, |S p|) (fun a b => ((hS (a, b) x trivial).trans
      (le_abs_self _)).trans (Finset.single_le_sum (f := fun p => |S p|) (fun p _ => abs_nonneg _)
        (Finset.mem_univ (a, b)))) _ i).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
      (hv β t b x ▸ (hC₂ t ht x).2 b : ‖formVelocity A t b x‖ ≤ _).trans (mul_le_mul (le_abs_self _)
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right δ₁ δ₂))
          (abs_nonneg _))) (Real.exp_pos _).le (abs_nonneg _))) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (abs_nonneg C₁)) hG0) hE)
    simp [δ]
    ring

end FarTopology.InstantonClosed

end
