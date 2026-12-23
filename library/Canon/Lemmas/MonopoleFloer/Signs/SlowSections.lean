import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Logic.Destructure
import Canon.Lemmas.MonopoleFloer.BlownUp.ConvergingTrajectories
import Canon.Lemmas.MonopoleFloer.Reducible.EndGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.DecayingSolutions

/-!
# Solutions of slow growth decay exponentially

* `MonopoleFloer.weightedPaths_le_range_slowSections`: paths of sections which decay exponentially
  in every order are slow.
* `MonopoleFloer.exists_isGappedTerm_of_isTrajectory`: the operators along a trajectory between
  non-degenerate critical points have a gap at both ends.
* `MonopoleFloer.exists_mem_weightedPaths_of_pathOperator`: slow solutions along a trajectory
  between non-degenerate critical points decay exponentially in every order.
* `MonopoleFloer.mem_weightedPaths_of_pathOperator`: solutions which grow less than every
  exponential at both ends are paths on which the operator acts.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory Filter Module UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (IsGappedTerm IsWeakEigenvector)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0 in
/-- Paths of sections which decay exponentially in every order are slow. -/
theorem weightedPaths_le_range_slowSections
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    {hT : SolvableOperator (freeOperator hn)} {r : ℝ} (hr : 0 < r) :
    FurtherProofs.InstantonKnot.weightedPaths hT (-r) r ≤
      LinearMap.range (slowSections he 0) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  intro p hp
  obtain ⟨C, hC⟩ := exists_norm_apply_le hu hu0 hr hp
  exact (mem_range_slowSections_iff e.isFrame 0).2
    ⟨((isJetScale_freeOperator hu hu0 hn hT).isSmoothFamily_iff
      (hasSmoothCore_freeOperator hu hu0 hn hT)).2 (contDiff_embed_of_mem hp),
      ⟨r, hr, C, fun t ht y => by simpa only [abs_of_nonneg ht] using hC t y⟩,
      fun η hη => ⟨|C|, fun t ht y => (hC t y).trans (mul_le_mul (le_abs_self C)
        (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])) (Real.exp_pos _).le (abs_nonneg C))⟩⟩

variable (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hu hu0 hq hγ hc hc' h₀ h₁

/-- **The operators along a trajectory** between non-degenerate critical points have a gap at both
ends. -/
theorem exists_isGappedTerm_of_isTrajectory
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    (hT : SolvableOperator (freeOperator hn)) :
    ∃ (B₀ : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair))
      (K : ℝ → End ℝ (FrameFields he SpinorPair)) (B : _)
      (K₀' : End ℝ (FrameFields he SpinorPair)), IsGappedTerm hT 0 B₀ K B ∧
      (∀ t (v : FrameFields he SpinorPair), extendedSection (deformedHessian he u q 0 (γ t)
        (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator hn v)) ∧
      (∀ v : FrameFields he SpinorPair, ContinuousLinearMap.adjoint B₀ v = K₀' v) ∧
      ∀ τ x y, IsWeakEigenvector (-freeOperator hn + K₀') 0 τ x y → x = 0 ∧ y = 0 := by
  by_contra hG
  obtain ⟨K, ⟨K', hK⟩, h⟩ :=
    exists_mem_convergingTerms_haveOperators hu hu0 hq hT hγ hc.1 hc'.1 h₀ h₁ 0
  refine hK.exists_isOrderZero.elim₃₆ fun _ _ B₁ _ _ _ _ h2 h3 => ?_
  refine (hK.exists_isGappedTerm (δ := 0) fun τ x y =>
    eq_zero_of_isWeakEigenvector hu hu0 hq hc' (h ⊤) fun v w => by
      rw [← Completion.inner_coe (K ⊤ v), ← Completion.inner_coe v, ← h2, h3]).elim₂₃
    fun B₀ B hB h4 h5 => ?_
  refine hG ⟨B₀, fun t => K t, B, K' ⊥, hB, fun t => h t, h5, fun τ x y =>
    eq_zero_of_isWeakEigenvector hu hu0 hq hc (h ⊥) fun v w => ?_⟩
  rw [← Completion.inner_coe (K ⊥ v), ← Completion.inner_coe v, ← h4, ← h5,
    ContinuousLinearMap.adjoint_inner_right]

/-- **Slow solutions along a trajectory** between non-degenerate critical points decay exponentially
in every order. -/
theorem exists_mem_weightedPaths_of_pathOperator
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    (hT : SolvableOperator (freeOperator hn)) {w : ExtendedPath Y} (hw : ∀ δ < 0, w ∈ slowPaths Y δ)
    (h : pathOperator he u q γ (fun _ => 0) w = 0) :
    ∃ r > 0, ∃ p ∈ FurtherProofs.InstantonKnot.weightedPaths hT (-r) r,
      ∀ t, extendedSection.symm ⇑(p t) = w t := by
  refine (exists_isGappedTerm_of_isTrajectory hu hu0 hq hγ hc hc' h₀ h₁ hT).elim₃₁
    fun _ _ _ h' => ?_
  refine h'.elim₁₄ fun _ hB hK hK₀' hgap => ?_
  exact exists_mem_weightedPaths_of_forall_mem_slowPaths hu hu0 hB hK hK₀' hgap hw h

/-- **Solutions which grow less than every exponential** at both ends are paths on which the
operator acts. -/
theorem mem_weightedPaths_of_pathOperator {w : ExtendedPath Y}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => (w p.1).1 p.2)
    (hw' : IsSmoothFamily fun t => (w t).2) (hs : ∀ η > 0, ∃ C : ℝ, ∀ t y,
      |(w t).1 y| + ‖(w t).2.1 y‖ + ‖(w t).2.2 y‖ ≤ C * Real.exp (η * |t|))
    (h : pathOperator he u q γ (fun _ => 0) w = 0) : w ∈ weightedPaths Y := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hT := solvableOperator_freeOperator hu hu0 (contMDiff_direction e.isFrame u hu hu0)
  have hs' (δ : ℝ) (hδ : δ < 0) : w ∈ slowPaths Y δ := by
    refine ⟨hw, hw', ⟨δ / 2, by linarith, ?_⟩, fun η hη => ?_⟩
    · obtain ⟨C, hC⟩ := hs (-(δ / 2))
        (neg_pos.2 ((div_lt_iff₀ zero_lt_two).2 (hδ.trans_le (by norm_num))))
      exact ⟨C, fun t ht y => by simpa only [abs_of_nonneg ht] using hC t y⟩
    · obtain ⟨C, hC⟩ := hs η hη
      exact ⟨C, fun t ht y => by simpa only [abs_of_nonpos ht, neg_mul_comm] using hC t y⟩
  refine (exists_mem_weightedPaths_of_pathOperator hu hu0 hq hγ hc hc' h₀ h₁ hT hs' h).elim₁₂
    fun r hr h' => ?_
  refine h'.elim₁₂ fun p hp hpw => ?_
  obtain ⟨v, hv⟩ := weightedPaths_le_range_slowSections hu hu0 hr hp
  obtain rfl : v.1 = w := funext fun t => by
    rw [← hpw, ← hv, coe_slowSections, extendedSection.symm_apply_apply]
  exact v.2

end MonopoleFloer
