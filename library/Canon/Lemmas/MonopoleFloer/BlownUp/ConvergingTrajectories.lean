/-
Trajectories of the blow-up as converging families of points.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ConvergingPoints
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchedPoints

/-!
# Trajectories as converging families

The pairs below a trajectory of the blow-up converge with all derivatives at both ends.  The spinors
`φ` of the trajectory are a flow line on the unit sphere of an operator that depends on these pairs
only, and so they converge with all derivatives, too.  Hence so do the terms of order zero in the
operators that orient the trajectory.  The trajectory may end or lie on the boundary of the blow-up.

## Main results

* `MonopoleFloer.isConvergingPath_blownUp`: trajectories converge with all derivatives.
* `MonopoleFloer.exists_mem_convergingTerms_haveOperators`: the operators along a trajectory.
* `MonopoleFloer.exists_areSwitchedTerms_of_isTrajectory`: the operators that are switched to
  complex linear ones.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold FurtherProofs.MonopoleKnot Module UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

/-- **Flow lines on the unit sphere** are bounded with all derivatives: if the operators `Q t` keep
paths with bounded derivatives, this holds for bounded paths `f` with `f' = ⟪f, Q f⟫ f - Q f`. -/
theorem FurtherProofs.MonopoleKnot.isBddFieldPath_of_sphere {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] {T : End ℝ S} {hT : SolvableOperator T} {Q : ℝ → End ℝ S}
    (hQ : ∀ (j : ℕ) (w : ℝ → S), (∀ n, IsBddSmooth j fun t => hT.embed n (w t)) →
      ∀ n, IsBddSmooth j fun t => hT.embed n (Q t (w t))) {f : ℝ → S}
    (h0 : ∀ n, ∃ C, ∀ t, ‖hT.embed n (f t)‖ ≤ C)
    (hf : ∀ n t, HasDerivAt (fun s => hT.embed n (f s))
      (hT.embed n (⟪f t, Q t (f t)⟫ • f t - Q t (f t))) t) :
    IsBddFieldPath hT f ∧ ∀ j, IsBddSmooth j fun t => ⟪f t, Q t (f t)⟫ := by
  have key {j : ℕ} (h : ∀ n, IsBddSmooth j fun t => hT.embed n (f t)) :
      IsBddSmooth j fun t => ⟪f t, Q t (f t)⟫ := by
    convert (h 0).bilinear (hQ j f h 0) (innerSL ℝ) using 2 with t
    rw [innerSL_apply_apply, hT.embed_zero, hT.embed_zero, Completion.inner_coe]
  have h1 : IsBddFieldPath hT f := fun n j => by
    induction j generalizing n with
    | zero => exact ⟨continuous_iff_continuousAt.2 fun t => (hf n t).continuousAt, h0 n⟩
    | succ j ih =>
      refine ⟨h0 n, _, hf n, ?_⟩
      simpa only [map_sub, map_smul, ContinuousLinearMap.lsmul_apply] using
        ((key ih).bilinear (ih n) (ContinuousLinearMap.lsmul ℝ ℝ)).sub (hQ j f ih n)
  exact ⟨h1, fun j => key fun n => h1 n j⟩

namespace MonopoleFloer

section Oriented

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {γ : ℝ → BlownUp Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hq : IsTame e.isFrame u q)
  {a b : CriticalClass e.isFrame u q} (hγ : IsTrajectory e.isFrame u q a b γ)
  {c c' : BlownUp Y} (hc : IsCriticalPoint e.isFrame u q c)
  (hc' : IsCriticalPoint e.isFrame u q c') (h₀ : TendsToPoint e.toFun atBot γ c)
  (h₁ : TendsToPoint e.toFun atTop γ c')

include hu hu0 hq hγ hc hc' h₀ h₁

/-- **Trajectories are bounded with all derivatives** and tend to their ends in every order. -/
theorem isConvergingPath_blownUp :
    IsConvergingPath hT (pairSection e.isFrame hc.1.1) (pairSection e.isFrame hc'.1.1)
        (fun t => pairSection e.isFrame (hγ.2.1 t).1) ∧
      ∀ j, IsBddSmooth j fun t => (γ t).radius := by
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨M, N, N', hM⟩ := exists_isMeanTerm hJ (hasSmoothCore_freeOperator hu hu0 hn hT) hq
  obtain ⟨x, hx, hxγ⟩ : ∃ x : EReal → FrameFields e.isFrame SpinorPair, IsConvergingFamily hT x ∧
      ∀ t : ℝ, x t = pairSection e.isFrame (isSmoothField_blowDown (hγ.2.1 t).1) :=
    ((isFlowLine_blowDown hu hu0 hq hγ hc.1 hc'.1 h₀ h₁).isConvergingPath hu hu0 hT hq
      (isStationary_blowDown hu hu0 hq hc) (isStationary_blowDown hu hu0 hq hc')).1.exists_family
  have hP (n : ℕ) : hT.IsScaleBounded n n (spinorPart e) := by
    obtain ⟨_, h1, -⟩ := fieldMul_mem_adjointableTerms (e := e) hJ
      (contMDiff_const (c := sectionSpinor))
    exact (h1 n).1
  -- the equation of the spinors
  set f : ℝ → FrameFields e.isFrame SpinorPair := fun t => spinorField e (hγ.2.1 t).1.2
  set Q : ℝ → End ℝ (FrameFields e.isFrame SpinorPair) := fun t => spinorOperator hn M (hγ.2.1 t).1
  have hg (t : ℝ) : ⇑(Q t (f t)) = extendedSection (0, 0, spinorGradient e.isFrame u q (γ t)) :=
    extendedSection_spinorGradient hJ hq hM hu0 hn (hγ.2.1 t).1
  have hΛ (t : ℝ) : rate e.isFrame u q (γ t) = ⟪f t, Q t (f t)⟫ :=
    rate_eq_inner (hγ.2.1 t).1.2 (hg t)
  have hf (n : ℕ) (t : ℝ) : HasDerivAt (fun s => hT.embed n (f s))
      (hT.embed n (⟪f t, Q t (f t)⟫ • f t - Q t (f t))) t := by
    refine hJ.hasDerivAt_embed
      (isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, contMDiff_const, hγ.1.1.2⟩)
        (fun y => ?_) n
    have h2 := (hasDerivAt_timeDeriv hγ.1.1 t y).2
    rw [timeDeriv_one] at h2
    have h3 := congrFun (congrArg (fun v : Tangent Y => v.2.2) (hγ.2.2.1 t)) y
    have h4 := (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).hasFDerivAt
      (x := (0, 0, (γ t).spinor y))
    refine (h4.comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ)).prodMk
      ((hasDerivAt_const t (0 : Fin 3 → ℝ)).prodMk (h2.congr_deriv h3)))).congr_deriv ?_
    rw [← hΛ, FrameFields.coe_sub, FrameFields.coe_smul, hg]
    change extendedValue (0, 0, -(blownGradient e.isFrame u q (γ t)).2.2 y) =
      rate e.isFrame u q (γ t) • extendedValue (0, 0, (γ t).spinor y) -
        extendedValue (0, 0, spinorGradient e.isFrame u q (γ t) y)
    rw [← map_smul, ← map_sub]
    simp [blownGradient]
  -- the operators
  have hQ (j : ℕ) (w : ℝ → FrameFields e.isFrame SpinorPair)
      (hw : ∀ n, IsBddSmooth j fun t => hT.embed n (w t)) (n : ℕ) :
      IsBddSmooth j fun t => hT.embed n (Q t (w t)) := by
    have h1 := isBddSmooth_apply (add_mem (comp_mem_convergingTerms
      (isSmoothTerm_pairTerm hu hu0 hn (isTame_zero_of_frame hu hu0) hT) hx)
        (comp_mem_convergingTerms hM.isSmoothTerm hx)) hw n
    have h2 := (hw (n + 1)).map (SolvableOperator.scaleMap (hT.isScaleBounded_self n))
    convert (h1.sub h2).map (SolvableOperator.scaleMap (hP n)) using 2 with t
    have h3 : sliceOperator hn isSmoothMap_zero (isSmoothField_blowDown (hγ.2.1 t).1) =
        pairTerm hn isSmoothMap_zero (x t) - freeOperator hn := by
      rw [← neg_inj, neg_sub, hxγ, freeOperator_sub_pairTerm]
    rw [SolvableOperator.scaleMap_embed, ← map_sub, SolvableOperator.scaleMap_embed]
    refine congrArg (fun v => hT.embed n (spinorPart e v)) ?_
    rw [h3, ← hxγ]
    simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.sub_apply]
    abel
  have hb (n : ℕ) : ∃ C, ∀ t, ‖hT.embed n (f t)‖ ≤ C := by
    obtain ⟨L, hL, h⟩ := exists_isCompact_of_tendsto
      (hJ.continuous_embed (isSmoothFamily_pathSection ⟨_, hγ.1.1⟩) n)
      (tendsto_embed_pairSection hJ (fun t => (hγ.2.1 t).1) hc.1.1 ⟨h₀.1, h₀.2.2⟩ n)
      (tendsto_embed_pairSection hJ (fun t => (hγ.2.1 t).1) hc'.1.1 ⟨h₁.1, h₁.2.2⟩ n)
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn
      (SolvableOperator.scaleMap (hP n)).continuous.continuousOn
    refine ⟨C, fun t => ?_⟩
    have h1 : spinorPart e (pairSection e.isFrame (hγ.2.1 t).1) = f t :=
      FrameFields.ext' (spinorPart_eq (w := (0, (γ t).form, (γ t).spinor)) rfl)
    rw [← h1]
    exact (congrArg norm (SolvableOperator.scaleMap_embed _ _)).symm.trans_le (hC _ (h t))
  obtain ⟨h1, h2⟩ := isBddFieldPath_of_sphere hQ hb hf
  refine ⟨⟨fun n j => ?_, tendsto_embed_pairSection hJ _ hc.1.1 ⟨h₀.1, h₀.2.2⟩,
    tendsto_embed_pairSection hJ _ hc'.1.1 ⟨h₁.1, h₁.2.2⟩⟩, fun j => ?_⟩
  · convert (((hx n).isBddSmooth j).sub (((hx n).isBddSmooth j).map
      (SolvableOperator.scaleMap (hP n)))).add (h1 n j) using 2 with t
    rw [SolvableOperator.scaleMap_embed, ← map_sub, ← map_add, hxγ]
    refine congrArg _ (FrameFields.ext' ?_)
    rw [FrameFields.coe_add, FrameFields.coe_sub]
    refine Eq.trans ?_ (congrArg (fun w => _ - w + _)
      (spinorPart_eq (e := e) (w := (0, (γ t).blowDown)) rfl)).symm
    simp only [f, pairSection, spinorField, tripleField, FrameFields.coe_mk, ← map_sub, ← map_add]
    exact congrArg extendedSection (Prod.ext (by simp) (Prod.ext (by simp [BlownUp.blowDown])
      (by simp)))
  have h3 : ∃ C, ∀ t, ‖(γ t).radius‖ ≤ C := by
    obtain ⟨L, hL, h⟩ := exists_isCompact_of_tendsto hγ.1.2.continuous h₀.2.1 h₁.2.1
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn continuousOn_id
    exact ⟨C, fun t => hC _ (h t)⟩
  induction j with
  | zero => exact ⟨hγ.1.2.continuous, h3⟩
  | succ j ih =>
    refine ⟨h3, _, fun t => hasDerivAt_radius hγ.1 hγ.2.2.1 t, ?_⟩
    convert ((h2 j).bilinear ih (ContinuousLinearMap.mul ℝ ℝ)).map (-ContinuousLinearMap.id ℝ ℝ)
      using 2 with t
    rw [← hΛ]
    rfl

end Oriented

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  (hT : SolvableOperator (freeOperator hn)) {a b : CriticalClass he u q}

include hu hu0 hq

/-- The operators along a trajectory with its ends. -/
private theorem exists_haveOperators {δ : EReal → BlownUp Y}
    (hγ : IsTrajectory he u q a b fun t : ℝ => δ t) (hc : IsCriticalPoint he u q (δ ⊥))
    (hc' : IsCriticalPoint he u q (δ ⊤)) (h₀ : TendsToPoint e atBot (fun t : ℝ => δ t) (δ ⊥))
    (h₁ : TendsToPoint e atTop (fun t : ℝ => δ t) (δ ⊤)) (s : ℝ) :
    ∃ K ∈ convergingTerms hT, HaveOperators q δ hn s K := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨hp, hr⟩ := isConvergingPath_blownUp (hT := hT) hu hu0 hq hγ hc hc' h₀ h₁
  have hδ : ∀ a, IsConfiguration e.toFun (δ a) := fun a => by
    induction a with
    | bot => exact hc.1
    | coe t => exact hγ.2.1 t
    | top => exact hc'.1
  exact exists_haveOperators_of_isConvergingFamily (hT := hT) hu hu0 hq hδ
    (fun n => ⟨hp.isBddFieldPath n, hp.tendsto_atBot n, hp.tendsto_atTop n⟩)
      ⟨hr, h₀.2.1, h₁.2.1⟩ s

variable {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) {c c' : BlownUp Y}
  (hc : IsCriticalPoint he u q c) (hc' : IsCriticalPoint he u q c')
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hγ hc hc' h₀ h₁

/-- **The operators along a trajectory of the blow-up** are converging terms minus the free
operator. -/
theorem exists_mem_convergingTerms_haveOperators (s : ℝ) :
    ∃ K ∈ convergingTerms hT, HaveOperators q (fun a => EReal.rec c γ c' a) hn s K := by
  obtain ⟨δ, hδ, h0, h1, ht⟩ : ∃ δ : EReal → BlownUp Y, (fun a => EReal.rec c γ c' a) = δ ∧
    δ ⊥ = c ∧ δ ⊤ = c' ∧ (fun t : ℝ => δ t) = γ := ⟨_, rfl, rfl, rfl, rfl⟩
  rw [hδ]
  clear hδ
  subst h0 h1 ht
  exact exists_haveOperators hu hu0 hq hT hγ hc hc' h₀ h₁ s

/-- **The switched terms along a trajectory of the blow-up.** -/
theorem exists_areSwitchedTerms_of_isTrajectory :
    ∃ K N k' B, AreSwitchedTerms hT q (fun a => EReal.rec c γ c' a) K N k' B := by
  obtain ⟨K, hK, h⟩ := exists_mem_convergingTerms_haveOperators hu hu0 hq hT hγ hc hc' h₀ h₁ 0
  obtain ⟨N, hN, h'⟩ := exists_mem_convergingTerms_haveOperators hu hu0 hq hT hγ hc hc' h₀ h₁ 1
  obtain ⟨k', B, hB, hB'⟩ := exists_isSquareTerm hK hN isConverging_switchTime
  exact ⟨K, N, k', B, h, h', hB, hB'⟩

end MonopoleFloer
