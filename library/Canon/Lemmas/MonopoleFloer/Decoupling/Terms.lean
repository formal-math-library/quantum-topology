/-
Decoupled operators along trajectories and under gauge transformations.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ConvergingTrajectories
import Canon.Lemmas.MonopoleFloer.Decoupling.Basic
import Canon.Lemmas.MonopoleFloer.Signs.PlacedTerms

/-!
# Decoupled operators along trajectories

The decoupled operators along a trajectory of the blow-up converge at both ends, as their
coefficients do.  Gauge transformations carry them to each other.

## Main results

* `MonopoleFloer.decoupledHessian_gauge`: the operators are gauge equivariant.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isDecoupledTerm`: the terms of order zero **along
  a trajectory**.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsDecoupledTerm.eq_turnTerm`: **gauge transformations**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Filter Manifold MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr_coe)
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

section Oriented

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {δ : EReal → BlownUp Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hq : IsTame e.isFrame u q)
  (hδ : ∀ a, IsConfiguration e.toFun (δ a))
  (hp : IsConvergingFamily hT fun a => pairSection e.isFrame (hδ a).1)
  (hρ : IsConverging fun a => (δ a).radius)

include hu hu0 hq hp hρ

/-- The terms by which the operators of converging points are decoupled. -/
private theorem exists_decoupling (ε : ℝ) : ∃ K ∈ convergingTerms hT,
    ∀ a (v : FrameFields e.isFrame SpinorPair), ⇑(K a v) = extendedSection
      (decoupledHessian e.isFrame u q ε (δ a) (extendedSection.symm ⇑v) -
        extendedHessian e.isFrame u q (δ a) (extendedSection.symm ⇑v)) := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨M, N, N', hM⟩ := exists_isMeanTerm h (hasSmoothCore_freeOperator hu hu0 hn hT) hq
  obtain ⟨J, ⟨_, hJ, -⟩, -, -, hI⟩ := exists_extendedI_eq (e := e) hu hu0 hn hT
  have hE := const_mem_convergingTerms
    (fieldMul_mem_adjointableTerms h (contMDiff_const (c := pairValue)))
  have hf := isConvergingFamily_spinorField hu hu0 hδ hp
  have hg := isConvergingFamily_spinorOperator hu hu0 hq hM hδ hp hρ
  have hJf := hf.map fun n => ⟨n, (hJ n).1⟩
  have hΛ := hf.inner hg
  refine ⟨_, add_mem (add_mem (sub_mem (sub_mem hE (one_mem _))
    (orbitTerm_mem_convergingTerms hu hu0 hδ hp)) (smul_mem_convergingTerms (.const ε)
      (smulRight_mem_convergingTerms hJf hJf))) (add_mem (smul_mem_convergingTerms
        ((IsConverging.const ε).sub (hΛ.add (hΛ.add hΛ))) (smulRight_mem_convergingTerms hf hf))
          (smul_mem_convergingTerms (.const 2) (smulRight_mem_convergingTerms hg hf))),
            fun a v => ?_⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, Module.End.one_apply, FrameFields.coe_add,
    FrameFields.coe_sub, FrameFields.coe_smul, innerₛₗ_apply_apply]
  set w := extendedSection.symm ⇑v
  set f := spinorField e (hδ a).1.2
  set g := spinorOperator hn M (hδ a).1 f
  have hv : ⇑v = extendedSection w := (extendedSection.apply_symm_apply ⇑v).symm
  have hi (k : FrameFields e.isFrame SpinorPair) {ψ : Y → ℍ[ℝ]}
      (hk : ⇑k = extendedSection (0, 0, ψ)) :
      ⟪k, v⟫ = ∫ y, ⟪ψ y, w.2.2 y⟫ ∂frameVolume e.toFun := by
    have h1 : IsSmoothExtended ((0, 0, ψ) : Extended Y) := by
      rw [← extendedSection.symm_apply_apply (0, 0, ψ), ← hk]
      exact isSmoothExtended_symm k.contMDiff
    rw [← inner_tripleField (e := e) h1, show k = tripleField e h1 from FrameFields.ext' hk]
  have h1 : ⇑(J f) = extendedSection (0, 0, fun y =>
      spinorSMul (direction e.isFrame u y) Complex.I ((δ a).spinor y)) := by
    refine (hI (0, 0, (δ a).spinor) f rfl).symm.trans
      (congrArg extendedSection (Prod.ext (by ext; simp [extendedI]) (Prod.ext ?_ rfl)))
    ext y k
    fin_cases k <;> simp [extendedI]
  have h2 : ⇑g = extendedSection (0, 0, spinorGradient e.isFrame u q (δ a)) :=
    extendedSection_spinorGradient h hq hM hu0 hn (hδ a).1
  have h3 := rate_eq_inner (hδ a).1.2 h2
  have h4 : ⇑f = extendedSection (0, 0, (δ a).spinor) := rfl
  have h5 := hi (g - ⟪f, g⟫ • f) (ψ := (blownGradient e.isFrame u q (δ a)).2.2) (by
    rw [FrameFields.coe_sub, FrameFields.coe_smul, h2, ← h3, h4, ← map_smul, ← map_sub]
    exact congrArg extendedSection (Prod.ext (by simp) (Prod.ext (by simp) rfl)))
  have h6 : ⇑(orbitTerm hn (hδ a) v) =
      ⟪J f, v⟫ • extendedSection ((fun y => ‖(δ a).spinor y‖ ^ 2, 0) : Extended Y) := by
    rw [show J f = spinorField e (contMDiff_spinorSMul (he := e.isFrame) (u := u) hn
      (contMDiff_const (c := Complex.I)) (hδ a).1.2) from FrameFields.ext' h1]
    rfl
  rw [decoupledHessian, add_sub_cancel_left, ← hi _ h1, ← hi f rfl, ← h5, h3, h1, h4, h6,
    fieldMul_pairValue hv, hv]
  simp only [← map_smul, ← map_sub, ← map_add, inner_sub_left, real_inner_smul_left]
  refine congrArg extendedSection (Prod.ext (funext fun y => ?_) (Prod.ext ?_ (funext fun y => ?_)))
  · simp
    ring
  · simp
  · simp
    module

end Oriented

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The decoupled operators along a trajectory and at its ends. -/
private theorem exists_mem_convergingTerms [ConnectedSpace Y]
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    (hT : SolvableOperator (freeOperator hn)) {a b : CriticalClass he u q} {δ : EReal → BlownUp Y}
    (hγ : IsTrajectory he u q a b fun t : ℝ => δ t) (hc : IsCriticalPoint he u q (δ ⊥))
    (hc' : IsCriticalPoint he u q (δ ⊤)) (h₀ : TendsToPoint e atBot (fun t : ℝ => δ t) (δ ⊥))
    (h₁ : TendsToPoint e atTop (fun t : ℝ => δ t) (δ ⊤)) (ε : ℝ) :
    ∃ K ∈ convergingTerms hT, ∀ a (v : FrameFields he SpinorPair),
      extendedSection (decoupledHessian he u q ε (δ a) (extendedSection.symm ⇑v)) =
        ⇑(K a v - freeOperator hn v) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨hp, hr⟩ := isConvergingPath_blownUp (hT := hT) hu hu0 hq hγ hc hc' h₀ h₁
  have hδ : ∀ a, IsConfiguration e.toFun (δ a) := fun a => by
    induction a with
    | bot => exact hc.1
    | coe t => exact hγ.2.1 t
    | top => exact hc'.1
  have hp' : IsConvergingFamily hT fun a => pairSection e.isFrame (hδ a).1 :=
    fun n => ⟨hp.isBddFieldPath n, hp.tendsto_atBot n, hp.tendsto_atTop n⟩
  have hr' : IsConverging fun a => (δ a).radius := ⟨hr, h₀.2.1, h₁.2.1⟩
  obtain ⟨K, hK, h1⟩ := exists_haveOperators_of_isConvergingFamily hu hu0 hq hδ hp' hr' 0
  obtain ⟨L, hL, h2⟩ := exists_decoupling hu hu0 hq hδ hp' hr' ε
  refine ⟨_, add_mem hK hL, fun a v => ?_⟩
  rw [Pi.add_apply, LinearMap.add_apply, add_sub_right_comm, FrameFields.coe_add, h2, ← h1,
    ← map_add]
  exact congrArg extendedSection (by simp [deformedHessian])

/-- **The decoupled operators are gauge equivariant.** -/
theorem decoupledHessian_gauge {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {c : BlownUp Y}
    (hc : IsConfiguration e c) {x : Extended Y} (hx : IsSmoothField x.2) (ε : ℝ) :
    decoupledHessian he u q ε (c.gauge (e := e) he u g) (x.1, turnField he u g x.2) =
      ((decoupledHessian he u q ε c x).1, turnField he u g (decoupledHessian he u q ε c x).2) := by
  have h (y : Y) := SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
  have h1 (y : Y) (ψ : ℍ[ℝ]) : ‖spinorSMul (direction he u y) (g y) ψ‖ = ‖ψ‖ :=
    SeibergWitten.norm_spinorSMul (h y) (hg.2 y) ψ
  have h2 (y : Y) (ψ φ : ℍ[ℝ]) : ⟪spinorSMul (direction he u y) (g y) ψ,
      spinorSMul (direction he u y) (g y) φ⟫ = ⟪ψ, φ⟫ := inner_spinorSMul (h y) (hg.2 y) ψ φ
  have h3 (y : Y) (ψ : ℍ[ℝ]) : spinorSMul (direction he u y) Complex.I
      (spinorSMul (direction he u y) (g y) ψ) = spinorSMul (direction he u y) (g y)
        (spinorSMul (direction he u y) Complex.I ψ) := by
    rw [SeibergWitten.spinorSMul_spinorSMul (h y), SeibergWitten.spinorSMul_spinorSMul (h y),
      mul_comm]
  have h4 (y : Y) : (c.gauge (e := e) he u g).spinor y =
    spinorSMul (direction he u y) (g y) (c.spinor y) := rfl
  have h5 (y : Y) : (turnField he u g x.2).2 y =
    spinorSMul (direction he u y) (g y) (x.2.2 y) := rfl
  simp only [decoupledHessian, extendedHessian_gauge hu hu0 hq hg hc hx,
    rate_gauge hu hu0 hq hg hc.1, blownGradient_gauge hu hu0 hq hg hc.1, turnTangent, h4, h5, h3,
    h2, h1]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  simp only [turnField, Prod.snd_add, Pi.add_apply, SeibergWitten.spinorSMul_add,
    SeibergWitten.spinorSMul_smul]

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {ε : ℝ}

/-- The term of order zero is unique. -/
theorem IsDecoupledTerm.eq {c : BlownUp D.Slice} {β β' : D.ZeroTerm} (h : D.IsDecoupledTerm ε c β)
    (h' : D.IsDecoupledTerm ε c β') : β = β' :=
  eq_of_forall_coe (D.sectionEquiv.surjective.forall.2 fun v => by
    obtain ⟨w, hw, h1⟩ := h v
    obtain ⟨w', hw', h2⟩ := h' v
    rw [h1, h2, FrameFields.ext' (hw.trans hw'.symm)])

/-- **The terms along a trajectory** are a bounded path, and they tend to those of its ends. -/
theorem exists_isDecoupledTerm
    {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
    {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ) {x y : D.Point}
    (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1) (ε : ℝ) :
    ∃ (c : ℝ →ᵇ D.ZeroTerm) (β₀ β₁ : D.ZeroTerm), (∀ t, D.IsDecoupledTerm ε (γ t) (c t)) ∧
      D.IsDecoupledTerm ε x.1 β₀ ∧ D.IsDecoupledTerm ε y.1 β₁ ∧
      Tendsto c atBot (𝓝 β₀) ∧ Tendsto c atTop (𝓝 β₁) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨δ, rfl, rfl, rfl⟩ : ∃ δ : EReal → BlownUp D.Slice, δ ⊥ = x ∧ δ ⊤ = y ∧
    (fun t : ℝ => δ t) = γ := ⟨fun a => EReal.rec x γ y a, rfl, rfl, rfl⟩
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have hT := solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn
  obtain ⟨K, hK, hKδ⟩ := exists_mem_convergingTerms D.contMDiff_field D.field_ne_zero D.isTame hT
    hγ hx hy h₀ h₁ ε
  obtain ⟨-, B, hB, -⟩ := exists_isSquareTerm hK hK isConverging_switchTime
  have h2 : Continuous fun t : EReal => termCongr D.sectionEquiv (B (⊤, t)) := by fun_prop
  have h3 (a : EReal) : D.IsDecoupledTerm ε (δ a) (termCongr D.sectionEquiv (B (⊤, a))) :=
    fun v => by
      refine ⟨K a v - freeOperator hn v, (hKδ a v).symm, ?_⟩
      rw [← completionCongr_coe, termCongr_apply, hB.apply_coe, sub_self, smul_zero, add_zero,
        completionCongr_coe, map_sub, sectionEquiv_freeOperator, sub_neg_eq_add,
        add_sub_cancel_right]
  exact ⟨(BoundedContinuousFunction.mkOfCompact ⟨_, h2⟩).compContinuous
    ⟨((↑) : ℝ → EReal), continuous_coe_real_ereal⟩, _, _, fun t => h3 t, h3 ⊥, h3 ⊤,
      (h2.tendsto _).comp EReal.tendsto_coe_atBot, (h2.tendsto _).comp EReal.tendsto_coe_atTop⟩

/-- **Gauge transformations carry the decoupled operators** to each other. -/
theorem IsDecoupledTerm.eq_turnTerm {x : D.Point} (g : D.turns) {β β' : D.ZeroTerm}
    (h : D.IsDecoupledTerm ε x.1 β) (h' : D.IsDecoupledTerm ε (g • x).1 β') :
    β' = turnTerm g β := by
  refine eq_of_forall_coe (((D.turnSection g).surjective.comp
    D.sectionEquiv.surjective).forall.2 fun v => ?_)
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have h3 := carriesTerm_turnTerm g β (D.sectionEquiv v)
  obtain ⟨w, hw, h1⟩ := h v
  obtain ⟨w', hw', h2⟩ := h' (turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g) v)
  obtain rfl : w' = turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g) w := by
    refine FrameFields.ext' (hw'.trans ?_)
    rw [coe_turnFields, coe_turnFields, LinearEquiv.symm_apply_apply, hw,
      LinearEquiv.symm_apply_apply, Point.coe_smul, decoupledHessian_gauge D.contMDiff_field
        D.field_ne_zero D.isTame (coe_mem_gaugeGroup g) x.2.1
          (isSmoothExtended_symm v.contMDiff).2]
  rw [sectionEquiv_turnFields, sectionEquiv_turnFields] at h2
  have h4 := h3.trans ((congrArg _ (eq_sub_iff_add_eq.1 (h1.trans (Completion.coe_sub _ _)))).trans
    (completionCongr_coe _ _))
  exact h2.trans ((Completion.coe_sub _ _).trans (eq_sub_of_add_eq h4).symm)

end FurtherProofs.MonopoleKnot.SliceDatum
