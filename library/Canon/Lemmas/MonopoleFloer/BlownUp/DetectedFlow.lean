/-
Perturbations which detect the obstructions make the linearised flow onto.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.AdjointRegularity
import Canon.Lemmas.Analysis.SemilinearFlow.DetectedCokernel
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointObstruction
import Canon.Lemmas.MonopoleFloer.BlownUp.OrderZero
import Canon.Lemmas.MonopoleFloer.BlownUp.ParameterDerivative

/-!
# The linearised flow with parameters

Let the perturbations of a linear family detect the obstructions along a trajectory on the blow-up.
Then the linearisation of the flow in Coulomb gauge, in which the perturbation varies as well, is
onto.

## Main result

* `MonopoleFloer.IsCoulombFlow.exists_isLinearSolution`: the equation with parameters is onto.
-/

open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (contDiff_of_forall_isBddSmooth)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsHyperbolicAt IsFlowLine IsLinearSolution)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι : Type*} {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {s : ℝ} {q : Field Y → Field Y} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : TameFamily e.isFrame u E}
  {N : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} {ε : E} {γ : ℝ → BlownUp Y}
  {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
  {x x' : Completion (FrameFields e.isFrame SpinorPair)}

include hu hu0 in
/-- **The linearised equation with parameters is onto** along a trajectory whose obstructions are
detected by the perturbations. -/
theorem IsCoulombFlow.exists_isLinearSolution (hq : IsTame e.isFrame u q)
    (h : IsCoulombFlow hT b lam J s (fun ε => q + Q.map ε) N)
    (hγ : ∃ a a', IsTrajectory e.isFrame u (q + Q.map ε) a a' γ) (hv : IsCoulombPath u γ θ v)
    (hy : IsFlowLine b lam (N 0 ε) x x' fun t => hT.embed 2 (v t))
    (hx : IsHyperbolicAt b lam J (N 0 ε) x) (hx' : IsHyperbolicAt b lam J (N 0 ε) x')
    (hd : s = 1 ∧ Q.DetectsWithin univ (q + Q.map ε) γ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧
      Q.DetectsWithin boundaryVariations (q + Q.map ε) γ)
    (f : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) :
    ∃ (p : E) (w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)),
      IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t))
        (fun t => f t - fderiv ℝ (fun δ => N 0 δ (hT.embed 2 (v t))) ε p) w := by
  have hq' (ε : E) : IsTame e.isFrame u (q + Q.map ε) := isTame_add hu hu0 hq (Q.isTame ε)
  obtain ⟨B, B₀, B₁, C, δ, hδ, hB, h₀, h₁, hB₀, hB₁, hA⟩ :=
    h.exists_orderZero hu hu0 hq' hγ hv hy hx hx'
  obtain ⟨ρ, hρ⟩ := SemilinearFlow.exists_inner_inclusion_pow (hT := hT) h.exists_eigenvector 2
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  have hc (t : ℝ) : IsConfiguration e.toFun (γ t) := by
    obtain ⟨a, a', hγ⟩ := hγ
    exact hγ.2.1 t
  refine hy.exists_isLinearSolution_of_detects h.exists_finset
    (isOpen_ne_fun J.continuous continuous_const) (h.contDiffOn 0)
    (h.apply_embed_path_ne_zero hu0 hc hv 2) hx.2.1 hx'.2.1 (hT.injective_inclusion_pow 2) hρ hB hB₀
    hB₁ hδ h₀ h₁ (fun κ hκ g hgκ hg hgQ => ?_) f
  obtain ⟨p, hp, hpg⟩ := SemilinearFlow.exists_isBddFieldPath_of_adjoint hcore h.exists_eigenvector
    h.exists_finset hA hg
  have hps : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t) :=
    ((isJetScale_freeOperator hu hu0 hn hT).isSmoothFamily_iff hcore).2 fun n =>
      contDiff_of_forall_isBddSmooth (hp n)
  obtain ⟨T, hT', hTd⟩ : ∃ T, (s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧
      T = boundaryVariations) ∧ Q.DetectsWithin T (q + Q.map ε) γ :=
    hd.elim (fun h => ⟨_, .inl ⟨h.1, rfl⟩, h.2⟩) fun h => ⟨_, .inr ⟨h.1, h.2.1, rfl⟩, h.2.2⟩
  obtain ⟨k, hk, hk0, hkQ⟩ := h.exists_isObstructionWithin hu hu0 hq' hγ hv hy hT' hB hκ hps
    (by simpa only [hpg] using hgκ) (by simpa only [hpg] using hg)
  have hp0 := hk0 (hTd k hk fun δ => ?_)
  · ext t
    rw [← hpg, hp0]
    rfl
  · choose w hw hwN using fun t => h.exists_fderiv_parameter hu hu0 hq (v := v t)
      ((h.apply_embed_eq_zero_iff hu0 2 (v t)).not.1 (h.apply_embed_path_ne_zero hu0 hc hv 2 t))
      rfl ε δ
    rw [hkQ _ (Q.isTame δ) w fun t => ⟨_, rfl, ?_⟩, ← hgQ δ]
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [hwN t 0, ← hpg, hT.inclusion_pow_embed 0 2]
      exact (Completion.inner_coe (w t) (p t)).symm
    · rw [hw t]
      obtain ⟨h1, -⟩ | ⟨-, h1, -⟩ := hT'
      · rw [h1, one_mul]
      · have h2 : (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius = 0 := by
          rw [hv.pairPoint_eq hn hu0 hc t]
          exact h1 t
        simp [liftedValue, h2]

end MonopoleFloer
