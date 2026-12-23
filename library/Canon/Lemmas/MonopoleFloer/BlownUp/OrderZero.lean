/-
The linearised flow on the blow-up in Coulomb gauge, in order zero.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Convergence
import Canon.Lemmas.Analysis.SemilinearFlow.OrderZero
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointDerivative
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombLines

/-!
# The linearised flow on the blow-up in order zero

Along a trajectory between non-degenerate critical points the linearised flow in Coulomb gauge is an
equation in order zero, whose adjoint has the same regularity.  So the solutions of the adjoint
equation are smooth.

## Main result

* `MonopoleFloer.IsCoulombFlow.exists_orderZero`: the equation in order zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsCircleAction IsHyperbolicAt IsFlowLine linearTerm rotate)
open FurtherProofs.InstantonKnot (IsEigenvalueAt)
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

include hu hu0

variable {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P} {γ : ℝ → BlownUp Y}

include h hq

variable {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
  {x x' : Completion (FrameFields e.isFrame SpinorPair)}
  (hγ : ∃ a a', IsTrajectory e.isFrame u (q ε) a a' γ) (hv : IsCoulombPath u γ θ v)
  (hy : IsFlowLine b lam (N 0 ε) x x' fun t => hT.embed 2 (v t))
  (hx : IsHyperbolicAt b lam J (N 0 ε) x) (hx' : IsHyperbolicAt b lam J (N 0 ε) x')

include hγ hv hy hx hx'

/-- **The linearised flow in order zero** along a trajectory: the term of the equation converges
exponentially to operators without imaginary eigenvalues, and its adjoint is bounded in every order
with all derivatives in the time. -/
theorem IsCoulombFlow.exists_orderZero :
    ∃ (B : ℝ →ᵇ (Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair)))
      (B₀ B₁ : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair)) (C δ : ℝ), 0 < δ ∧
      (∀ t x, (hT.inclusion ^ 2) (linearTerm J (N 0 ε) (hT.embed 2 (v t)) x) =
        B t ((hT.inclusion ^ 2) x)) ∧
      (∀ t ≤ 0, ‖B t - B₀‖ ≤ C * Real.exp (-δ * |t|)) ∧
      (∀ t, 0 ≤ t → ‖B t - B₁‖ ≤ C * Real.exp (-δ * |t|)) ∧
      (∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ) ∧ (∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ) ∧
      ∀ n, 2 ≤ n → ∃ A : ℝ → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
          Completion (FrameFields e.isFrame SpinorPair), (∀ j, IsBddSmooth j A) ∧
        ∀ t x, (hT.inclusion ^ n) (A t x) =
          ContinuousLinearMap.adjoint (B t) ((hT.inclusion ^ n) x) := by
  have hF := h.isScaleField ε
  obtain ⟨hJ, hN, -⟩ := h.isCircleAction hu hu0 hq
  obtain ⟨a, a', -, hγ, -⟩ := hγ
  have hU := h.apply_embed_path_ne_zero hu0 hγ hv 2
  have hr (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : J x ≠ 0) :
      J (rotate J θ x) ≠ 0 := by
    rw [← hJ.rotate_comm, ← norm_ne_zero_iff, hJ.norm_rotate]
    exact norm_ne_zero_iff.2 hx
  have hE := hy.exists_norm_sub_le h.exists_finset hJ hF.isOpen (hF.contDiffOn 0)
    (fun θ x hx => ⟨hr θ x hx, hN 0 ε θ x hx⟩) hU hx.2.1 hx'.2.1 hx hx'
  obtain ⟨C, δ, hδ, h1, h2⟩ := hE
  exact hF.exists_orderZero hy hU hx.2.1 hx'.2.1 h.apply_inclusion (fun n => by
    rw [add_comm 2 n]
    exact h.exists_formalAdjoint hu hu0 hq ε n) (hasSmoothCore_freeOperator hu hu0 hn hT)
      h.exists_finset hx hx' hδ h1 h2

end MonopoleFloer
