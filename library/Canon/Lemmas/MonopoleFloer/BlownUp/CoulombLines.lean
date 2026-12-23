/-
Trajectories on the blow-up in Coulomb gauge, in every order of the scale.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.AllOrders
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSymmetry

/-!
# Trajectories in Coulomb gauge are smooth

The semilinear flow of monopole Floer theory on the blow-up is one vector field in all orders of the
scale.  So its flow lines in Coulomb gauge are bounded with all derivatives in every order.

## Main results

* `MonopoleFloer.IsCoulombFlow.isScaleField`: the vector field in all orders.
* `MonopoleFloer.IsCoulombFlow.apply_embed_path_ne_zero`: the circle acts freely along trajectories.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsScaleField)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {ι P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {s : ℝ} {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

/-- **The flow on the blow-up in all orders** of the scale. -/
theorem IsCoulombFlow.isScaleField (h : IsCoulombFlow hT b lam J s q N) (ε : P) :
    IsScaleField hT b lam {x | J x ≠ 0} fun n => N n ε where
  exists_eigenvector := h.exists_eigenvector
  isOpen := isOpen_ne_fun J.continuous continuous_const
  inclusion_mem_iff x := by
    rw [mem_ofPred_eq, mem_ofPred_eq, h.apply_inclusion, ne_eq,
      map_eq_zero_iff _ (by simpa using hT.injective_inclusion_pow 1)]
  contDiffOn n := (h.contDiffOn n).comp (contDiffOn_const.prodMk contDiffOn_id)
    fun x hx => ⟨mem_univ _, hx⟩
  inclusion_apply n x hx := h.inclusion_apply n ε hx

/-- The circle acts freely along paths of configurations. -/
theorem IsCoulombFlow.apply_embed_path_ne_zero (h : IsCoulombFlow hT b lam J s q N)
    (hu0 : ∀ x, u x ≠ 0) {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e.toFun (γ t))
    {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v) (n : ℕ)
    (t : ℝ) : J (hT.embed n (v t)) ≠ 0 := by
  rw [ne_eq, h.apply_embed_eq_zero_iff hu0, hv.coe_eq, LinearEquiv.symm_apply_apply]
  have hg := exp_mem_gaugeGroup (FarTopology.InstantonClosed.contMDiff_slice hv.contMDiff t) 1
  simp only [one_mul] at hg
  have hc := (hγ t).gauge hn hg hu0
  exact smul_ne_zero (by linarith [hc.2.1]) (spinor_ne_zero hc)

end MonopoleFloer
