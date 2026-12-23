/-
The derivative of the flow in Coulomb gauge in the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPoint
import Canon.Lemmas.MonopoleFloer.BlownUp.PairPoint

/-!
# The derivative in the perturbation

The flow in Coulomb gauge of a linear family of perturbations depends on the parameter by the change
of the vector field on the blow-up.

## Main results

* `MonopoleFloer.IsCoulombFlow.exists_fderiv_parameter`: the derivative in every order.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold UniformSpace FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι : Type*} {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {s : ℝ} {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Q : TameFamily e.isFrame u E}
  {N : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}
  (h : IsCoulombFlow hT b lam J s (fun ε => q + Q.map ε) N)

include hu hu0 hq h

/-- **The derivative in the parameter** is the change of the vector field. -/
theorem IsCoulombFlow.exists_fderiv_parameter {v : FrameFields e.isFrame SpinorPair}
    (hv : (extendedSection.symm ⇑v).2.2 ≠ 0) {c : BlownUp Y}
    (hc : c = pairPoint e.toFun (extendedSection.symm ⇑v).2) (ε p : E) :
    ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, (liftedValue e.toFun (Q.map p) c).1,
        (1 + c.radius) • (liftedValue e.toFun (Q.map p) c).2.2 +
          (s * (liftedValue e.toFun (Q.map p) c).2.1) • c.spinor) ∧
      ∀ n, fderiv ℝ (fun δ => N n δ (hT.embed (n + 2) v)) ε p = hT.embed (n + 2) w := by
  choose W hW hWN using fun δ => h.exists_value δ v hv
  have h1 (r : ℝ) : ⇑(W (ε + r • p)) = ⇑(W ε) + r • extendedSection
      (0, (liftedValue e.toFun (Q.map p) c).1,
        (1 + c.radius) • (liftedValue e.toFun (Q.map p) c).2.2 +
          (s * (liftedValue e.toFun (Q.map p) c).2.1) • c.spinor) := by
    rw [hW, hW, map_add, ← add_assoc, coulombField_add hu hu0 (isTame_add hu hu0 hq (Q.isTame ε))
      (Q.isTame _) s (isSmoothExtended_symm v.contMDiff).2 hc, map_smul, liftedValue_smul, map_add,
      ← map_smul]
    congr 2
    refine Prod.ext (by simp) (Prod.ext rfl ?_)
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    module
  set w := W (ε + p) - W ε with hw
  have h2 (r : ℝ) : W (ε + r • p) = W ε + r • w := FrameFields.ext' (by
    have h3 := h1 1
    rw [one_smul, one_smul] at h3
    rw [FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_sub, h3, add_sub_cancel_left,
      h1])
  refine ⟨w, ?_, fun n => ?_⟩
  · rw [hw, FrameFields.coe_sub, ← one_smul ℝ p, h1, one_smul, one_smul, add_sub_cancel_left]
  · have hJ : J (hT.embed (n + 2) v) ≠ 0 := (h.apply_embed_eq_zero_iff hu0 _ v).not.2 hv
    have h3 : DifferentiableAt ℝ (fun δ => N n δ (hT.embed (n + 2) v)) ε :=
      (((h.contDiffOn n).contDiffAt (x := (ε, hT.embed (n + 2) v)) ((isOpen_univ.prod
        (isOpen_ne_fun J.continuous continuous_const)).mem_nhds ⟨mem_univ ε, hJ⟩)).comp
          (f := fun δ => (δ, hT.embed (n + 2) v)) ε
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    refine (h3.hasFDerivAt.hasLineDerivAt p).unique ?_
    have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const (hT.embed (n + 2) w)).const_add
      (hT.embed (n + 2) (W ε + freeOperator hn v))
    rw [one_smul] at h4
    refine h4.congr_of_eventuallyEq (.of_forall fun r => ?_)
    simp only [hWN, h2, map_add, map_smul, id]
    abel

end MonopoleFloer
