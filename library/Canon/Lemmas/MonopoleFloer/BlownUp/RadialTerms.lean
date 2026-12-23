/-
Terms along the radius of the flow on the blow-up in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSymmetry
import Canon.Lemmas.MonopoleFloer.BlownUp.OrderRadius
import Canon.Lemmas.MonopoleFloer.BlownUp.PairPoint
import Canon.Lemmas.MonopoleFloer.Push.Gradient

/-!
# Terms along the radius

The constant gauge transformations act on the unit spinor and leave the radius.  If a term along the
unit spinor is added to the vector field in Coulomb gauge, then the same happens to the maps of the
flow in every order.  An example is the gradient of a function of the norm of the spinor.

## Main results

* `MonopoleFloer.IsCoulombFlow.orderSpinor_rotate`: rotations of the unit spinor.
* `MonopoleFloer.IsCoulombFlow.add_smul_orderSpinor`: terms along the unit spinor.
* `MonopoleFloer.IsCoulombFlow.add_radialTerm`: gradients of functions of the norm of the spinor.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction direction_sq_add_sq_add_sq)
open SemilinearFlow (rotate)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s s' : ℝ}
  {q q' : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

namespace IsCoulombFlow

variable (h : IsCoulombFlow hT b lam J s q N)
include h

/-- Rotations commute with the inclusions. -/
theorem inclusion_pow_rotate (n : ℕ) (θ : ℝ)
    (x : Completion (FrameFields e.isFrame SpinorPair)) :
    (hT.inclusion ^ n) (rotate J θ x) = rotate J θ ((hT.inclusion ^ n) x) := by
  simp only [SemilinearFlow.rotate_apply, map_add, map_smul, phase_inclusion_pow h.exists_phase]

/-- Two functions agree off the zeros of the generator if they do so on the smooth sections whose
spinor is not zero. -/
theorem eq_of_embed {m : ℕ} {f g : Completion (FrameFields e.isFrame SpinorPair) → ℝ}
    (hf : ContinuousOn f {x | J x ≠ 0}) (hg : ContinuousOn g {x | J x ≠ 0})
    (hfg : ∀ v : FrameFields e.isFrame SpinorPair, (extendedSection.symm ⇑v).2.2 ≠ 0 →
      f (hT.embed m v) = g (hT.embed m v)) {x : Completion (FrameFields e.isFrame SpinorPair)}
    (hx : J x ≠ 0) : f x = g x :=
  smul_left_injective ℝ (ne_of_apply_ne J (hx.trans_eq (map_zero J).symm)) (h.eqOn (m := m)
    (f := fun x => f x • x) (g := fun x => g x • x) (hf.smul continuousOn_id)
      (hg.smul continuousOn_id) (fun v hv => congrArg (· • _) (hfg v hv)) hx)

variable (hu0 : ∀ x, u x ≠ 0)
include hu0

/-- The circle acts freely at the rotated points. -/
theorem apply_rotate_ne_zero (θ : ℝ) {x : Completion (FrameFields e.isFrame SpinorPair)}
    (hx : J x ≠ 0) : J (rotate J θ x) ≠ 0 := by
  have hJ := h.isCircleAction_phase hu0
  rw [← hJ.rotate_comm, ← norm_ne_zero_iff, hJ.norm_rotate]
  exact norm_ne_zero_iff.2 hx

/-- The radius is invariant under rotations. -/
theorem orderRadius_rotate (n : ℕ) (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) :
    orderRadius hT J n (rotate J θ x) = orderRadius hT J n x := by
  have hJ := h.isCircleAction_phase hu0
  rw [orderRadius, h.inclusion_pow_rotate, ← hJ.rotate_comm, hJ.norm_rotate, orderRadius]

/-- The unit spinor is equivariant under rotations. -/
theorem orderSpinor_rotate (n : ℕ) (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) :
    orderSpinor hT J n (rotate J θ x) = rotate J θ (orderSpinor hT J n x) := by
  have hJ := h.isCircleAction_phase hu0
  rw [orderSpinor, orderSpinor, h.inclusion_pow_rotate, ← hJ.rotate_comm, hJ.norm_rotate, map_neg,
    map_smul, hJ.rotate_comm, hJ.rotate_comm]

/-- A function which is given by the points of the blow-up is invariant under rotations if it is so
under constant gauge transformations. -/
theorem apply_rotate_eq {m : ℕ} {f : Completion (FrameFields e.isFrame SpinorPair) → ℝ}
    (hf : ContinuousOn f {x | J x ≠ 0}) {F : BlownUp Y → ℝ}
    (hfF : ∀ v : FrameFields e.isFrame SpinorPair, (extendedSection.symm ⇑v).2.2 ≠ 0 →
      f (hT.embed m v) = F (pairPoint e.toFun (extendedSection.symm ⇑v).2))
    (hF : ∀ c : BlownUp Y, IsSmoothField (c.form, c.spinor) → ∀ z : ℂ, ‖z‖ = 1 →
      F (c.gauge e.isFrame u fun _ => z) = F c) (θ : ℝ)
    {x : Completion (FrameFields e.isFrame SpinorPair)} (hx : J x ≠ 0) :
    f (rotate J θ x) = f x := by
  choose R hR hJR using h.exists_phase
  refine h.eq_of_embed (m := m) (f := fun x => f (rotate J θ x)) (hf.comp
    (rotate J θ).continuous.continuousOn fun _ hx => h.apply_rotate_ne_zero hu0 θ hx) hf
      (fun v hv => ?_) hx
  have hz : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have h1 : rotate J θ (hT.embed m v) =
      hT.embed m (v + Real.sin θ • R v + (1 - Real.cos θ) • R (R v)) := by
    simp only [SemilinearFlow.rotate_apply, hJR, map_add, map_smul]
  have h2 := coe_add_phase hu0 hR v θ
  rw [h1, hfF _ ?_, hfF v hv, h2, LinearEquiv.symm_apply_apply,
    pairPoint_turn (he := e.isFrame) hu0 hz]
  · exact hF _ (isSmoothField_pairPoint (isSmoothExtended_symm v.contMDiff).2) _ hz
  · rw [h2, LinearEquiv.symm_apply_apply]
    refine fun h3 => hv (funext fun y => norm_eq_zero.1 ?_)
    rw [← SeibergWitten.norm_spinorSMul (direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) hz]
    exact norm_eq_zero.2 (congrFun h3 y)

/-- **Terms along the unit spinor**: if the vector field of a perturbation differs from another one
by such a term, so do the maps of the flow. -/
theorem add_smul_orderSpinor {F : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) → ℝ}
    (hF : ∀ n, ContDiffOn ℝ ∞ (fun p : P × Completion (FrameFields e.isFrame SpinorPair) =>
      F n p.1 p.2) (univ ×ˢ {x | J x ≠ 0})) {G : P → FrameFields e.isFrame SpinorPair → ℝ}
    (hFG : ∀ n ε (v : FrameFields e.isFrame SpinorPair), (extendedSection.symm ⇑v).2.2 ≠ 0 →
      F n ε (hT.embed (n + 2) v) = G ε v)
    (hG : ∀ ε (v : FrameFields e.isFrame SpinorPair), (extendedSection.symm ⇑v).2.2 ≠ 0 →
      coulombField e.isFrame u s' (q' ε) (extendedSection.symm ⇑v) =
        coulombField e.isFrame u s (q ε) (extendedSection.symm ⇑v) +
          (0, 0, G ε v • (pairPoint e.toFun (extendedSection.symm ⇑v).2).spinor)) :
    IsCoulombFlow hT b lam J s' q' fun n ε x =>
      N n ε x + F n ε x • orderSpinor hT J (n + 2) x where
  exists_eigenvector := h.exists_eigenvector
  exists_finset := h.exists_finset
  exists_phase := h.exists_phase
  contDiffOn n := (h.contDiffOn n).add ((hF n).smul ((contDiffOn_orderSpinor h.exists_phase
    (n + 2)).snd.comp contDiff_snd.contDiffOn fun _ hp => hp.2))
  exists_value ε v hv := by
    obtain ⟨w, hw, hw'⟩ := h.exists_value ε v hv
    let z : FrameFields e.isFrame SpinorPair := .mk e.isFrame
      (extendedSection (0, 0, (pairPoint e.toFun (extendedSection.symm ⇑v).2).spinor))
      (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const,
        (isSmoothField_pairPoint (isSmoothExtended_symm v.contMDiff).2).2⟩)
    refine ⟨w + G ε v • z, ?_, fun n => ?_⟩
    · rw [hG ε v hv, map_add, FrameFields.coe_add, FrameFields.coe_smul, hw,
        show ⇑z = extendedSection _ from rfl, ← map_smul]
      refine congrArg _ (congrArg _ (Prod.ext (smul_zero _) (Prod.ext (smul_zero _) rfl)))
    · rw [hw', hFG n ε v hv, orderSpinor_embed hu0 h.exists_phase (n + 2) (φ := z) rfl,
        ← map_smul, ← map_add]
      exact congrArg _ (by abel)

end IsCoulombFlow

/-- **Gradients of functions of the norm of the spinor** are terms along the unit spinor. -/
theorem IsCoulombFlow.add_radialTerm [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hq : ∀ ε, IsTame e.isFrame u (q ε)) (h : IsCoulombFlow hT b lam J 1 q N) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) :
    IsCoulombFlow hT b lam J 1 (fun ε => q ε + radialTerm e.toFun κ) fun n ε x =>
      N n ε x + (κ (orderRadius hT J (n + 2) x ^ 2) * orderRadius hT J (n + 2) x) •
        orderSpinor hT J (n + 2) x := by
  have hρ (n : ℕ) : ContDiffOn ℝ ∞ (fun p : P × Completion (FrameFields e.isFrame SpinorPair) =>
      orderRadius hT J (n + 2) p.2) (univ ×ˢ {x | J x ≠ 0}) :=
    (contDiffOn_orderSpinor h.exists_phase (n + 2)).fst.comp contDiff_snd.contDiffOn
      fun _ hp => hp.2
  refine h.add_smul_orderSpinor hu0 (F := fun n _ x => κ (orderRadius hT J (n + 2) x ^ 2) *
    orderRadius hT J (n + 2) x) (fun n => (hκ.comp_contDiffOn ((hρ n).pow 2)).mul (hρ n))
      (G := fun _ v => κ ((pairPoint e.toFun (extendedSection.symm ⇑v).2).radius ^ 2) *
        (pairPoint e.toFun (extendedSection.symm ⇑v).2).radius) (fun n ε v hv => ?_)
          fun ε v hv => ?_
  · rw [orderRadius_embed hu0 h.exists_phase]
  · have hx := (isSmoothExtended_symm v.contMDiff).2
    have h1 := (blownGradient_add_radialTerm_of_isSmoothField hu hu0 (hq ε) hκ
      (isSmoothField_pairPoint hx) (isConfiguration_blowUp e.isFrame hx hv).1.2.2).2
    simp only [coulombField, h1]
    refine Prod.ext (add_zero _).symm (Prod.ext ?_ ?_)
    · simp
    · simp only [Prod.snd_add, Prod.fst_add]
      module

end MonopoleFloer
