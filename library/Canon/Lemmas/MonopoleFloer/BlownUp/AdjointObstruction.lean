/-
Solutions of the adjoint of the linearised flow on the blow-up are obstructions.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.ConstantTrajectory
import Canon.Lemmas.MonopoleFloer.BlownUp.TangentFlow
import Canon.Lemmas.MonopoleFloer.Reducible.Hessian

/-!
# Obstructions from the adjoint equation

A solution of the adjoint of the linearised flow in Coulomb gauge which decays at both ends consists
of variations of pairs.  Each of them has the same scalar products with the variations of the point
on the blow-up as one such variation.  These form an obstruction along the trajectory.

## Main definition

* `MonopoleFloer.turnedDual he u c θ k`: the variation on the blow-up which belongs to `k`.

## Main results

* `MonopoleFloer.tangentInner_turnedDual`: scalar products on the blow-up and of pairs.
* `MonopoleFloer.isTangent_liftedValue`, `MonopoleFloer.liftedValue_gauge`: the change of the vector
  field by a perturbation.
* `MonopoleFloer.IsCoulombFlow.exists_isObstructionWithin`: decaying solutions of the adjoint
  equation are obstructions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution IsDecayingPath)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open SemilinearFlow (IsFlowLine linearTerm)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Dual

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

variable (u) in
/-- The variation of the point `c` which has the same scalar products with variations as the
variation `k` of its pair, turned by `exp (i θ)`. -/
def turnedDual (c : BlownUp Y) (θ : Y → ℝ) (k : Field Y) : Tangent Y :=
  liftTangent e ⟨c.form, (1 + c.radius)⁻¹, c.spinor⟩
    (turnField he u (fun y => (Complex.exp (θ y * Complex.I))⁻¹) k)

/-- The points of the blow-up with the inverse numbers. -/
private theorem isConfiguration_inv {c : BlownUp Y} (hc : IsConfiguration e c) :
    IsConfiguration e ⟨c.form, (1 + c.radius)⁻¹, c.spinor⟩ :=
  ⟨hc.1, inv_nonneg.2 (by linarith [hc.2.1]), hc.2.2⟩

variable [CompactSpace Y]

include he in
/-- The norm of a variation on the blow-up over one of pairs. -/
private theorem tangentInner_liftTangent_self_le {c : BlownUp Y} (hc : IsConfiguration e c)
    {h : Field Y} (hh : IsSmoothField h) :
    tangentInner e (liftTangent e c h) (liftTangent e c h) ≤
      (4 + 2 * c.radius⁻¹ ^ 2) * fieldNorm e 0 h ^ 2 := by
  have hV := isTangent_liftTangent he hc hh
  have h1 := tangentInner_liftTangent he hc hV hh
  have h2 := fieldNorm_dualTangent_sq_le he hc hV
  set V := liftTangent e c h
  have h3 : IsSmoothField (dualTangent c V) := ⟨hV.1.1,
    ((V.2.1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2).add
      ((c.radius⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hV.1.2)⟩
  have h4 := (le_abs_self _).trans (abs_fieldInner_le he h3 hh)
  rw [← h1] at h4
  have h5 := tangentInner_self_nonneg (e := e) V
  rcases h5.eq_or_lt with h6 | h6
  · rw [← h6]
    positivity
  · refine le_of_mul_le_mul_left ?_ h6
    have h7 := pow_le_pow_left₀ h5 h4 2
    rw [mul_pow, sq (tangentInner e V V)] at h7
    refine h7.trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq (by ring))

section Point

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ x, u x ≠ 0)
  {c : BlownUp Y} (hc : IsConfiguration e c) {θ : Y → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
  {k : Field Y} (hk : IsSmoothField k)

include hn hu0 hc hθ hk

/-- **Scalar products** with the variation on the blow-up and with that of the pair. -/
theorem tangentInner_turnedDual {V : Tangent Y} (hV : IsTangent e c V) :
    tangentInner e V (turnedDual he u c θ k) = fieldInner e (turnedVariation he u c θ V) k := by
  have hg : (fun y => Complex.exp (θ y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hθ 1
  rw [turnedDual, tangentInner_liftTangent he (isConfiguration_inv hc) ⟨hV.1, hV.2⟩
    (isSmoothField_turnField hn (inv_mem_gaugeGroup hg) hk), ← fieldInner_turnField (he := he) hu0
    hg, turnField_inv hu0 hg]
  simp [turnedVariation, dualTangent, pushTangent]

/-- The norm of the variation on the blow-up. -/
theorem tangentInner_turnedDual_self_le :
    tangentInner e (turnedDual he u c θ k) (turnedDual he u c θ k) ≤
      (4 + 2 * (1 + c.radius) ^ 2) * fieldNorm e 0 k ^ 2 := by
  have hg : (fun y => Complex.exp (θ y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hθ 1
  have h1 := tangentInner_liftTangent_self_le he (isConfiguration_inv hc)
    (isSmoothField_turnField hn (inv_mem_gaugeGroup hg) hk)
  have h2 : fieldNorm e 0 (turnField he u (fun y => (Complex.exp (θ y * Complex.I))⁻¹) k) ^ 2 =
      fieldNorm e 0 k ^ 2 := by
    simp only [fieldNorm_zero_sq, turnField, SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 _)) ((inv_mem_gaugeGroup hg).2 _)]
  rwa [h2, BlownUp.radius_mk, inv_inv] at h1

end Point

/-- The variations on the blow-up form a smooth path. -/
theorem isTangentAlong_turnedDual [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e (γ t))
    {θ : ℝ → Y → ℝ} (hθ : FarTopology.InstantonClosed.IsSmoothFamily θ) {k : ℝ → Field Y}
    (hk : IsSmoothFamily k) :
    IsTangentAlong e γ fun t => turnedDual he u (γ t) (θ t) (k t) := by
  have h0 (t : ℝ) : 1 + (γ t).radius ≠ 0 := by linarith [(hc t).2.1]
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Y => (Complex.exp (θ p.1 p.2 * Complex.I))⁻¹ := by
    simp only [← Complex.exp_neg]
    exact ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const).neg).comp_contMDiff hθ
  have h2 : IsSmoothFamily fun t =>
      turnField he u (fun y => (Complex.exp (θ t y * Complex.I))⁻¹) (k t) :=
    ⟨hk.1, (isSmoothFamily_gaugeField he hu hu0 hk
      (G := fun t y => (Complex.exp (θ t y * Complex.I))⁻¹) h1 fun t y => by
        rw [norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one]).2⟩
  have h3 : IsSmoothTangentPath (coordinates fun t =>
      (⟨(γ t).form, (1 + (γ t).radius)⁻¹, (γ t).spinor⟩ : BlownUp Y)) :=
    ⟨hγ.1, (contDiff_const.add hγ.2).inv h0⟩
  have h4 := isTangentAlong_liftTangent he h3 (fun t => isConfiguration_inv (hc t))
    (fun t => inv_ne_zero (h0 t)) h2
  exact ⟨h4.1, fun t => ⟨(h4.2 t).1, (h4.2 t).2⟩⟩

variable [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q p : Field Y → Field Y} (hq : IsTame he u q) (hp : IsTame he u p)

include hu hu0 hq hp

/-- The change of the vector field on the blow-up by a perturbation is tangent to it. -/
theorem isTangent_liftedValue {c : BlownUp Y} (hc : IsConfiguration e c) :
    IsTangent e c (liftedValue e p c) := by
  have h1 := contMDiff_spinorGradient_of_isTame hu hu0 hq hc.1
  have h2 := contMDiff_spinorGradient_of_isTame hu hu0 (isTame_add hu hu0 hq hp) hc.1
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (blownPerturbation p c) := by
    refine (h2.sub h1).congr fun y => ?_
    simp [spinorGradient, blownPerturbation_add hq.smooth hp.smooth hc.1]
  have hx : IsSmoothField c.blowDown :=
    ⟨hc.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  refine ⟨⟨(isSmoothField_apply hp.smooth hx).1,
    h3.sub ((liftedRate e p c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2)⟩, ?_⟩
  have i1 : Integrable (fun y => ⟪c.spinor y, blownPerturbation p c y⟫) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.inner h3.continuous)
  have i2 : Integrable (fun y => ‖c.spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.norm.pow 2)
  simp only [liftedValue, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [integral_sub i1 (i2.const_mul _), integral_const_mul, hc.2.2, mul_one]
  exact sub_self _

/-- The change of the vector field on the blow-up is equivariant. -/
theorem liftedValue_gauge {c : BlownUp Y} (hc : IsConfiguration e c) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) : liftedValue e p (c.gauge (e := e) he u g) =
      turnTangent he u g (liftedValue e p c) := by
  have h1 := blownGradient_gauge hu hu0 (isTame_add hu hu0 hq hp) hg hc.1
  have h2 := (hc.gauge (contMDiff_direction he u hu hu0) hg hu0).1
  rw [blownGradient_add hu hu0 hq hp h2, blownGradient_add hu hu0 hq hp hc.1,
    blownGradient_gauge hu hu0 hq hg hc.1, turnTangent_add] at h1
  exact add_left_cancel h1

end Dual

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The derivative of the vector field in the direction normal to the boundary. -/
theorem hessian_normal {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {c : BlownUp Y}
    (hc : IsSmoothField (c.form, c.spinor)) (hr : c.radius = 0) :
    hessian e.isFrame u q c (0, 1, 0) = (0, rate e.isFrame u q c, 0) := by
  have h1 : c = ⟨c.form, 0, c.spinor⟩ := BlownUp.ext rfl hr rfl
  have h2 := hessian_boundary hu hu0 hq hc.1 (b := 0) contMDiff_const hc.2 (η := 0) contMDiff_const
  have h3 : hessian e.isFrame u q c 0 = 0 := by
    simpa using hessian_smul (he := e.isFrame) (u := u) (q := q) c 0 0
  rw [← h1] at h2
  have h4 := h3.symm.trans (h2 0)
  have h5 := h2 1
  rw [h5]
  refine Prod.ext (congrArg Prod.fst h4).symm (Prod.ext (mul_one _) ?_)
  exact (congrArg (fun V : Tangent Y => V.2.2) h4).symm

variable [ConnectedSpace Y] {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} {ε : P} {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ}
  {v g : ℝ → FrameFields e.isFrame SpinorPair}

/-- **Inside the boundary** the solutions of the adjoint equation have no component normal to it. -/
theorem IsCoulombFlow.inner_normal_eq_zero (h : IsCoulombFlow hT b lam J 0 q N)
    (hg : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(g t)) (hv : IsCoulombPath u γ θ v)
    {B : ℝ → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)}
    (hB : ∀ t x, (hT.inclusion ^ 2) (linearTerm J (N 0 ε) (hT.embed 2 (v t)) x) =
      B t ((hT.inclusion ^ 2) x))
    (hgB : IsSolution b (-lam) (fun t => ContinuousLinearMap.adjoint (B t) (g t)) fun t => g t)
    (hq : IsTame e.isFrame u (q ε)) (hγ : IsSmoothTangentPath (coordinates γ))
    (hc : ∀ t, IsConfiguration e.toFun (γ t)) (hr : ∀ t, (γ t).radius = 0)
    (hflow : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient e.isFrame u (q ε) (γ t))
    {x' : Completion (FrameFields e.isFrame SpinorPair)}
    (hx' : Tendsto (fun t => hT.embed 2 (v t)) atTop (𝓝 x'))
    (hg' : Tendsto (fun t => (g t : Completion (FrameFields e.isFrame SpinorPair))) atTop (𝓝 0))
    (hg'' : Tendsto (fun t => (g t : Completion (FrameFields e.isFrame SpinorPair))) atBot (𝓝 0))
    {w : ℝ → FrameFields e.isFrame SpinorPair}
    (hw : ∀ t, ⇑(w t) = extendedSection (0, turnedVariation e.isFrame u (γ t) (θ t) (0, 1, 0)))
    (t : ℝ) : ⟪w t, g t⟫ = 0 := by
  have hV : IsTangentAlong e.toFun γ fun _ => (0, 1, 0) :=
    ⟨⟨isSmoothFamily_const ⟨contMDiff_const, contMDiff_const⟩, contDiff_const⟩,
      fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩⟩
  have hs (t : ℝ) : (1 - (0 : ℝ)) *
      ((γ t).radius - (blownGradient e.isFrame u (q ε) (γ t)).2.1) = 0 := by
    simp [blownGradient, hr]
  have hws : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(w t) := by
    rw [funext hw]
    exact isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const,
      isSmoothFamily_turnedVariation hu hu0 hγ hV.1 hv.contMDiff⟩
  have h0 := h.adjoint_fst_eq_zero hu hu0 hg hgB hq hγ hc hflow hv hB hs hx' hg' hg''
  refine eq_zero_of_hasDerivAt_mul (f := fun t => ⟪w t, g t⟫) (K := fun _ => 1) (fun t => ?_)
    (fun _ => zero_le_one) ?_ t
  · obtain ⟨w', D, hw', hD, hD'⟩ := h.exists_fderiv_turnedVariation hu hu0 hγ hc hV hq hflow hv
      (f := fun _ => 0) contMDiff_const hw t rfl rfl
    obtain ⟨j, -, hj⟩ := h.exists_phase (v t)
    refine (h.hasDerivAt_inner_adjoint hu hu0 hg hgB (hB t) hws (hj 2) hw' (hD 0)).congr_deriv ?_
    rw [h.inner_phase_eq_zero hu hu0 hg hgB hq hγ hc hflow hv hB hs hx' hg' (hj 2), mul_zero,
      add_zero, one_mul, inner_eq_integral_add hD', inner_eq_integral_add (hw t), h0]
    have h1 : linearisedFlow e.isFrame u (q ε) γ (fun _ => (0, 1, 0)) t =
        (0, rate e.isFrame u (q ε) (γ t), 0) := by
      rw [linearisedFlow, hessian_normal hu hu0 hq (hc t).1 (hr t)]
      refine (congrArg (· + _) ?_).trans (zero_add _)
      exact Prod.ext (funext fun y => funext fun k => deriv_const _ _)
        (Prod.ext (deriv_const _ _) (funext fun y => deriv_const _ _))
    rw [h1, hessian_normal hu hu0 hq (hc t).1 (hr t)]
    simp only [Pi.zero_apply, mul_zero]
    congr 2
    refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · have h2 : frameDeriv e.toFun k (0 : Y → ℝ) y = 0 :=
        Manifold.FrameHodge.frameDeriv_constant (0 : ℝ) k y
      simp [turnedVariation, turnField, pushTangent, orbitDirection, h2]
    · simp only [turnedVariation, turnField, pushTangent, orbitDirection, Prod.snd_add,
        Pi.add_apply, Pi.zero_apply, Pi.smul_apply, zero_smul, smul_zero, add_zero, sub_zero,
        one_smul, ← SeibergWitten.spinorSMul_add, ← add_smul, add_sub_cancel]
  · refine squeeze_zero_norm (fun t => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hg')
    have h1 : ‖w t‖ ^ 2 = 1 := by
      have hg : (fun y => Complex.exp (θ t y * Complex.I)) ∈ gaugeGroup Y := hv.mem_gaugeGroup t
      rw [← real_inner_self_eq_norm_sq, inner_eq_integral_add (hw t), hw t,
        LinearEquiv.symm_apply_apply, turnedVariation, fieldInner_turnField hu0 hg]
      simpa [fieldInner, pushTangent] using (hc t).2.2
    rw [Completion.norm_coe]
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1, one_mul]

/-- **Solutions of the adjoint equation are obstructions** along the trajectory. -/
theorem IsCoulombFlow.exists_isObstructionWithin (h : IsCoulombFlow hT b lam J s q N)
    (hq : ∀ ε, IsTame e.isFrame u (q ε)) (hγ : ∃ a a', IsTrajectory e.isFrame u (q ε) a a' γ)
    (hv : IsCoulombPath u γ θ v) {x x' : Completion (FrameFields e.isFrame SpinorPair)}
    (hy : IsFlowLine b lam (N 0 ε) x x' fun t => hT.embed 2 (v t)) {T : Set (ℝ → Tangent Y)}
    (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    {B : ℝ →ᵇ (Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair))}
    (hB : ∀ t x, (hT.inclusion ^ 2) (linearTerm J (N 0 ε) (hT.embed 2 (v t)) x) =
      B t ((hT.inclusion ^ 2) x)) {κ : ℝ} (hκ : 0 < κ)
    (hg : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(g t))
    (hgκ : IsDecayingPath κ fun t => (g t : Completion (FrameFields e.isFrame SpinorPair)))
    (hgB : IsSolution b (-lam) (fun t => ContinuousLinearMap.adjoint (B t) (g t)) fun t => g t) :
    ∃ k, IsObstructionWithin e.isFrame u (q ε) T γ k ∧ (k = 0 → g = 0) ∧
      ∀ p : Field Y → Field Y, IsTame e.isFrame u p → ∀ w : ℝ → FrameFields e.isFrame SpinorPair,
        (∀ t, ∃ c : BlownUp Y, c = pairPoint e.toFun (extendedSection.symm ⇑(v t)).2 ∧
          ⇑(w t) = extendedSection (0, (liftedValue e.toFun p c).1, (1 + c.radius) •
            (liftedValue e.toFun p c).2.2 + (liftedValue e.toFun p c).2.1 • c.spinor)) →
        ∫ t, tangentInner e.toFun (k t) (liftedValue e.toFun p (γ t)) = ∫ t, ⟪w t, g t⟫ := by
  obtain ⟨a, a', hγ1, hc, hflow, ⟨c₀, -, -, hb, -⟩, c₁, -, -, ht, -⟩ := hγ
  have hl {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
      Tendsto (fun t => (g t : Completion (FrameFields e.isFrame SpinorPair))) l (𝓝 0) := by
    obtain ⟨C, hC⟩ := hgκ
    refine squeeze_zero_norm hC ?_
    have h1 := (Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hκ)))
    simpa using h1.const_mul C
  have hgt := hl tendsto_abs_atTop_atTop
  have hgb := hl tendsto_abs_atBot_atTop
  have hs' (t : ℝ) : (1 - s) *
      ((γ t).radius - (blownGradient e.isFrame u (q ε) (γ t)).2.1) = 0 := by
    obtain ⟨h1, -⟩ | ⟨-, h1, -⟩ := hs
    · rw [h1, sub_self, zero_mul]
    · simp [blownGradient, h1]
  have h0 := h.adjoint_fst_eq_zero hu hu0 hg hgB (hq ε) hγ1 hc hflow hv hB hs' hy.tendsto_atTop hgt
    hgb
  have hj {t : ℝ} {j : FrameFields e.isFrame SpinorPair} (hj : J (hT.embed 2 (v t)) =
      hT.embed 2 j) : ⟪j, g t⟫ = 0 :=
    h.inner_phase_eq_zero hu hu0 hg hgB (hq ε) hγ1 hc hflow hv hB hs' hy.tendsto_atTop hgt hj
  let K (t : ℝ) : Field Y := (extendedSection.symm ⇑(g t)).2
  have hK : IsSmoothFamily K :=
    (isSmoothFamily_extendedSection_iff (w := fun t => extendedSection.symm ⇑(g t))).1
      (by simpa only [LinearEquiv.apply_symm_apply] using hg) |>.2
  have hKK (t : ℝ) : fieldInner e.toFun (K t) (K t) = ‖g t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      inner_eq_integral_add (extendedSection.apply_symm_apply ⇑(g t)).symm, h0]
    simp [K]
  let k (t : ℝ) : Tangent Y := turnedDual e.isFrame u (γ t) (θ t) (K t)
  have hk : IsTangentAlong e.toFun γ k :=
    isTangentAlong_turnedDual e.isFrame hu hu0 hγ1 hc hv.contMDiff hK
  have hθ (t : ℝ) := FarTopology.InstantonClosed.contMDiff_slice hv.contMDiff t
  have hkV {t : ℝ} {V : Tangent Y} (hV : IsTangent e.toFun (γ t) V)
      {w : FrameFields e.isFrame SpinorPair}
      (hw : ⇑w = extendedSection (0, turnedVariation e.isFrame u (γ t) (θ t) V)) :
      tangentInner e.toFun (k t) V = ⟪w, g t⟫ := by
    rw [tangentInner_comm, inner_eq_integral_add hw, tangentInner_turnedDual e.isFrame hn hu0
      (hc t) (hθ t) (isSmoothField_slice hK t) hV]
    simp [K]
  have hsec {V : ℝ → Tangent Y} (hV : IsSmoothTangentPath V) :
      ∃ w : ℝ → FrameFields e.isFrame SpinorPair, FarTopology.InstantonClosed.IsSmoothFamily
        (fun t => ⇑(w t)) ∧
        ∀ t, ⇑(w t) = extendedSection (0, turnedVariation e.isFrame u (γ t) (θ t) (V t)) := by
    have h1 := isSmoothFamily_turnedVariation (e := e) hu hu0 hγ1 hV hv.contMDiff
    refine ⟨fun t => .mk e.isFrame _ (contMDiff_extendedSection
      ⟨contMDiff_const, isSmoothField_slice h1 t⟩), ?_, fun t => rfl⟩
    exact isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, h1⟩
  refine ⟨k, ⟨?_, hk, ?_, fun V hVT hV ⟨R, hR⟩ => ?_⟩, fun hk0 => funext fun t => ?_,
    fun p hp w hw => integral_congr_ae (ae_of_all _ fun t => ?_)⟩
  · obtain ⟨-, h1⟩ | ⟨h1, hr, h2⟩ := hs
    · exact h1 ▸ mem_univ _
    · rw [h2]
      intro t
      obtain ⟨w, -, hw⟩ := hsec (V := fun _ => (0, 1, 0))
        ⟨isSmoothFamily_const ⟨contMDiff_const, contMDiff_const⟩, contDiff_const⟩
      have h3 := hkV (V := (0, 1, 0)) ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩ (hw t)
      have h' : IsCoulombFlow hT b lam J 0 q N := h1 ▸ h
      rw [h'.inner_normal_eq_zero hu hu0 hg hv hB hgB (hq ε) hγ1 hc hr hflow hy.tendsto_atTop
        hgt hgb hw t] at h3
      simpa [tangentInner, fieldInner] using h3
  · obtain ⟨C, hC⟩ := hgκ
    obtain ⟨L, hL, hL'⟩ := exists_isCompact_of_tendsto hγ1.2.continuous hb ht
    obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn continuousOn_id
    refine ⟨(4 + 2 * (1 + M) ^ 2) * (4 * C ^ 2), 2 * κ, by positivity, fun t => ?_⟩
    have h1 : fieldNorm e.toFun 0 (K t) ^ 2 ≤ 4 * C ^ 2 * Real.exp (-(2 * κ) * |t|) := by
      have h2 := hC t
      rw [Completion.norm_coe] at h2
      calc fieldNorm e.toFun 0 (K t) ^ 2 ≤ 4 * fieldInner e.toFun (K t) (K t) :=
            fieldNorm_zero_sq_le_fieldInner e.isFrame (isSmoothField_slice hK t)
        _ ≤ 4 * (C * Real.exp (-κ * |t|)) ^ 2 := by
            rw [hKK]
            gcongr
        _ = 4 * C ^ 2 * Real.exp (-(2 * κ) * |t|) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            ring_nf
    have h2 := tangentInner_turnedDual_self_le e.isFrame hn hu0 (hc t) (hθ t)
      (isSmoothField_slice hK t)
    have h3 : (γ t).radius ≤ M := (le_abs_self _).trans (hM _ (hL' t))
    have h4 := (hc t).2.1
    have h5 : 4 + 2 * (1 + (γ t).radius) ^ 2 ≤ 4 + 2 * (1 + M) ^ 2 := by gcongr
    exact h2.trans ((mul_le_mul h5 h1 (sq_nonneg _) (by positivity)).trans_eq (by ring))
  · obtain ⟨w, hws, hw⟩ := hsec hV.1
    have hL := hV.linearisedFlow hu hu0 (hq ε) hγ1 hc hflow
    have h1 (t : ℝ) : HasDerivAt (fun t => tangentInner e.toFun (k t) (V t))
        (tangentInner e.toFun (k t) (linearisedFlow e.isFrame u (q ε) γ V t)) t := by
      obtain ⟨j, -, hj'⟩ := h.exists_phase (v t)
      obtain ⟨wL, -, hwL⟩ := hsec hL.1
      refine ((h.hasDerivAt_inner_turnedVariation hu hu0 hg hgB (hq ε) hγ1 hc hflow hv hB hV
        (f := 0) contMDiff_const hw t ?_ (hs' t) (hj' 2)).congr_deriv ?_).congr_of_eventuallyEq
          (.of_forall fun t => hkV (hV.2 t) (hw t))
      · obtain ⟨h1, -⟩ | ⟨-, h1, h2⟩ := hs
        · rw [h1, sub_self, zero_mul]
        · have h3 := hessian_boundary hu hu0 (hq ε) (hc t).1.1 (hV.2 t).1.1 (hc t).1.2 (hV.2 t).1.2
            (V t).2.1
          have h4 : γ t = ⟨(γ t).form, 0, (γ t).spinor⟩ := BlownUp.ext rfl (h1 t) rfl
          rw [← h4] at h3
          have h5 : (V t).2.1 = 0 := (h2 ▸ hVT : V ∈ boundaryVariations) t
          have h6 : (hessian e.isFrame u (q ε) (γ t) (V t)).2.1 = _ :=
            congrArg (fun W : Tangent Y => W.2.1) h3
          rw [h6, h5, mul_zero, sub_zero, mul_zero]
      · rw [hkV (hL.2 t) (hwL t), hj (hj' 2), inner_eq_integral_add (hwL t), h0,
          orbitDirection_zero, add_zero]
        simp
    have h2 : HasCompactSupport fun t => tangentInner e.toFun (k t) (V t) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_
      rw [mem_Icc, ← abs_le, not_le] at ht
      simp [hR t ht.le, tangentInner, fieldInner]
    have h3 : Continuous fun t =>
        tangentInner e.toFun (k t) (linearisedFlow e.isFrame u (q ε) γ V t) :=
      ((contDiff_fieldInner e.isFrame hk.1.1 hL.1.1).add (hk.1.2.mul hL.1.2)).continuous
    have h4 := h2.deriv
    rw [funext fun t => (h1 t).deriv] at h4
    exact integral_eq_zero_of_hasDerivAt_of_integrable h1 (h3.integrable_of_hasCompactSupport h4)
      ((continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt).integrable_of_hasCompactSupport
        h2)
  · have h1 : k t = 0 := congrFun hk0 t
    have h2 : (1 + (γ t).radius)⁻¹ ≠ 0 := inv_ne_zero (by linarith [(hc t).2.1])
    have h3 := pushTangent_liftTangent (e := e.toFun)
      (c := ⟨(γ t).form, (1 + (γ t).radius)⁻¹, (γ t).spinor⟩) h2
      (turnField e.isFrame u (fun y => (Complex.exp (θ t y * Complex.I))⁻¹) (K t))
    have h4 : ‖g t‖ ^ 2 = 0 := by
      rw [← hKK, ← fieldInner_turnField (he := e.isFrame) hu0
        (inv_mem_gaugeGroup (hv.mem_gaugeGroup t)), ← h3]
      simp only [k, turnedDual] at h1
      rw [h1]
      simp [pushTangent, fieldInner]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  · obtain ⟨c, hcp, hwt⟩ := hw t
    rw [hv.pairPoint_eq hn hu0 hc t] at hcp
    refine hkV (isTangent_liftedValue e.isFrame hu hu0 (hq ε) hp (hc t)) (hwt.trans (congrArg _ ?_))
    rw [hcp, liftedValue_gauge e.isFrame hu hu0 (hq ε) hp (hc t) (hv.mem_gaugeGroup t)]
    refine Prod.ext rfl (Prod.ext rfl (funext fun y => (add_comm _ _).trans ?_))
    exact ((SeibergWitten.spinorSMul_add _ _ _ _).trans (congrArg₂ (· + ·)
      (SeibergWitten.spinorSMul_smul _ _ _ _) (SeibergWitten.spinorSMul_smul _ _ _ _))).symm

end MonopoleFloer
