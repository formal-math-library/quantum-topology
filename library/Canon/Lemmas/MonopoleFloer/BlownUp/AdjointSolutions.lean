/-
Solutions of the adjoint of the linearised flow on the blow-up in Coulomb gauge.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.AdjointPairing
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVariation
import Canon.Lemmas.MonopoleFloer.BlownUp.Orthogonality

/-!
# The adjoint of the linearised flow in Coulomb gauge

The linearised flow on the triples `(ξ, a, (1 + r) φ)` has a term which makes the circles stable.  A
solution of its adjoint which decays at both ends is orthogonal to the circles, and its first
component solves an equation of second order and is zero.  So the solution consists of variations of
pairs which are orthogonal to the gauge orbits.

## Main results

* `MonopoleFloer.IsCoulombFlow.hasDerivAt_inner_turnedVariation`: scalar products with variations.
* `MonopoleFloer.IsCoulombFlow.inner_phase_eq_zero`: solutions are orthogonal to the circles.
* `MonopoleFloer.IsCoulombFlow.adjoint_fst_eq_zero`: the first component is zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_timeDeriv contMDiff_slice
  hasDerivAt_timePartial)
open FarTopology.InstantonClosed.Cylinder (IsSolution IsDecayingPath)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsHyperbolicAt IsFlowLine linearTerm)
open FurtherProofs.InstantonKnot (eq_of_forall_inner_basis)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A function which grows at a rate that is never negative is zero if it tends to zero. -/
theorem eq_zero_of_hasDerivAt_mul {f K : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (K t * f t) t)
    (hK : ∀ t, 0 ≤ K t) (h : Tendsto f atTop (𝓝 0)) (t : ℝ) : f t = 0 := by
  have h1 (t : ℝ) : HasDerivAt (fun t => f t ^ 2) (2 * (K t * f t ^ 2)) t :=
    ((hf t).pow 2).congr_deriv (by ring)
  have h2 : Monotone fun t => f t ^ 2 :=
    monotone_of_deriv_nonneg (fun t => (h1 t).differentiableAt) fun t => by
      rw [(h1 t).deriv]
      exact mul_nonneg zero_le_two (mul_nonneg (hK t) (sq_nonneg _))
  have h3 := h2.ge_of_tendsto (by simpa using h.pow 2) t
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))

/-- The gauge directions of a point belong to those of its pair. -/
theorem turnedVariation_gaugeDirection {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0) (c : BlownUp Y) (θ f : Y → ℝ) :
    turnedVariation he u c θ (gaugeDirection (e := e) he u c f) =
      orbitDirection he u (c.gauge he u fun y => Complex.exp (θ y * Complex.I)).toPair f := by
  rw [toPair_gauge, orbitDirection_gaugeField hu0]
  exact congrArg _ (pushTangent_gaugeDirection ⟨c.form, 1 + c.radius, c.spinor⟩ f)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  {g : ℝ → FrameFields e.isFrame SpinorPair}
  (hg : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(g t))
  {B : ℝ → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  (hgB : IsSolution b (-lam) (fun t => ContinuousLinearMap.adjoint (B t) (g t)) fun t => g t)

include hu hu0 h hg hgB

/-- **The derivative of a solution of the adjoint equation** in the time, tested with smooth
sections. -/
theorem IsCoulombFlow.exists_hasDerivAt_adjoint (t : ℝ) :
    ∃ g' : FrameFields e.isFrame SpinorPair, (∀ y, HasDerivAt (fun r => g r y) (g' y) t) ∧
      HasDerivAt (fun r => (g r : Completion (FrameFields e.isFrame SpinorPair))) g' t ∧
      ∀ w : FrameFields e.isFrame SpinorPair, ⟪w, g'⟫ =
        ⟪B t w, (g t : Completion (FrameFields e.isFrame SpinorPair))⟫ -
          ⟪freeOperator hn w, g t⟫ := by
  have hd := contMDiff_timeDeriv hg
  have h0 (y : Y) := hasDerivAt_timePartial hg t y
  set g' : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hd t)
  have h1 : HasDerivAt (fun r => (g r : Completion (FrameFields e.isFrame SpinorPair))) g' t :=
    (isJetScale_freeOperator hu hu0 hn hT).hasDerivAt_embed hg (v := g') h0 0
  set a : FrameFields e.isFrame SpinorPair := freeOperator hn (g t) with ha
  have h2 : (g' : Completion (FrameFields e.isFrame SpinorPair)) =
      ContinuousLinearMap.adjoint (B t) (g t) - a := by
    refine eq_of_forall_inner_basis (b := b) fun k => ?_
    obtain ⟨v, hv, hv'⟩ := h.exists_eigenvector k
    have h3 := ((innerSL ℝ (b k)).hasFDerivAt.comp_hasDerivAt t h1).unique (hgB k t)
    have h4 : ⟪b k, (a : Completion (FrameFields e.isFrame SpinorPair))⟫ =
        -lam k * ⟪b k, (g t : Completion (FrameFields e.isFrame SpinorPair))⟫ := by
      rw [hv]
      refine (Completion.inner_coe v a).trans ((hT.isSymmetric v (g t)).symm.trans ?_)
      rw [hv', real_inner_smul_left]
      exact congrArg _ (Completion.inner_coe v (g t)).symm
    rw [inner_sub_right, h4]
    exact h3
  refine ⟨g', h0, h1, fun w => ?_⟩
  refine (Completion.inner_coe w g').symm.trans ((congrArg _ h2).trans ?_)
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
  exact congrArg _ ((Completion.inner_coe w a).trans (hT.isSymmetric w (g t)).symm)

/-- **The scalar product with a solution of the adjoint equation** changes at the rate given by the
linearised flow, with the term which makes the circles stable. -/
theorem IsCoulombFlow.hasDerivAt_inner_adjoint {ε : P}
    {v w : ℝ → FrameFields e.isFrame SpinorPair} {t : ℝ}
    (hB : ∀ x, (hT.inclusion ^ 2) (linearTerm J (N 0 ε) (hT.embed 2 (v t)) x) =
      B t ((hT.inclusion ^ 2) x))
    (hw : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(w t))
    {j w' D : FrameFields e.isFrame SpinorPair} (hj : J (hT.embed 2 (v t)) = hT.embed 2 j)
    (hw' : ∀ y, HasDerivAt (fun r => w r y) (w' y) t)
    (hD : fderiv ℝ (N 0 ε) (hT.embed 2 (v t)) (hT.embed 2 (w t)) =
      hT.embed 2 (D + freeOperator hn (w t))) :
    HasDerivAt (fun r => ⟪w r, g r⟫)
      (⟪w' + D, g t⟫ + ⟪hT.embed 2 j, hT.embed 2 (w t)⟫ * ⟪j, g t⟫) t := by
  obtain ⟨g', -, hg1, hg2⟩ := h.exists_hasDerivAt_adjoint hu hu0 hg hgB t
  have h1 (x : FrameFields e.isFrame SpinorPair) : (hT.inclusion ^ 2) (hT.embed 2 x) = x :=
    hT.inclusion_pow_embed 0 2 x
  have h2 := hB (hT.embed 2 (w t))
  rw [h1, linearTerm, add_apply, hD, map_add, h1, ContinuousLinearMap.smulRight_apply, hj,
    map_smul, h1, innerSL_apply_apply] at h2
  have h3 := ((isJetScale_freeOperator hu hu0 hn hT).hasDerivAt_embed hw hw' 0).inner ℝ hg1
  have h4 (x y : FrameFields e.isFrame SpinorPair) :
      ⟪hT.embed 0 x, (y : Completion (FrameFields e.isFrame SpinorPair))⟫ = ⟪x, y⟫ :=
    Completion.inner_coe x y
  simp only [h4] at h3
  refine h3.congr_deriv ?_
  rw [hg2, ← h2, inner_add_left, real_inner_smul_left]
  have h5 := Completion.inner_coe (𝕜 := ℝ) (D + freeOperator hn (w t)) (g t)
  have h6 := Completion.inner_coe (𝕜 := ℝ) j (g t)
  rw [h5, h6, inner_add_left, inner_add_left]
  ring

omit hu hu0 h hg hgB [T2Space Y] in
/-- Scalar products with the section of a triple. -/
theorem inner_eq_integral_add {a : Extended Y} {v w : FrameFields e.isFrame SpinorPair}
    (hv : ⇑v = extendedSection a) : ⟪v, w⟫ =
      ∫ y, a.1 y * (extendedSection.symm ⇑w).1 y ∂frameVolume e.toFun +
        fieldInner e.toFun a.2 (extendedSection.symm ⇑w).2 := by
  have ha := isSmoothExtended_symm v.contMDiff
  have hw := isSmoothExtended_symm w.contMDiff
  rw [hv, LinearEquiv.symm_apply_apply] at ha
  refine Eq.trans ?_ (integral_add (integrable_frameVolume e.isFrame
    (ha.1.continuous.mul hw.1.continuous)) (integrable_frameVolume e.isFrame
      (continuous_fieldInner ha.2 hw.2)))
  rw [FrameFields.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hv]
  rw [← inner_extendedSection, LinearEquiv.apply_symm_apply]

variable [ConnectedSpace Y] {ε : P} (hq : IsTame e.isFrame u (q ε)) {γ : ℝ → BlownUp Y}
  (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e.toFun (γ t))
  (hflow : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient e.isFrame u (q ε) (γ t))
  {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
  (hB : ∀ t x, (hT.inclusion ^ 2) (linearTerm J (N 0 ε) (hT.embed 2 (v t)) x) =
    B t ((hT.inclusion ^ 2) x))

include hq hγ hc hflow hv hB

/-- **The scalar product with a solution of the adjoint equation** for the sections of a variation
and a function. -/
theorem IsCoulombFlow.hasDerivAt_inner_turnedVariation {V : ℝ → Tangent Y}
    (hV : IsTangentAlong e.toFun γ V) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {w : ℝ → FrameFields e.isFrame SpinorPair}
    (hw : ∀ t, ⇑(w t) = extendedSection (f, turnedVariation e.isFrame u (γ t) (θ t) (V t))) (t : ℝ)
    (h1 : (1 - s) * ((V t).2.1 - (hessian e.isFrame u (q ε) (γ t) (V t)).2.1) = 0)
    (h2 : (1 - s) * ((γ t).radius - (blownGradient e.isFrame u (q ε) (γ t)).2.1) = 0)
    {j : FrameFields e.isFrame SpinorPair} (hj : J (hT.embed 2 (v t)) = hT.embed 2 j) :
    HasDerivAt (fun r => ⟪w r, g r⟫)
      (∫ y, (orbitAdjoint e.isFrame u 0 (turnedVariation e.isFrame u (γ t) (θ t) (V t)) y +
          ∫ z, f z ∂frameVolume e.toFun) * (extendedSection.symm ⇑(g t)).1 y ∂frameVolume e.toFun +
        fieldInner e.toFun (turnedVariation e.isFrame u (γ t) (θ t)
          (linearisedFlow e.isFrame u (q ε) γ V t) +
            orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 f)
          (extendedSection.symm ⇑(g t)).2 +
        ⟪hT.embed 2 j, hT.embed 2 (w t)⟫ * ⟪j, g t⟫) t := by
  have hws : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(w t) := by
    rw [funext hw]
    exact isSmoothFamily_extendedSection_iff.2 ⟨hf.comp contMDiff_snd,
      isSmoothFamily_turnedVariation hu hu0 hγ hV.1 hv.contMDiff⟩
  obtain ⟨w', D, hw', hD, hD'⟩ := h.exists_fderiv_turnedVariation hu hu0 hγ hc hV hq hflow hv
    (f := fun _ => f) (hf.comp contMDiff_snd) hw t rfl rfl
  refine (h.hasDerivAt_inner_adjoint hu hu0 hg hgB (hB t) hws hj hw' (hD 0)).congr_deriv
    (congrArg (· + _) ?_)
  rw [inner_eq_integral_add hD', smul_add, smul_smul, smul_smul, h1, h2, zero_smul, zero_smul,
    add_zero]
  have h3 : turnField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I)) (0, 0) = 0 :=
    Prod.ext rfl (funext fun y => zero_mul _)
  simp only [h3, add_zero, deriv_const, zero_add]

variable (hs : ∀ t, (1 - s) *
    ((γ t).radius - (blownGradient e.isFrame u (q ε) (γ t)).2.1) = 0)

include hs

/-- **The scalar product with a solution of the adjoint equation** for the sections of a gauge
direction. -/
theorem IsCoulombFlow.hasDerivAt_inner_orbitDirection {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {w : ℝ → FrameFields e.isFrame SpinorPair}
    (hw : ∀ t, ⇑(w t) = extendedSection
      (0, orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 f)) (t : ℝ)
    {j : FrameFields e.isFrame SpinorPair} (hj : J (hT.embed 2 (v t)) = hT.embed 2 j) :
    HasDerivAt (fun r => ⟪w r, g r⟫)
      (fieldInner e.toFun (orbitDirection e.isFrame u 0 (extendedSection.symm ⇑(g t)).1)
          (orbitDirection e.isFrame u 0 f) +
        ⟪hT.embed 2 j, hT.embed 2 (w t)⟫ * ⟪j, g t⟫) t := by
  have h1 (t : ℝ) : orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 f =
      turnedVariation e.isFrame u (γ t) (θ t) (gaugeDirection e.isFrame u (γ t) f) := by
    rw [turnedVariation_gaugeDirection e.isFrame hu0, hv.coe_eq, LinearEquiv.symm_apply_apply]
  have hV := isTangentAlong_gaugeDirection (he := e.isFrame) hn hγ hf
  have hH := hessian_gaugeDirection hu hu0 hq (hc t).1 hf
  have h2 := h.hasDerivAt_inner_turnedVariation hu hu0 hg hgB hq hγ hc hflow hv hB hV (f := 0)
    contMDiff_const (w := w) (fun t => by rw [hw, h1]) t ?_ (hs t) hj
  · refine h2.congr_deriv (congrArg (· + _) ?_)
    have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
    have h3 : turnedVariation e.isFrame u (γ t) (θ t) (linearisedFlow e.isFrame u (q ε) γ
        (fun t => gaugeDirection e.isFrame u (γ t) f) t) +
          orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 0 = 0 := by
      rw [linearisedFlow_gaugeDirection hu hu0 hq hγ hflow hf]
      refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
      · have h4 : frameDeriv e.toFun k (0 : Y → ℝ) y = 0 :=
          Manifold.FrameHodge.frameDeriv_constant (0 : ℝ) k y
        simp [turnedVariation, turnField, pushTangent, orbitDirection, h4]
      · simp [turnedVariation, turnField, pushTangent, orbitDirection, SeibergWitten.spinorSMul]
    have h4 (y : Y) : orbitAdjoint e.isFrame u 0 (turnedVariation e.isFrame u (γ t) (θ t)
        (gaugeDirection e.isFrame u (γ t) f)) y =
          orbitAdjoint e.isFrame u 0 (orbitDirection e.isFrame u 0 f) y := by
      rw [← h1]
      simp [orbitAdjoint, orbitDirection, SeibergWitten.spinorSMul]
    rw [h3, fieldInner_orbitDirection hn h0 (isSmoothField_orbitDirection hf hn h0)
      (isSmoothExtended_symm (g t).contMDiff).1]
    simp only [h4, Pi.zero_apply, integral_zero, add_zero, mul_comm]
    simp [fieldInner]
  · rw [hH]
    simp [gaugeDirection]

variable {x' : Completion (FrameFields e.isFrame SpinorPair)}
  (hx' : Tendsto (fun t => hT.embed 2 (v t)) atTop (𝓝 x'))
  (hg' : Tendsto (fun t => (g t : Completion (FrameFields e.isFrame SpinorPair))) atTop (𝓝 0))

include hx' hg'

/-- **Solutions of the adjoint equation are orthogonal to the circles.** -/
theorem IsCoulombFlow.inner_phase_eq_zero {t : ℝ} {j : FrameFields e.isFrame SpinorPair}
    (hj : J (hT.embed 2 (v t)) = hT.embed 2 j) : ⟪j, g t⟫ = 0 := by
  choose k hk hJ using fun t => h.exists_phase (v t)
  have h1 (t : ℝ) : HasDerivAt (fun r => ⟪k r, g r⟫) (‖hT.embed 2 (k t)‖ ^ 2 * ⟪k t, g t⟫) t := by
    refine (h.hasDerivAt_inner_orbitDirection hu hu0 hg hgB hq hγ hc hflow hv hB hs (f := 1)
      contMDiff_const hk t (hJ t 2)).congr_deriv ?_
    have h2 : fieldInner e.toFun (orbitDirection e.isFrame u 0 (extendedSection.symm ⇑(g t)).1)
        (orbitDirection e.isFrame u 0 1) = 0 := by
      rw [orbitDirection_one]
      simp [fieldInner, SeibergWitten.spinorSMul]
    rw [h2, zero_add, real_inner_self_eq_norm_sq]
  have h2 : Tendsto (fun t => ⟪k t, g t⟫) atTop (𝓝 0) := by
    have h3 := Filter.Tendsto.inner (𝕜 := ℝ)
      ((((hT.inclusion ^ 2).continuous.comp J.continuous).tendsto x').comp hx') hg'
    rw [inner_zero_right] at h3
    refine h3.congr fun t => ?_
    simp only [Function.comp_apply, hJ t 2]
    exact (congrArg (fun x => ⟪x, (g t : Completion (FrameFields e.isFrame SpinorPair))⟫)
      (hT.inclusion_pow_embed 0 2 (k t))).trans (Completion.inner_coe _ _)
  have h3 := eq_zero_of_hasDerivAt_mul h1 (fun t => sq_nonneg _) h2 t
  rwa [hT.embed_injective 2 ((hJ t 2).symm.trans hj)] at h3

/-- The mean of a function with the first component of a solution of the adjoint equation. -/
theorem IsCoulombFlow.hasDerivAt_integral_adjoint {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (t : ℝ) : HasDerivAt
      (fun r => ∫ y, f y * (extendedSection.symm ⇑(g r)).1 y ∂frameVolume e.toFun)
      ((∫ y, f y ∂frameVolume e.toFun) *
          (∫ y, (extendedSection.symm ⇑(g t)).1 y ∂frameVolume e.toFun) +
        fieldInner e.toFun (orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 f)
          (extendedSection.symm ⇑(g t)).2) t := by
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hV : IsTangentAlong e.toFun γ fun _ => 0 :=
    ⟨⟨isSmoothFamily_const h0, contDiff_const⟩, fun t => ⟨h0, by simp⟩⟩
  have hH : hessian e.isFrame u (q ε) (γ t) 0 = 0 := by
    simpa using hessian_smul (he := e.isFrame) (u := u) (q := q ε) (γ t) 0 0
  have hL : linearisedFlow e.isFrame u (q ε) γ (fun _ => 0) t = 0 := by
    rw [linearisedFlow, hH, add_zero]
    exact Prod.ext (funext fun y => funext fun k => deriv_const _ _)
      (Prod.ext (deriv_const _ _) (funext fun y => deriv_const _ _))
  have h1 (t : ℝ) : turnedVariation e.isFrame u (γ t) (θ t) 0 = 0 := by
    refine Prod.ext rfl (funext fun y => ?_)
    simp [turnedVariation, turnField, pushTangent, SeibergWitten.spinorSMul]
  set w : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame (extendedSection (f, 0)) (contMDiff_extendedSection ⟨hf, h0⟩)
  obtain ⟨j, -, hj⟩ := h.exists_phase (v t)
  have h2 := h.hasDerivAt_inner_turnedVariation hu hu0 hg hgB hq hγ hc hflow hv hB hV hf
    (w := fun _ => w) (fun t => by rw [h1]; rfl) t (by simp [hH]) (hs t) (hj 2)
  rw [h.inner_phase_eq_zero hu hu0 hg hgB hq hγ hc hflow hv hB hs hx' hg' (hj 2), mul_zero,
    add_zero, hL, h1, zero_add] at h2
  have h3 (k : Field Y) : fieldInner e.toFun 0 k = 0 := by simp [fieldInner]
  refine (h2.congr_deriv (congrArg (· + _) ?_)).congr_of_eventuallyEq (.of_forall fun r => ?_)
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => congrArg (· * _) ?_)
    have h4 (i : Fin 3) : frameDeriv e.toFun i (fun _ : Y => (0 : ℝ)) y = 0 :=
      Manifold.FrameHodge.frameDeriv_constant (0 : ℝ) i y
    simp [orbitAdjoint, h4]
  · exact (inner_eq_integral_add (w := g r) (v := w) rfl).trans
      ((congrArg (_ + ·) (h3 _)).trans (add_zero _)) |>.symm

variable
  (hg'' : Tendsto (fun t => (g t : Completion (FrameFields e.isFrame SpinorPair))) atBot (𝓝 0))

include hg''

/-- **The first component of a solution of the adjoint equation is zero.** -/
theorem IsCoulombFlow.adjoint_fst_eq_zero (t : ℝ) : (extendedSection.symm ⇑(g t)).1 = 0 := by
  set F : ℝ → Y → ℝ := fun t => (extendedSection.symm ⇑(g t)).1
  have hF : FarTopology.InstantonClosed.IsSmoothFamily F :=
    (isSmoothFamily_extendedSection_iff (w := fun t => extendedSection.symm ⇑(g t))).1
      (by simpa only [LinearEquiv.apply_symm_apply] using hg) |>.1
  have hF' := contMDiff_timeDeriv hF
  have hF'' := contMDiff_timeDeriv hF'
  -- the square of the norm tends to zero
  have h1 (t : ℝ) : ∫ y, F t y ^ 2 ∂frameVolume e.toFun ≤
      ‖(g t : Completion (FrameFields e.isFrame SpinorPair))‖ ^ 2 := by
    rw [Completion.norm_coe, ← real_inner_self_eq_norm_sq,
      inner_eq_integral_add (extendedSection.apply_symm_apply ⇑(g t)).symm]
    simp only [← sq]
    exact le_add_of_nonneg_right (fieldInner_self_nonneg _ _)
  have h2 {l : Filter ℝ} (hl : Tendsto (fun t => (g t : Completion (FrameFields e.isFrame
      SpinorPair))) l (𝓝 0)) : Tendsto (fun t => ∫ y, F t y ^ 2 ∂frameVolume e.toFun) l (𝓝 0) := by
    refine squeeze_zero (fun t => integral_nonneg fun y => sq_nonneg _) h1 ?_
    simpa using hl.norm.pow 2
  -- the mean is zero
  have h3 (t : ℝ) : ∫ y, F t y ∂frameVolume e.toFun = 0 := by
    set w : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (1, 0))
      (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, contMDiff_const⟩)
    have h4 (t : ℝ) : ∫ y, (1 : Y → ℝ) y * F t y ∂frameVolume e.toFun =
        ⟪(w : Completion (FrameFields e.isFrame SpinorPair)), g t⟫ := by
      refine Eq.symm ((Completion.inner_coe w (g t)).trans ((inner_eq_integral_add (w := g t)
        (v := w) rfl).trans ?_))
      simp [fieldInner, F]
    have h5 := eq_zero_of_hasDerivAt_mul (f := fun t => ∫ y, (1 : Y → ℝ) y * F t y
      ∂frameVolume e.toFun) (K := fun _ => ∫ y, (1 : Y → ℝ) y ∂frameVolume e.toFun) (fun t => ?_)
      (fun _ => integral_nonneg fun _ => zero_le_one) ?_ t
    · simpa only [Pi.one_apply, one_mul] using h5
    · refine (h.hasDerivAt_integral_adjoint hu hu0 hg hgB hq hγ hc hflow hv hB hs hx' hg' (f := 1)
        contMDiff_const t).congr_deriv ?_
      obtain ⟨j, hj, hj'⟩ := h.exists_phase (v t)
      have h6 := h.inner_phase_eq_zero hu hu0 hg hgB hq hγ hc hflow hv hB hs hx' hg' (hj' 2)
      rw [inner_eq_integral_add hj] at h6
      simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add] at h6
      simp only [h6, add_zero, Pi.one_apply, one_mul, F]
    · simp only [h4]
      simpa using Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds
        (x := (w : Completion (FrameFields e.isFrame SpinorPair)))) hg'
  have h4 {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (t : ℝ) :
      ∫ y, f y * deriv (fun r => F r y) t ∂frameVolume e.toFun =
        fieldInner e.toFun (orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 f)
          (extendedSection.symm ⇑(g t)).2 := by
    have h5 := FarTopology.InstantonClosed.hasDerivAt_integral_family e
      (f := fun r y => f y * F r y) (f' := fun r y => f y * deriv (fun r => F r y) r)
      (fun t => hf.continuous.mul (contMDiff_slice hF t).continuous)
      ((hf.continuous.comp continuous_snd).mul hF'.continuous)
      (fun t y => (hasDerivAt_timePartial hF t y).const_mul (f y)) t
    have h6 := h5.unique (h.hasDerivAt_integral_adjoint hu hu0 hg hgB hq hγ hc hflow hv hB hs hx'
      hg' hf t)
    rw [h6, h3, mul_zero, zero_add]
  have h5 := eq_zero_of_integral_mul_nonneg hF (hasDerivAt_timePartial hF)
    (hasDerivAt_timePartial hF') (fun t => ?_) (h2 hg'') (h2 hg')
  · exact congrFun h5 t
  · have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F t) := contMDiff_slice hF t
    choose w hw using fun r => show ∃ w : FrameFields e.isFrame SpinorPair, ⇑w = extendedSection
        (0, orbitDirection e.isFrame u (extendedSection.symm ⇑(v r)).2 (F t)) from
      ⟨.mk e.isFrame _ (contMDiff_extendedSection ⟨contMDiff_const, isSmoothField_orbitDirection hf
        hn (isSmoothExtended_symm (v r).contMDiff).2⟩), rfl⟩
    obtain ⟨j, -, hj⟩ := h.exists_phase (v t)
    have h6 := h.hasDerivAt_inner_orbitDirection hu hu0 hg hgB hq hγ hc hflow hv hB hs hf hw t
      (hj 2)
    rw [h.inner_phase_eq_zero hu hu0 hg hgB hq hγ hc hflow hv hB hs hx' hg' (hj 2), mul_zero,
      add_zero] at h6
    have h7 := FarTopology.InstantonClosed.hasDerivAt_integral_family e
      (f := fun r y => F t y * deriv (fun r => F r y) r)
      (f' := fun r y => F t y * deriv (fun r => deriv (fun r => F r y) r) r)
      (fun r => hf.continuous.mul (contMDiff_slice hF' r).continuous)
      ((hf.continuous.comp continuous_snd).mul hF''.continuous)
      (fun r y => (hasDerivAt_timePartial hF' r y).const_mul (F t y)) t
    refine (fieldInner_self_nonneg _ _).trans_eq (h6.unique (h7.congr_of_eventuallyEq
      (.of_forall fun r => ?_)))
    beta_reduce
    rw [h4 hf, inner_eq_integral_add (hw r)]
    simp

end MonopoleFloer
