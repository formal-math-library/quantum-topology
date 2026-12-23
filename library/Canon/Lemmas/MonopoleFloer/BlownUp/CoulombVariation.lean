/-
The linearised flow on the blow-up in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombDerivative
import Canon.Lemmas.MonopoleFloer.BlownUp.PairPoint
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Variations in Coulomb gauge

A variation of the points of a trajectory on the blow-up gives a variation of the triples which
record them in Coulomb gauge.

## Main definition

* `MonopoleFloer.turnedVariation he u c θ V`: the variation of the pair of the point `c` turned by
  `exp (i θ)`.

## Main results

* `MonopoleFloer.timeDeriv_turnedVariation`: the linearised flow in Coulomb gauge is that on the
  blow-up.
* `MonopoleFloer.IsCoulombFlow.exists_fderiv_turnedVariation`: the same for the semilinear flow in a
  Hilbert space.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- The velocity of a path of spinors turned by a path of numbers of modulus one. -/
theorem hasDerivAt_spinorSMul_exp {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {θ : ℝ → ℝ}
    {ψ : ℝ → ℍ[ℝ]} {θ' : ℝ} {ψ' : ℍ[ℝ]} {t : ℝ} (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun r => spinorSMul n (Complex.exp (θ r * Complex.I)) (ψ r))
      (spinorSMul n (Complex.exp (θ t * Complex.I)) ψ' +
        θ' • spinorSMul n Complex.I (spinorSMul n (Complex.exp (θ t * Complex.I)) (ψ t))) t := by
  have h1 : spinorSMul n Complex.I (spinorSMul n Complex.I (ψ t)) = -ψ t := by
    rw [SeibergWitten.spinorSMul_spinorSMul hn, Complex.I_mul_I]
    simp [spinorSMul]
  have h2 := (hθ.cos.smul hψ).add (hθ.sin.smul (hasDerivAt_spinorSMul n Complex.I hψ))
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun r => spinorSMul_exp n (θ r) (ψ r))
  rw [spinorSMul_exp, spinorSMul_exp, SeibergWitten.spinorSMul_add, SeibergWitten.spinorSMul_smul,
    SeibergWitten.spinorSMul_smul, h1]
  module

/-- The velocity of the sections of a path of triples. -/
theorem hasDerivAt_extendedSection {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {f : ℝ → Y → ℝ} {f' : Y → ℝ} {z : ℝ → Field Y}
    (hz : IsSmoothFamily z) {t : ℝ} {y : Y} (hf : HasDerivAt (fun r => f r y) (f' y) t) :
    HasDerivAt (fun r => extendedSection (f r, z r) y)
      (extendedSection (f', timeDeriv 1 z t) y) t :=
  extendedValue.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hf.prodMk ((hasDerivAt_timeDeriv hz t y).1.prodMk (hasDerivAt_timeDeriv hz t y).2))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The variation of the pair of the point `c`, turned by `exp (i θ)`, which belongs to the
variation `V` of the point. -/
def turnedVariation {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (c : BlownUp Y) (θ : Y → ℝ) (V : Tangent Y) : Field Y :=
  turnField he u (fun y => Complex.exp (θ y * Complex.I))
    (pushTangent ⟨c.form, 1 + c.radius, c.spinor⟩ V)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {s : ℝ} (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ))
  (hc : ∀ t, IsConfiguration e.toFun (γ t)) {θ : ℝ → Y → ℝ} {V : ℝ → Tangent Y}
  (hV : IsTangentAlong e.toFun γ V)

include hu hu0 hγ hc hV

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] hc hV in
/-- The turned variations form a smooth path. -/
theorem isSmoothFamily_turnedVariation (hV : IsSmoothTangentPath V)
    (hθ : FarTopology.InstantonClosed.IsSmoothFamily θ) :
    IsSmoothFamily fun t => turnedVariation e.isFrame u (γ t) (θ t) (V t) := by
  have h1 : IsSmoothTangentPath (coordinates fun t =>
      (⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩ : BlownUp Y)) :=
    ⟨hγ.1, contDiff_const.add hγ.2⟩
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Y => Complex.exp (θ p.1 p.2 * Complex.I) :=
    ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)).comp_contMDiff hθ
  exact ⟨hV.1.1, (isSmoothFamily_gaugeField e.isFrame hu hu0 (isSmoothFamily_pushTangent h1 hV) h2
    fun t y => Complex.norm_exp_ofReal_mul_I _).2⟩

/-- **The linearised flow in Coulomb gauge** is that on the blow-up. -/
theorem timeDeriv_turnedVariation {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)
    (hflow : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient e.isFrame u q (γ t))
    (hθ : FarTopology.InstantonClosed.IsSmoothFamily θ) (f : Y → ℝ) (t : ℝ) {c : BlownUp Y}
    (hct : c = (γ t).gauge e.isFrame u fun y => Complex.exp (θ t y * Complex.I))
    {X H : Tangent Y} (hX : X = blownGradient e.isFrame u q (γ t))
    (hH : H = hessian e.isFrame u q (γ t) (V t)) :
    timeDeriv 1 (fun t => turnedVariation e.isFrame u (γ t) (θ t) (V t)) t +
        (coulombDerivative e.isFrame u s q (fun y => -deriv (fun r => θ r y) t, c.toPair)
          (f, turnedVariation e.isFrame u (γ t) (θ t) (V t))).2 =
      turnedVariation e.isFrame u (γ t) (θ t) (linearisedFlow e.isFrame u q γ V t) +
        turnField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I)) (0, (1 - s) •
          (((V t).2.1 - H.2.1) • (γ t).spinor + ((γ t).radius - X.2.1) • (V t).2.2)) +
        orbitDirection e.isFrame u c.toPair f := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hn1 (y : Y) := SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)
  set g : Y → ℂ := fun y => Complex.exp (θ t y * Complex.I) with hgd
  have hg : g ∈ gaugeGroup Y := by
    have h := exp_mem_gaugeGroup (FarTopology.InstantonClosed.contMDiff_slice hθ t) 1
    simpa only [one_mul] using h
  have hcc : IsConfiguration e.toFun c := hct ▸ (hc t).gauge hn hg hu0
  have h0 : 0 < 1 + c.radius := add_pos_of_pos_of_nonneg zero_lt_one hcc.2.1
  have hcp : IsConfiguration e.toFun ⟨c.form, 1 + c.radius, c.spinor⟩ := ⟨hcc.1, h0.le, hcc.2.2⟩
  have h1 : blowUp e.toFun c.toPair = ⟨c.form, 1 + c.radius, c.spinor⟩ := blowUp_blowDown hcp h0.ne'
  have h2 : turnedVariation e.isFrame u (γ t) (θ t) (V t) =
      pushTangent ⟨c.form, 1 + c.radius, c.spinor⟩ (turnTangent e.isFrame u g (V t)) := by
    rw [hct]
    refine Prod.ext rfl (funext fun y => ?_)
    exact (SeibergWitten.spinorSMul_add _ _ _ _).trans (congrArg₂ (· + ·)
      (SeibergWitten.spinorSMul_smul _ _ _ _) (SeibergWitten.spinorSMul_smul _ _ _ _))
  have h3 : IsTangent e.toFun c (turnTangent e.isFrame u g (V t)) := by
    rw [hct]
    exact (hV.gauge hn hg hu0).2 t
  have h4 : liftTangent e.toFun (blowUp e.toFun c.toPair)
      (turnedVariation e.isFrame u (γ t) (θ t) (V t)) = turnTangent e.isFrame u g (V t) := by
    rw [h1, h2, liftTangent_pushTangent e.isFrame hcp h0.ne' h3.1.2.continuous h3.2]
  have h5 : blownGradient e.isFrame u q c = turnTangent e.isFrame u g X := by
    rw [hct, hX, blownGradient_gauge hu hu0 hq hg (hc t).1]
  have h6 : hessian e.isFrame u q c (turnTangent e.isFrame u g (V t)) =
      turnTangent e.isFrame u g H := by
    rw [hct, hH, hessian_gauge hu hu0 hq hg (hc t).1 (hV.2 t).1]
  simp only [coulombDerivative, pairPoint_toPair hcc, h4, h5, h6]
  have h7 (y : Y) := hγ.hasDerivAt t y
  have h8 (y : Y) := hV.1.hasDerivAt t y
  rw [hflow, ← hX] at h7
  rw [timeDeriv_one]
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · refine (congrArg (· + _) (h8 y).1.deriv).trans ?_
    simp only [turnedVariation, turnField, pushTangent, turnTangent, Prod.fst_add, Pi.add_apply,
      linearisedFlow, ← hH, Pi.zero_apply]
    abel
  · have h9 := hasDerivAt_spinorSMul_exp (hn1 y)
      (FarTopology.InstantonClosed.hasDerivAt_timePartial hθ t y)
      (((h8 y).2.1.smul (h7 y).2.2).add (((h7 y).2.1.const_add 1).smul (h8 y).2.2))
    have h10 : c.spinor y = spinorSMul (direction e.isFrame u y) (g y) ((γ t).spinor y) := by
      rw [hct]
      rfl
    have h11 : c.radius = (γ t).radius := by
      rw [hct]
      rfl
    have h12 : FarTopology.InstantonClosed.timePartial θ t y = deriv (fun r => θ r y) t := rfl
    refine (congrArg (· + _) h9.deriv).trans ?_
    simp only [turnedVariation, turnField, pushTangent, turnTangent, Prod.snd_add, Prod.fst_add,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply', linearisedFlow, ← hH, h10, h11, h12, hgd,
      coordinates, Prod.snd_neg, Prod.fst_neg, Pi.neg_apply, BlownUp.radius_mk, BlownUp.spinor_mk]
    generalize Complex.exp (θ t y * Complex.I) = z
    simp only [spinorSMul]
    generalize ((z.re : ℍ[ℝ]) - z.im • SeibergWitten.imQ (direction e.isFrame u y)) = k
    generalize ((Complex.I.re : ℍ[ℝ]) - Complex.I.im •
      SeibergWitten.imQ (direction e.isFrame u y)) = j
    simp only [add_mul, neg_mul, smul_mul_assoc]
    module

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N) {ε : P}
  (hq : IsTame e.isFrame u (q ε))
  (hflow : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient e.isFrame u (q ε) (γ t))
  {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)

include h hq hflow hv

/-- **The linearised semilinear flow** on the sections of a variation of a trajectory and a function
of time and point. -/
theorem IsCoulombFlow.exists_fderiv_turnedVariation {f : ℝ → Y → ℝ}
    (hf : FarTopology.InstantonClosed.IsSmoothFamily f)
    {w : ℝ → FrameFields e.isFrame SpinorPair}
    (hw : ∀ t, ⇑(w t) = extendedSection (f t, turnedVariation e.isFrame u (γ t) (θ t) (V t)))
    (t : ℝ) {X H : Tangent Y} (hX : X = blownGradient e.isFrame u (q ε) (γ t))
    (hH : H = hessian e.isFrame u (q ε) (γ t) (V t)) :
    ∃ w' D : FrameFields e.isFrame SpinorPair, (∀ y, HasDerivAt (fun r => w r y) (w' y) t) ∧
      (∀ n, fderiv ℝ (N n ε) (hT.embed (n + 2) (v t)) (hT.embed (n + 2) (w t)) =
        hT.embed (n + 2) (D + freeOperator hn (w t))) ∧
      ⇑(w' + D) = extendedSection (fun y => deriv (fun r => f r y) t +
          (orbitAdjoint e.isFrame u 0 (turnedVariation e.isFrame u (γ t) (θ t) (V t)) y +
            ∫ z, f t z ∂frameVolume e.toFun),
        turnedVariation e.isFrame u (γ t) (θ t) (linearisedFlow e.isFrame u (q ε) γ V t) +
          turnField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I)) (0, (1 - s) •
            (((V t).2.1 - H.2.1) • (γ t).spinor + ((γ t).radius - X.2.1) • (V t).2.2)) +
          orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 (f t)) := by
  set c := (γ t).gauge e.isFrame u fun y => Complex.exp (θ t y * Complex.I)
  have hx : extendedSection.symm ⇑(v t) = (fun y => -deriv (fun r => θ r y) t, c.toPair) := by
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
  have hx0 : (extendedSection.symm ⇑(v t)).2.2 ≠ 0 := by
    have hg := exp_mem_gaugeGroup (FarTopology.InstantonClosed.contMDiff_slice hv.contMDiff t) 1
    simp only [one_mul] at hg
    have hcc := (hc t).gauge (contMDiff_direction e.isFrame u hu hu0) hg hu0
    rw [hx]
    exact smul_ne_zero (add_pos_of_pos_of_nonneg zero_lt_one hcc.2.1 : 0 < 1 + c.radius).ne'
        (spinor_ne_zero hcc)
  have hz := isSmoothFamily_turnedVariation (e := e) hu hu0 hγ hV.1 hv.contMDiff
  have hws : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(w t) := by
    rw [funext hw]
    exact isSmoothFamily_extendedSection_iff.2 ⟨hf, hz⟩
  obtain ⟨D, hD, hN⟩ := h.exists_fderiv hu hu0 hx0 ε hq (w t)
  have hd := FarTopology.InstantonClosed.hasDerivAt_timePartial hws t
  set w' : FrameFields e.isFrame SpinorPair := .mk e.isFrame _
    (FarTopology.InstantonClosed.contMDiff_slice
      (FarTopology.InstantonClosed.contMDiff_timeDeriv hws) t)
  have hw' : ⇑w' = extendedSection (fun y => deriv (fun r => f r y) t,
      timeDeriv 1 (fun t => turnedVariation e.isFrame u (γ t) (θ t) (V t)) t) := funext fun y => by
    refine (hd y).unique ?_
    simp only [hw]
    exact hasDerivAt_extendedSection hz (FarTopology.InstantonClosed.hasDerivAt_timePartial hf t y)
  refine ⟨w', D, hd, hN, ?_⟩
  rw [FrameFields.coe_add, hw', hD, ← map_add, hw, LinearEquiv.symm_apply_apply, hx]
  exact congrArg extendedSection (Prod.ext rfl (timeDeriv_turnedVariation hu hu0 hγ hc hV hq
    hflow hv.contMDiff (f t) t rfl hX hH))

end MonopoleFloer
