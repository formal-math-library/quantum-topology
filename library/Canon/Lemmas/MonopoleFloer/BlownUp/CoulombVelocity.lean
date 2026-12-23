/-
The velocity of a trajectory on the blow-up in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPoint
import Canon.Lemmas.MonopoleFloer.BlownUp.PairPoint
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TurnPath

/-!
# The flow in Coulomb gauge

A path on the blow-up is recorded by triples `(ξ, a, (1 + r) φ)` after gauge transformations
`exp (i θ)`, with `ξ = - θ'`.  If it follows the gradient, and if `θ` has mean zero and
`θ'' = - div (a - 2 dθ) / 2`, then the triples follow the vector field in Coulomb gauge.

## Main results

* `MonopoleFloer.timeDeriv_gaugeField_exp`: gauge transformations that depend on the time.
* `MonopoleFloer.IsCoulombPath.hasDerivAt_of_velocity`: the velocity of the triples of any path.
* `MonopoleFloer.IsCoulombPath.hasDerivAt_of_integral_deriv`,
  `MonopoleFloer.IsCoulombPath.hasDerivAt`: the velocity of the triples of a path which follows the
  gradient.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsFlowLine)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The pairs of a smooth path of points are a smooth path. -/
theorem isSmoothFamily_toPair {γ : ℝ → BlownUp Y} (h : IsSmoothTangentPath (coordinates γ)) :
    IsSmoothFamily fun t => (γ t).toPair :=
  ⟨h.1.1, (contMDiff_const.add (h.2.contMDiff.comp contMDiff_fst)).smul h.1.2⟩

/-- The velocity of the pairs of a smooth path of points. -/
theorem timeDeriv_toPair {γ : ℝ → BlownUp Y} (h : IsSmoothTangentPath (coordinates γ)) (t : ℝ)
    {v : Tangent Y} (hv : tangentTimeDeriv (coordinates γ) t = v) :
    timeDeriv 1 (fun t => (γ t).toPair) t =
      (v.1, v.2.1 • (γ t).spinor + (1 + (γ t).radius) • v.2.2) := by
  subst hv
  rw [timeDeriv_one]
  refine Prod.ext (funext fun y => deriv_pi fun k =>
    (contDiff_pi.1 (contDiff_of_isSmoothFamily h.1 y).1 k).differentiable (by simp) t)
    (funext fun y => ?_)
  have h1 : HasDerivAt (fun s => (γ s).radius) (deriv (fun s => (γ s).radius) t) t :=
    (h.2.differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt (fun s => (γ s).spinor y) (deriv (fun s => (γ s).spinor y) t) t :=
    ((contDiff_of_isSmoothFamily h.1 y).2.differentiable (by simp) t).hasDerivAt
  exact ((h1.const_add 1).smul h2).deriv.trans (add_comm _ _)

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The velocity of a path of pairs after gauge transformations which depend on the time. -/
theorem timeDeriv_gaugeField_exp (hu0 : ∀ x, u x ≠ 0) {θ : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    {z : ℝ → Field Y} (hz : IsSmoothFamily z) (t : ℝ) :
    timeDeriv 1 (fun t => gaugeField he u (fun y => Complex.exp (θ t y * Complex.I)) (z t)) t =
      turnField he u (fun y => Complex.exp (θ t y * Complex.I)) (timeDeriv 1 z t) -
        orbitDirection he u (gaugeField he u (fun y => Complex.exp (θ t y * Complex.I)) (z t))
          fun y => -deriv (fun s => θ s y) t := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => 2 * θ p.1 p.2 :=
    contMDiff_const.mul hθ
  have h2 (t : ℝ) : phaseTurn (fun t y => 2 * θ t y) (fun _ => 1) t =
      fun y => Complex.exp (θ t y * Complex.I) := by
    funext y
    rw [phaseTurn, mul_div_cancel_left₀ _ two_ne_zero, mul_one]
  have h3 := gaugeVelocity_turnPath he hu0 (θ := fun t y => 2 * θ t y) h1
    (g := fun _ => 1) ⟨contMDiff_const, fun _ => norm_one⟩ hz t
  rw [gaugeVelocity, h2] at h3
  have h4 (t : ℝ) : turnPath he u (fun t y => 2 * θ t y) (fun _ => 1) z t =
      gaugeField he u (fun y => Complex.exp (θ t y * Complex.I)) (z t) := by rw [turnPath, h2]
  have h5 : (fun y => phaseTime (fun t y => 2 * θ t y) t y / 2) =
      fun y => -deriv (fun s => θ s y) t := by
    funext y
    rw [phaseTime, deriv_const_mul_field]
    ring
  rw [funext h4, h5] at h3
  exact eq_sub_of_add_eq h3

variable {he}

/-- The form of a pair after the gauge transformation `exp (i f)`. -/
theorem gaugeField_exp_fst {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (x : Field Y) :
    (gaugeField he u (fun y => Complex.exp (f y * Complex.I)) x).1 =
      fun y k => x.1 y k - 2 * frameDeriv e k f y := by
  have h := congrArg Prod.fst (gaugeField_exp (he := he) (u := u) hf x 1)
  simpa only [one_mul, orbitPath] using h

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {s : ℝ} {γ : ℝ → BlownUp Y}
  {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}

include hu hu0

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
/-- The triples of a smooth path are a smooth family. -/
theorem isSmoothFamily_coulomb (hγ : IsSmoothTangentPath (coordinates γ))
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) :
    FarTopology.InstantonClosed.IsSmoothFamily fun t =>
      extendedSection (fun y => -deriv (fun s => θ s y) t, ((γ t).gauge e.isFrame u
        fun y => Complex.exp (θ t y * Complex.I)).toPair) := by
  refine isSmoothFamily_extendedSection_iff.2
    ⟨(FarTopology.InstantonClosed.contMDiff_timeDeriv hθ).neg, ?_⟩
  simp only [toPair_gauge]
  exact isSmoothFamily_gaugeField e.isFrame hu hu0 (isSmoothFamily_toPair hγ)
    (G := fun t y => Complex.exp (θ t y * Complex.I)) ((show ContDiff ℝ ∞ fun t : ℝ =>
      Complex.exp (t * Complex.I) from (Complex.ofRealCLM.contDiff.mul
        contDiff_const).cexp).comp_contMDiff hθ) fun t y => Complex.norm_exp_ofReal_mul_I _

include hq

/-- **The velocity in Coulomb gauge** of a path whose velocity differs by `V` from that of a
trajectory, if the mean of the functions is constant. -/
theorem IsCoulombPath.hasDerivAt_of_velocity (hv : IsCoulombPath u γ θ v)
    (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e.toFun (γ t)) {t : ℝ}
    {V : Tangent Y}
    (hf : tangentTimeDeriv (coordinates γ) t = V - blownGradient e.isFrame u q (γ t))
    (hs : s = 1 ∨ ∀ t, (γ t).radius = 0)
    (hθ : ∫ y, deriv (fun s => θ s y) t ∂frameVolume e.toFun = 0)
    (hθ' : ∀ y, iteratedDeriv 2 (fun s => θ s y) t = orbitAdjoint e.isFrame u 0
      (fun y k => (γ t).form y k - 2 * frameDeriv e.toFun k (θ t) y, 0) y) (y : Y) :
    HasDerivAt (fun s => v s y)
      (extendedSection (0, turnField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I))
        (V.1, V.2.1 • (γ t).spinor + (1 + (γ t).radius) • V.2.2)) y -
          extendedSection (coulombField e.isFrame u s q (extendedSection.symm ⇑(v t))) y) t := by
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  have hg (t : ℝ) : (fun y => Complex.exp (θ t y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using
      exp_mem_gaugeGroup (FarTopology.InstantonClosed.contMDiff_slice hv.contMDiff t) 1
  set W : ℝ → Field Y := fun t => ((γ t).gauge e.isFrame u
    fun y => Complex.exp (θ t y * Complex.I)).toPair with hW
  have hWg : W = fun t => gaugeField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I))
      (γ t).toPair := funext fun t => toPair_gauge e.isFrame u _ _
  have hWs : IsSmoothFamily W :=
    (isSmoothFamily_extendedSection_iff.1 (isSmoothFamily_coulomb hu hu0 hγ hv.contMDiff)).2
  have hp : pairPoint e.toFun (W t) = (γ t).gauge e.isFrame u fun y =>
      Complex.exp (θ t y * Complex.I) := pairPoint_toPair ((hc t).gauge hn (hg t) hu0)
  rw [hv.coe_eq t, LinearEquiv.symm_apply_apply]
  set ξ : Y → ℝ := fun y => -deriv (fun s => θ s y) t with hξ
  set X := turnField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I))
    (V.1, V.2.1 • (γ t).spinor + (1 + (γ t).radius) • V.2.2) with hX
  have h1 : timeDeriv 1 W t = X - (coulombField e.isFrame u s q (ξ, W t)).2 := by
    have h6 := timeDeriv_gaugeField_exp e.isFrame hu0 hv.contMDiff (isSmoothFamily_toPair hγ) t
    rw [← hWg, ← congrFun hWg t, timeDeriv_toPair hγ t hf] at h6
    rw [h6, coulombField]
    simp only [hp, blownGradient_gauge hu hu0 hq (hg t) (hc t).1]
    rw [sub_add_eq_sub_sub]
    refine congrArg (· - _) (Prod.ext rfl (funext fun y => ?_))
    have h7 : s * (blownGradient e.isFrame u q (γ t)).2.1 + (1 - s) * (γ t).radius =
        (blownGradient e.isFrame u q (γ t)).2.1 := by
      rcases hs with rfl | hs
      · ring
      · simp [blownGradient, hs t]
    simp only [hX, turnField, turnTangent, BlownUp.gauge, BlownUp.radius_mk, BlownUp.spinor_mk, h7,
      Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, gaugeField,
      SeibergWitten.spinorSMul, add_mul, smul_mul_assoc]
    simp only [sub_mul, smul_sub, sub_smul]
    abel
  have h2 : -iteratedDeriv 2 (fun s => θ s y) t =
      0 - (coulombField e.isFrame u s q (ξ, W t)).1 y := by
    have h6 : ∫ z, ξ z ∂frameVolume e.toFun = 0 := by
      rw [hξ, integral_neg, hθ, neg_zero]
    simp only [coulombField, h6, add_zero, hθ', zero_sub]
    have h7 := congrArg Prod.fst (congrFun hWg t)
    rw [gaugeField_exp_fst (f := θ t)
      (hv.contMDiff.comp (contMDiff_const (c := t).prodMk contMDiff_id))] at h7
    simp only [orbitAdjoint, h7]
    simp [SeibergWitten.spinorSMul, BlownUp.toPair]
  have h3 : HasDerivAt (fun r => -deriv (fun s => θ s y) r)
      (-iteratedDeriv 2 (fun s => θ s y) t) t := by
    have h6 : ContDiff ℝ ∞ fun s => θ s y :=
      (hv.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiff_infty_iff_deriv.1 h6).2.differentiable (by simp) t).hasDerivAt.neg
  have h4 : HasDerivAt (fun s => v s y) (extendedValue (-iteratedDeriv 2 (fun s => θ s y) t,
      (timeDeriv 1 W t).1 y, (timeDeriv 1 W t).2 y)) t := by
    refine ((extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).hasFDerivAt.comp_hasDerivAt t
      (h3.prodMk ((hasDerivAt_timeDeriv hWs t y).1.prodMk
        (hasDerivAt_timeDeriv hWs t y).2))).congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact congrFun (hv.coe_eq s) y
  refine h4.congr_deriv ?_
  set C := coulombField e.isFrame u s q (ξ, W t)
  rw [h2, h1, extendedSection_eq, extendedSection_eq]
  exact map_sub extendedValue (0, X.1 y, X.2 y) (C.1 y, C.2.1 y, C.2.2 y)

/-- **The flow in Coulomb gauge**, if the mean of the functions is constant. -/
theorem IsCoulombPath.hasDerivAt_of_integral_deriv (hv : IsCoulombPath u γ θ v)
    (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e.toFun (γ t)) {t : ℝ}
    (hf : tangentTimeDeriv (coordinates γ) t = -blownGradient e.isFrame u q (γ t))
    (hs : s = 1 ∨ ∀ t, (γ t).radius = 0)
    (hθ : ∫ y, deriv (fun s => θ s y) t ∂frameVolume e.toFun = 0)
    (hθ' : ∀ y, iteratedDeriv 2 (fun s => θ s y) t = orbitAdjoint e.isFrame u 0
      (fun y k => (γ t).form y k - 2 * frameDeriv e.toFun k (θ t) y, 0) y) (y : Y) :
    HasDerivAt (fun s => v s y)
      (-extendedSection (coulombField e.isFrame u s q (extendedSection.symm ⇑(v t))) y) t := by
  refine (hv.hasDerivAt_of_velocity hu hu0 hq hγ hc (V := 0) (by rw [hf, zero_sub]) hs hθ hθ'
    y).congr_deriv ?_
  have h1 : turnField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I))
      ((0 : Tangent Y).1, (0 : Tangent Y).2.1 • (γ t).spinor +
        (1 + (γ t).radius) • (0 : Tangent Y).2.2) = 0 :=
    Prod.ext rfl (funext fun y => by simp [turnField, SeibergWitten.spinorSMul])
  rw [h1]
  exact (congrArg (· - _) (congrFun (map_zero extendedSection) y)).trans (zero_sub _)

/-- **The flow in Coulomb gauge.** -/
theorem IsCoulombPath.hasDerivAt (hv : IsCoulombPath u γ θ v)
    (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e.toFun (γ t)) {t : ℝ}
    (hf : tangentTimeDeriv (coordinates γ) t = -blownGradient e.isFrame u q (γ t))
    (hs : s = 1 ∨ ∀ t, (γ t).radius = 0) (hθ : ∀ t, ∫ y, θ t y ∂frameVolume e.toFun = 0)
    (hθ' : ∀ y, iteratedDeriv 2 (fun s => θ s y) t = orbitAdjoint e.isFrame u 0
      (fun y k => (γ t).form y k - 2 * frameDeriv e.toFun k (θ t) y, 0) y) (y : Y) :
    HasDerivAt (fun s => v s y)
      (-extendedSection (coulombField e.isFrame u s q (extendedSection.symm ⇑(v t))) y) t :=
  hv.hasDerivAt_of_integral_deriv hu hu0 hq hγ hc hf hs
    ((hasDerivAt_integral e.isFrame hv.contMDiff t).unique (by
      simp only [hθ]
      exact hasDerivAt_const t 0)) hθ' y

end MonopoleFloer
