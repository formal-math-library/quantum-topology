/-
Trajectories near a path, from solutions with a time component of the connection.
-/
import Canon.Lemmas.MonopoleFloer.Limits.PairFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TemporalGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Expansion
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.FlowPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Solutions
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# Trajectories near a path

The linearised Seiberg-Witten equations with the terms of degree two are solved by sections: paths
of pairs and time components of the connection. If these are small, they give trajectories near a
given one, by a gauge transformation that depends on the time.

## Main results

* `SeibergWitten.VortexSurface.exists_isFlowOn_isNearWithin`: the gauge transformation.
* `SeibergWitten.VortexSurface.exists_isFlowOn_of_section`: trajectories from sections.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Frame

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The velocity of a variation with the terms of degree two is the gradient, up to gauge. -/
private theorem add_orbitDirection_eq_neg_gradient
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {v r : FrameFields he SpinorPair} (hr : ⇑r = extendedSection (0,
      quadraticTerm he u (extendedSection.symm ⇑v) + q (x + (extendedSection.symm ⇑v).2))) :
    (extendedSection.symm ⇑(freeOperator hn v -
      pairTerm hn isSmoothMap_zero (pairSection he hx) v - r)).2 - gradient he u (fun _ => 0) x +
        orbitDirection he u (x + (extendedSection.symm ⇑v).2) (extendedSection.symm ⇑v).1 =
      -gradient he u q (x + (extendedSection.symm ⇑v).2) := by
  have h1 : freeOperator hn v - pairTerm hn isSmoothMap_zero (pairSection he hx) v =
      -sliceOperator hn isSmoothMap_zero hx v := by
    rw [← LinearMap.sub_apply, freeOperator_sub_pairTerm, LinearMap.neg_apply]
  have h0 (a : FrameFields he SpinorPair) : ⇑(-a) = -⇑a := rfl
  rw [h1, FrameFields.coe_sub, h0, coe_sliceOperator, hr, map_sub, map_neg,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have hδ := (isSmoothExtended_symm v.contMDiff).2
  generalize extendedSection.symm ⇑v = w at *
  obtain ⟨ξ, h⟩ := w
  have h2 : orbitDirection he u (x + h) ξ = orbitDirection he u x ξ +
      (0, fun y => ξ y • spinorSMul (direction he u y) Complex.I (h.2 y)) := by
    refine Prod.ext (by simp [orbitDirection]) (funext fun y => ?_)
    refine (congrArg (ξ y • ·) ?_).trans (smul_add _ _ _)
    simp [spinorSMul, add_mul, sub_eq_add_neg, add_comm]
  rw [h2, gradient_eq_add he u q]
  simp only [pairHessian, quadraticTerm, Prod.snd_sub, Prod.snd_neg]
  have h3 := fieldDerivative_gradient_eq_sub (he := he) (u := u) hx hδ
  simp only at h3
  rw [h3]
  abel

variable (he) (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Trajectories near a path.** The path `v` near `z` solves the flow equation with the small time
component `2 ξ` of the connection. Then it is a gauge transform of a trajectory. -/
theorem exists_isFlowOn_isNearWithin [MeasurableSpace Y] [BorelSpace Y]
    {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : ∀ t, ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x →
      p t (gaugeField he u g x) = turnField he u g (p t x)) {ξ : ℝ → Y → ℝ}
    (hξ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ξ p.1 p.2)
    {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v)
    (h : ∀ t, timeDeriv 1 v t + orbitDirection he u (v t) (ξ t) = -gradient he u (p t) (v t)) :
    ∃ z', IsFlowOn he u p univ z' ∧ (∀ b η, curvatureMean he u b η z' = curvatureMean he u b η v) ∧
      ∀ (z : ℝ → MonopoleFloer.Field Y) (s : ℝ → Y → ℝ), (∀ t y, |ξ t y| ≤ s t y ∧
        ‖(v t).1 y - (z t).1 y‖ ≤ s t y ∧ ‖(v t).2 y - (z t).2 y‖ ≤ s t y) →
          IsNearWithin he u s z' z := by
  obtain ⟨θ, z', hθ, hz', hθξ, rfl⟩ := exists_isFlowOn_of_gaugeVelocity he hu hu0 hp (J := univ)
    (c := fun t y => 2 * ξ t y) (contMDiff_const.mul hξ) hv fun t _ => by
      simpa [gaugeVelocity] using h t
  have hg : (1 : Y → ℂ) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => norm_one⟩
  refine ⟨z', hz', fun b η => ?_, fun z s hs => ⟨fun p => phaseTurn θ 1 p.1 p.2, ?_, fun t q =>
    ⟨(phaseTurn_mem_gaugeGroup hθ hg t).2 q, ?_, (hs t q).2⟩⟩⟩
  · have hn (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
      rw [dotProduct, Fin.sum_univ_three, ← direction_sq_add_sq_add_sq he u (hu0 y)]
      ring
    simp only [curvatureMean, turnPath, LargeField.starCurvature_gaugeField
      (contMDiff_direction he u hu hu0) hn (phaseTurn_mem_gaugeGroup hθ hg _)
        (isSmoothField_slice hz'.1 _)]
  · simp only [phaseTurn, Pi.one_apply, mul_one]
    exact (show ContDiff ℝ ∞ fun t : ℝ => Complex.exp ((t / 2 : ℝ) * Complex.I) from
      ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const 2)).mul
        contDiff_const).cexp).comp_contMDiff hθ
  · have h1 : -deriv (fun s => θ s q) t = 2 * ξ t q := congrFun (congrFun hθξ t) q
    have h2 : HasDerivAt (fun s => phaseTurn θ 1 s q)
        (Complex.exp ((θ t q / 2 : ℝ) * Complex.I) *
          ((deriv (fun s => θ s q) t / 2 : ℝ) * Complex.I)) t := by
      simp only [phaseTurn, Pi.one_apply, mul_one]
      exact ((((IsSmoothFunctionFamily.differentiableAt hθ q t).hasDerivAt.div_const
        2).ofReal_comp).mul_const Complex.I).cexp
    rw [h2.deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, show deriv (fun s => θ s q) t / 2 = -ξ t q by linarith, norm_neg]
    exact (hs t q).1

end Frame

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)

include hu hu0 hz

/-- Sections that solve the linearised equations with the terms of degree two give a solution of the
equations near the path `z`. -/
theorem exists_isFlowOn_of_section {a : ℝ → MonopoleFloer.Field Y} (ha : ∀ t, (a t).2 = 0)
    (hza : ∀ t, timeDeriv 1 z t = -gradient e.isFrame u (fun _ => a t) (z t))
    {q : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : ∀ t, ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x →
      q t (gaugeField e.isFrame u g x) = turnField e.isFrame u g (q t x))
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (v t))
    {r : ℝ → FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair}
    (hr : ∀ t v, ⇑(r t v) = extendedSection (0,
      quadraticTerm e.isFrame u (extendedSection.symm ⇑v) +
        q t (z t + (extendedSection.symm ⇑v).2)))
    (hvd : ∀ n t, HasDerivAt (fun t => hT.embed n (v t)) (hT.embed n (freeOperator hn (v t) -
      pairTerm hn isSmoothMap_zero (pairSection e.isFrame (isSmoothField_slice hz t)) (v t) -
        r t (v t))) t) :
    ∃ z', IsFlowOn e.isFrame u (fun t x => a t + q t x) univ z' ∧ (∀ b η,
      curvatureMean e.isFrame u b η z' =
        curvatureMean e.isFrame u b η fun t => z t + (extendedSection.symm ⇑(v t)).2) ∧
      ∀ s, (∀ t y, 2 * ‖v t y‖ ≤ s) → IsNearWithin e.isFrame u (fun _ _ => s) z' z := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  have hvs := (h.isSmoothFamily_iff hc).2 hv
  have hw : FarTopology.InstantonClosed.IsSmoothFamily (fun t => (extendedSection.symm ⇑(v t)).1) ∧
      IsSmoothFamily fun t => (extendedSection.symm ⇑(v t)).2 :=
    isSmoothFamily_extendedSection_iff.1 (by simpa only [LinearEquiv.apply_symm_apply] using hvs)
  have hzv : IsSmoothFamily fun t => z t + (extendedSection.symm ⇑(v t)).2 :=
    isSmoothFamily_add hz hw.2
  have hd (t : ℝ) (y : Y) : HasDerivAt (fun s => v s y) ((freeOperator hn (v t) -
      pairTerm hn isSmoothMap_zero (pairSection e.isFrame (isSmoothField_slice hz t)) (v t) -
        r t (v t)) y) t := by
    obtain ⟨n, C, hC⟩ := h.exists_evaluation []
    obtain ⟨L, hL, hLn⟩ := hC y
    have h1 := hasDerivAt_of_norm_le hLn (hvd n t)
    simp only [hL] at h1
    exact h1
  have hp (t : ℝ) (g : Y → ℂ) (hg : g ∈ gaugeGroup Y) (x : MonopoleFloer.Field Y)
      (hx : IsSmoothField x) : a t + q t (gaugeField e.isFrame u g x) =
        turnField e.isFrame u g (a t + q t x) := by
    rw [turnField_add, hq t g hg x hx]
    refine congrArg (· + _) (Prod.ext rfl (funext fun y => ?_))
    simp [turnField, ha, spinorSMul]
  have hflow (t : ℝ) : timeDeriv 1 (fun t => z t + (extendedSection.symm ⇑(v t)).2) t +
      orbitDirection e.isFrame u (z t + (extendedSection.symm ⇑(v t)).2)
        (extendedSection.symm ⇑(v t)).1 =
      -gradient e.isFrame u (fun x => a t + q t x) (z t + (extendedSection.symm ⇑(v t)).2) := by
    have h1 := add_orbitDirection_eq_neg_gradient hn (isSmoothField_slice hz t)
      (q := q t) (v := v t) (hr t (v t))
    have h2 : timeDeriv 1 (fun t => z t + (extendedSection.symm ⇑(v t)).2) t = timeDeriv 1 z t +
        (extendedSection.symm ⇑(freeOperator hn (v t) - pairTerm hn isSmoothMap_zero
          (pairSection e.isFrame (isSmoothField_slice hz t)) (v t) - r t (v t))).2 := by
      refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
      · exact (hasDerivAt_timeDeriv hzv t y).1.unique
          ((hasDerivAt_timeDeriv hz t y).1.add (hasDerivAt_components (hd t y)).2.1)
      · exact (hasDerivAt_timeDeriv hzv t y).2.unique
          ((hasDerivAt_timeDeriv hz t y).2.add (hasDerivAt_components (hd t y)).2.2)
    rw [h2, hza, gradient_eq_add _ _ _ (z t), gradient_eq_add e.isFrame u fun x => a t + q t x]
    rw [gradient_eq_add e.isFrame u (q t), ← sub_eq_zero] at h1
    rw [← sub_eq_zero]
    exact Eq.trans (by abel) h1
  obtain ⟨z', h1, h2, h3⟩ := exists_isFlowOn_isNearWithin e.isFrame hu hu0
    (p := fun t x => a t + q t x) hp (ξ := fun t => (extendedSection.symm ⇑(v t)).1) hw.1 hzv hflow
  refine ⟨z', h1, h2, fun s hs => h3 z _ fun t y => ?_⟩
  have h4 := inner_extendedSection (extendedSection.symm ⇑(v t)) (extendedSection.symm ⇑(v t)) y
  rw [LinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    Fin.sum_univ_three] at h4
  have h5 := hs t y
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_sub_cancel_left]
  generalize extendedSection.symm ⇑(v t) = w at h4 ⊢
  have h6 := norm_nonneg (v t y)
  have h7 (k : Fin 3) := mul_self_nonneg (w.2.1 y k)
  have h8 := sq_nonneg ‖w.2.2 y‖
  have h9 := mul_self_nonneg (w.1 y)
  have h10 : (2 * ‖v t y‖) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
  refine ⟨abs_le_of_sq_le_sq ?_ (by linarith),
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun k => abs_le_of_sq_le_sq ?_ (by linarith),
      le_of_sq_le_sq ?_ (by linarith)⟩
  · nlinarith [h7 0, h7 1, h7 2]
  · have h11 := Finset.single_le_sum (fun k _ => h7 k) (Finset.mem_univ k)
    rw [Fin.sum_univ_three] at h11
    nlinarith
  · nlinarith [h7 0, h7 1, h7 2]

end SeibergWitten.VortexSurface
