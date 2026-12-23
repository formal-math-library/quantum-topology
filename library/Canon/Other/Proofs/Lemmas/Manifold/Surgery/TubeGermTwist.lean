import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeIndependence
import Canon.Other.Proofs.Lemmas.Skein.CircleLift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Oriented tubes about one knot differ by a twist

Near the core two oriented tubes about one knot differ by a reversal of both factors or none, a
number of full twists of the disc, and a diffeomorphism of the solid torus supported near the
core. The turning of the disc is read off the derivative of the transition along the core.

## Main results

* `Canon.IsOrientedTube.exists_germ_twist`
-/

noncomputable section

open Topology Module Set Filter Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open UnknotTube (V)
open TubeStraightening

namespace TubeStraightening

/-- The turn of the disc of the cover by the angle `α v`. -/
def turn (α : V → ℝ) (v : V) : V :=
  UnknotTube.splitEquiv.symm (v 0, (Circle.exp (α v) : ℂ) * discPart v)

lemma turn_apply_zero (α : V → ℝ) (v : V) : turn α v 0 = v 0 := by
  simp [turn, UnknotTube.splitEquiv]

lemma discPart_turn (α : V → ℝ) (v : V) :
    discPart (turn α v) = (Circle.exp (α v) : ℂ) * discPart v := by
  apply Complex.ext <;> simp [turn, discPart_apply, UnknotTube.splitEquiv]

lemma norm_discPart_turn (α : V → ℝ) (v : V) : ‖discPart (turn α v)‖ = ‖discPart v‖ := by
  rw [discPart_turn, norm_mul, Circle.norm_coe, one_mul]

lemma solidTorusCoord_turn (α : V → ℝ) (v : V) :
    solidTorusCoord (turn α v) =
      ((solidTorusCoord v).1, (Circle.exp (α v) : ℂ) * (solidTorusCoord v).2) := by
  simp [solidTorusCoord_eq, turn_apply_zero, discPart_turn]

lemma contDiff_turn {α : V → ℝ} (hα : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (turn α) := by
  refine UnknotTube.splitEquiv.symm.contDiff.comp ((UnknotTube.contDiff_coord 0).prodMk ?_)
  simp only [Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff.comp hα).mul contDiff_const).cexp.mul discPart.contDiff

lemma ext_coords {v w : V} (h0 : v 0 = w 0) (h : discPart v = discPart w) : v = w :=
  UnknotTube.splitEquiv.injective (Prod.ext h0 h)

/-- Turns by angles which do not depend on the turning compose additively. -/
lemma turn_turn (α β : V → ℝ) (v : V) (h : β (turn α v) = β v) :
    turn β (turn α v) = turn (α + β) v := by
  refine ext_coords (by simp only [turn_apply_zero]) ?_
  simp only [discPart_turn, h, Pi.add_apply, Circle.exp_add, Circle.coe_mul]
  ring

/-- A periodic angle is turned by a move which is the turn by it near the axis. -/
theorem exists_move_turn {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hp : Periodic φ (2 * Real.pi)) :
    ∃ T, IsTubeMove T ∧ (∀ v, ‖discPart (T v)‖ = ‖discPart v‖) ∧
      ∀ v, ‖discPart v‖ ≤ 1 → T v = turn (fun w => φ (w 0)) v := by
  let α : V → ℝ := fun v => Real.smoothTransition (2 - ‖discPart v‖ ^ 2) * φ (v 0)
  have hα : ContDiff ℝ ∞ α := (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (discPart.contDiff.norm_sq ℝ))).mul
      (hφ.comp (UnknotTube.contDiff_coord 0))
  have hinv : ∀ (β : V → ℝ) v, α (turn β v) = α v := fun β v => by
    simp only [α, norm_discPart_turn, turn_apply_zero]
  have hneg : ∀ (β : V → ℝ) v, (-α) (turn β v) = (-α) v := fun β v => by
    simp [hinv]
  have h0 : ∀ v, turn (0 : V → ℝ) v = v := fun v =>
    ext_coords (turn_apply_zero _ v) (by simp [discPart_turn])
  let T : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V :=
    { toFun := turn α
      invFun := turn (-α)
      left_inv := fun v => by rw [turn_turn _ _ _ (hneg _ _), add_neg_cancel, h0]
      right_inv := fun v => by rw [turn_turn _ _ _ (hinv _ _), neg_add_cancel, h0]
      contMDiff_toFun := (contDiff_turn hα).contMDiff
      contMDiff_invFun := (contDiff_turn hα.neg).contMDiff }
  refine ⟨T, ⟨fun v => ?_, 2, fun v hv => ?_⟩, norm_discPart_turn α, fun v hv => ?_⟩
  · show turn α (v + shiftVec) = turn α v + shiftVec
    have hs : (shiftVec : V) 0 = 2 * Real.pi := by simp [shiftVec, axisPoint]
    have hαp : α (v + shiftVec) = α v := by
      simp only [α, discPart_add_shiftVec, PiLp.add_apply, hs, hp _]
    refine ext_coords ?_ ?_
    · simp [turn_apply_zero]
    · rw [discPart_turn, discPart_add_shiftVec, discPart_add_shiftVec, discPart_turn, hαp]
  · show turn α v = v
    have : α v = 0 := by
      simp only [α]
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul]
    exact ext_coords (turn_apply_zero _ v) (by simp [discPart_turn, this])
  · show turn α v = _
    have : α v = φ (v 0) := by
      simp only [α]
      rw [Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg (discPart v)]), one_mul]
    exact ext_coords (by simp only [turn_apply_zero]) (by simp [discPart_turn, this])

/-- Along the axis the derivative of a turn fixes the axis and turns the discs. -/
theorem hasFDerivAt_turn_axisPoint {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) (t : ℝ) :
    ∃ L : V →L[ℝ] V, HasFDerivAt (turn fun w => θ (w 0)) L (axisPoint t) ∧
      L (axisPoint 1) = axisPoint 1 ∧
      L (EuclideanSpace.single 1 1) = Real.cos (θ t) • EuclideanSpace.single 1 1 +
        Real.sin (θ t) • EuclideanSpace.single 2 1 ∧
      L (EuclideanSpace.single 2 1) = -Real.sin (θ t) • EuclideanSpace.single 1 1 +
        Real.cos (θ t) • EuclideanSpace.single 2 1 := by
  have hd : ∀ s : V, HasFDerivAt (fun w : V => w 0) (UnknotTube.coord 0) s :=
    fun s => (UnknotTube.coord 0).hasFDerivAt
  have hθ' : HasFDerivAt (fun w : V => θ (w 0))
      (deriv θ t • (UnknotTube.coord 0)) (axisPoint t) := by
    have h := (hθ (axisPoint t 0)).hasDerivAt.comp_hasFDerivAt (axisPoint t) (hd _)
    rwa [axisPoint_zero_apply] at h
  let u : V → ℂ := fun w => (Circle.exp (θ (w 0)) : ℂ)
  have hu : ∃ u' : V →L[ℝ] ℂ, HasFDerivAt u u' (axisPoint t) := by
    have : HasFDerivAt (fun w : V => Complex.exp ((θ (w 0) : ℂ) * Complex.I)) _ (axisPoint t) :=
      ((Complex.ofRealCLM.hasFDerivAt.comp _ hθ').mul_const Complex.I).cexp
    exact ⟨_, this.congr_of_eventuallyEq (.of_forall fun w => Circle.coe_exp _)⟩
  obtain ⟨u', hu'⟩ := hu
  have hmul := hu'.mul discPart.hasFDerivAt
  simp [discPart_axisPoint] at hmul
  refine ⟨_, UnknotTube.splitEquiv.symm.hasFDerivAt.comp _ ((hd _).prodMk hmul), ?_, ?_, ?_⟩
  all_goals
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smul_apply]
    ext i
    fin_cases i <;>
      simp [u, UnknotTube.splitEquiv, UnknotTube.coord, discPart_apply, axisPoint, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end TubeStraightening

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {τ τ' : Circle × ℂ → M}

/-- Two oriented tubes about one knot differ, near the core, by a reversal of both factors or
none, full twists of the disc, and a diffeomorphism of the solid torus supported near the core. -/
theorem IsOrientedTube.exists_germ_twist (hτ : IsOrientedTube o K τ)
    (hτ' : IsOrientedTube o K τ') :
    ∃ (R : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)) (b : ℤ)
      (D : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)),
      (R = Diffeomorph.refl _ _ _ ∨ R = tubeReversal) ∧ IsOrientedTube o K (τ' ∘ R) ∧
      (∃ c : ℝ, ∀ q : Circle × ℂ, c ≤ ‖q.2‖ → D q = q) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ q : Circle × ℂ, ‖q.2‖ < δ → τ (D q) = τ' (R (discTwist b q)) := by
  obtain ⟨G₀, hG₀⟩ := exists_isCoreLift hτ hτ'
  have hcont : ∀ {G : V → V}, ContDiff ℝ ∞ G → ∀ (u : V) (i : Fin 3),
      Continuous fun t => fderiv ℝ G (axisPoint t) u i := fun h u i =>
    (UnknotTube.contDiff_coord i).continuous.comp
      (((h.continuous_fderiv (by simp)).comp (continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_axisPoint t).continuousAt)).clm_apply continuous_const)
  obtain ⟨R, G, hR, hRτ, hG, h00⟩ : ∃ R G, (R = Diffeomorph.refl _ _ _ ∨ R = tubeReversal) ∧
      IsOrientedTube o K (τ' ∘ R) ∧ IsCoreLift τ (τ' ∘ R) G ∧
      ∀ t, 0 < fderiv ℝ G (axisPoint t) (axisPoint 1) 0 := by
    rcases forall_pos_or_forall_neg (hcont hG₀.contDiff (axisPoint 1) 0)
      (fun t e => by have := hG₀.det_pos hτ hτ' t; rw [e] at this; simp at this) with ha | ha
    · exact ⟨Diffeomorph.refl _ _ _, G₀, Or.inl rfl, hτ', hG₀, ha⟩
    · obtain ⟨L, hLv, hG'⟩ := hG₀.comp_tubeReversal
      have hK : coreCircle (τ' ∘ tubeReversal) = K :=
        (coreCircle_comp_diffeomorph τ' tubeReversal fun q => by simp [tubeReversal_apply]).trans
          hτ'.range_core
      refine ⟨tubeReversal, G₀ ∘ L, Or.inr rfl, hK ▸ hτ'.comp_tubeReversal, hG', fun t => ?_⟩
      have hLa : L (axisPoint t) = axisPoint (-t) := by
        rw [hLv]; ext i; fin_cases i <;> simp [axisPoint]
      have hL1 : L (axisPoint 1) = -axisPoint 1 := by
        rw [hLv]; ext i; fin_cases i <;> simp [axisPoint]
      rw [((hG₀.contDiff.differentiable (by simp) _).hasFDerivAt.comp _ L.hasFDerivAt).fderiv]
      simpa [hLa, hL1] using ha (-t)
  set a := fun t => fderiv ℝ G (axisPoint t) (EuclideanSpace.single 1 1) 1
  set c := fun t => fderiv ℝ G (axisPoint t) (EuclideanSpace.single 1 1) 2
  set b' := fun t => fderiv ℝ G (axisPoint t) (EuclideanSpace.single 2 1) 1
  set d := fun t => fderiv ℝ G (axisPoint t) (EuclideanSpace.single 2 1) 2
  have hdet : ∀ t, 0 < a t * d t - b' t * c t := fun t =>
    (mul_pos_iff_of_pos_left (h00 t)).1 (hG.det_pos hτ hRτ t)
  -- the direction of the disc which the derivative sends to the first axis
  let u : ℝ → ℂ := fun t => (d t : ℂ) - (c t : ℂ) * Complex.I
  have hu : ∀ t, u t ≠ 0 := fun t e => by
    obtain ⟨hd, hc⟩ : d t = 0 ∧ c t = 0 := by simpa [u, Complex.ext_iff] using e
    simpa [hd, hc] using hdet t
  have hsm : ∀ w i, ContDiff ℝ ∞ fun t => fderiv ℝ G (axisPoint t) w i := fun w i => by
    have hax : ContDiff ℝ ∞ axisPoint := by
      rw [show axisPoint = fun t : ℝ => t • axisPoint 1 from funext fun t => by
        ext j; fin_cases j <;> simp [axisPoint]]
      exact contDiff_id.smul contDiff_const
    exact (UnknotTube.contDiff_coord i).comp
      (((hG.contDiff.fderiv_right (m := ∞) (by simp)).comp hax).clm_apply contDiff_const)
  have hus : ContDiff ℝ ∞ u := (Complex.ofRealCLM.contDiff.comp (hsm _ 2)).sub
    ((Complex.ofRealCLM.contDiff.comp (hsm _ 2)).mul contDiff_const)
  have hdir : Continuous fun t => Manifold.CollaredDisc.direction (u t) :=
    Manifold.CollaredDisc.contMDiffOn_direction.continuousOn.comp_continuous hus.continuous hu
  obtain ⟨θ, hθc, hθ⟩ := exists_continuous_circleExp_lift hdir
  have hθu : ∀ t, Real.cos (θ t) * ‖u t‖ = d t ∧ Real.sin (θ t) * ‖u t‖ = -c t := fun t => by
    have e : (Circle.exp (θ t) : ℂ) * ‖u t‖ = u t := by
      rw [hθ, Manifold.CollaredDisc.coe_direction (hu t), Complex.real_smul]
      push_cast
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2
        (norm_ne_zero_iff.2 (hu t))), one_mul]
    rw [Circle.coe_exp, Complex.ext_iff] at e
    simpa [u, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using e
  have hθs : ContDiff ℝ ∞ θ := by
    have hL : ContDiff ℝ ∞ fun t => (θ t : ℂ) * Complex.I := by
      refine contDiff_of_exp_eq (by fun_prop) (((hus.norm ℝ hu).inv fun t => norm_ne_zero_iff.2
        (hu t)).smul hus) fun t => ?_
      rw [← Circle.coe_exp, hθ, Manifold.CollaredDisc.coe_direction (hu t)]
      rfl
    simpa [comp_def] using Complex.imCLM.contDiff.comp hL
  have hshift := hG.shift_eq hτ hRτ h00
  have hper : Periodic u (2 * Real.pi) := fun t => by
    have hG' : Periodic (fderiv ℝ G) shiftVec := fun v => by
      rw [← fderiv_comp_add_right (f := G) shiftVec, funext hshift, fderiv_add_const]
    simp only [u, d, c, axisPoint_add, show axisPoint (2 * Real.pi) = shiftVec from rfl, hG' _]
  have hdiff : ∀ t, ∃ m : ℤ, θ (t + 2 * Real.pi) - θ t = m * (2 * Real.pi) := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      ((hθ (t + 2 * Real.pi)).trans (by rw [hper, hθ]) :
        Circle.exp (θ (t + 2 * Real.pi)) = Circle.exp (θ t))
    exact ⟨m, by linarith⟩
  obtain ⟨b, hb⟩ := hdiff 0
  have hbt : ∀ t, θ (t + 2 * Real.pi) = θ t + b * (2 * Real.pi) := fun t => by
    have := eq_of_forall_mem_two_pi_multiples
      (f := fun t => θ (t + 2 * Real.pi) - θ t) (by fun_prop) hdiff t 0
    linarith
  obtain ⟨T, hT, hTnorm, hTturn⟩ := exists_move_turn (φ := fun t => θ t - b * t)
    (hθs.sub (contDiff_const.mul contDiff_id)) fun t => by simp only [hbt]; ring
  let W : V → V := turn fun w => (b : ℝ) * w 0
  have hW : ∀ v, solidTorusCoord (W v) = discTwist b (solidTorusCoord v) := fun v => by
    rw [show W v = turn _ v from rfl, solidTorusCoord_turn, discTwist_apply]
    rw [solidTorusCoord_eq, ← Circle.exp_zsmul, zsmul_eq_mul]
  let G₁ : V → V := G ∘ W ∘ T
  have hWs : ContDiff ℝ ∞ W :=
    contDiff_turn (contDiff_const.mul (UnknotTube.contDiff_coord 0))
  have hnear : ∀ v, ‖discPart v‖ ≤ 1 → W (T v) = turn (fun w => θ (w 0)) v := fun v hv => by
    rw [hTturn v hv, show W = turn _ from rfl, turn_turn _ _ _ (by simp only [turn_apply_zero])]
    exact congrArg (fun α => turn α v) (funext fun w => by simp)
  have hWshift : ∀ v, W (v + shiftVec) = W v + shiftVec := fun v => by
    refine ext_coords (by simp [W, turn_apply_zero]) ?_
    simp only [W, discPart_turn, discPart_add_shiftVec]
    have e : (b : ℝ) * (v + shiftVec) 0 = (b : ℝ) * v 0 + b * (2 * Real.pi) := by
      simp [shiftVec, axisPoint]; ring
    rw [e, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hfix : ∀ t, W (T (axisPoint t)) = axisPoint t := fun t => by
    rw [hnear _ (by simp [discPart_axisPoint])]
    exact ext_coords (turn_apply_zero _ _) (by simp [discPart_turn, discPart_axisPoint])
  have hder : ∀ t, ∃ L : V →L[ℝ] V, HasFDerivAt G₁ ((fderiv ℝ G (axisPoint t)).comp L)
      (axisPoint t) ∧ L (axisPoint 1) = axisPoint 1 ∧
      L (EuclideanSpace.single 1 1) = Real.cos (θ t) • EuclideanSpace.single 1 1 +
        Real.sin (θ t) • EuclideanSpace.single 2 1 ∧
      L (EuclideanSpace.single 2 1) = -Real.sin (θ t) • EuclideanSpace.single 1 1 +
        Real.cos (θ t) • EuclideanSpace.single 2 1 := fun t => by
    obtain ⟨L, hL, h1, h2, h3⟩ := hasFDerivAt_turn_axisPoint (hθs.differentiable (by simp)) t
    refine ⟨L, ?_, h1, h2, h3⟩
    have hev : W ∘ T =ᶠ[𝓝 (axisPoint t)] turn fun w => θ (w 0) := by
      filter_upwards [(isOpen_lt discPart.continuous.norm continuous_const).mem_nhds
        (show ‖discPart (axisPoint t)‖ < 1 by simp [discPart_axisPoint])] with v hv
        using hnear v hv.le
    have := (hG.contDiff.differentiable (by simp) ((W ∘ T) (axisPoint t))).hasFDerivAt.comp _
      (hL.congr_of_eventuallyEq hev)
    rwa [show (W ∘ T) (axisPoint t) = axisPoint t from hfix t] at this
  obtain ⟨T', hT', δ, hδ, hT'G⟩ := exists_move_of_triangular
    (hG.contDiff.comp (hWs.comp T.contMDiff.contDiff))
    (fun v => by simp only [comp_apply, hT.1, hWshift, hshift])
    (fun t => by simp only [comp_apply, hfix]; exact hG.keeps_axis hτ hRτ t)
    (fun t => by
      obtain ⟨L, hL, -, h2, -⟩ := hder t
      rw [hL.fderiv]
      simp only [ContinuousLinearMap.comp_apply, h2, map_add, map_smul, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      refine (mul_eq_zero_iff_right (norm_ne_zero_iff.2 (hu t))).1 ?_
      obtain ⟨h4, h5⟩ := hθu t
      linear_combination c t * h4 + d t * h5)
    (fun t => by
      obtain ⟨L, hL, h1, -, -⟩ := hder t
      rw [hL.fderiv, ContinuousLinearMap.comp_apply, h1]
      exact h00 t)
    (fun t => by
      obtain ⟨L, hL, -, h2, -⟩ := hder t
      rw [hL.fderiv]
      simp only [ContinuousLinearMap.comp_apply, h2, map_add, map_smul, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      refine (mul_pos_iff_of_pos_right (norm_pos_iff.2 (hu t))).1 ?_
      obtain ⟨h4, h5⟩ := hθu t
      rw [show (Real.cos (θ t) * a t + Real.sin (θ t) * b' t) * ‖u t‖ =
        a t * d t - b' t * c t by linear_combination a t * h4 + b' t * h5]
      exact hdet t)
    (fun t => by
      obtain ⟨L, hL, -, -, h3⟩ := hder t
      rw [hL.fderiv]
      simp only [ContinuousLinearMap.comp_apply, h3, map_add, map_smul, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      refine (mul_pos_iff_of_pos_right (norm_pos_iff.2 (hu t))).1 ?_
      obtain ⟨h4, h5⟩ := hθu t
      rw [show (-Real.sin (θ t) * c t + Real.cos (θ t) * d t) * ‖u t‖ =
        c t ^ 2 + d t ^ 2 by linear_combination -c t * h5 + d t * h4]
      rcases eq_or_ne (c t) 0 with hc | hc
      · have : d t ≠ 0 := fun hd => by simpa [hc, hd] using hdet t
        positivity
      · positivity)
  obtain ⟨D', hD', c', hc'⟩ := hT'.exists_diffeomorph
  obtain ⟨D₁, hD₁, c₁, hc₁⟩ := hT.symm.exists_diffeomorph
  obtain ⟨δ₀, hδ₀, hG₀⟩ := hG.eq_near
  refine ⟨R, b, D₁.trans D', hR, hRτ, ⟨max c₁ c', fun q hq => ?_⟩,
    min δ δ₀, lt_min hδ hδ₀, fun q hq => ?_⟩
  · show D' (D₁ q) = q
    rw [hc₁ q ((le_max_left _ _).trans hq), hc' q ((le_max_right _ _).trans hq)]
  · set v : V := UnknotTube.splitEquiv.symm ((q.1 : ℂ).arg, q.2) with hv
    have hdv : discPart v = q.2 := by
      apply Complex.ext <;> simp [hv, discPart_apply, UnknotTube.splitEquiv]
    have hqv : solidTorusCoord v = q := by
      rw [solidTorusCoord_eq, hdv]
      exact Prod.ext (by simp [hv, UnknotTube.splitEquiv, Circle.exp_arg]) rfl
    have hsn : ‖discPart (T.symm v)‖ = ‖discPart v‖ := by
      conv_rhs => rw [← T.apply_symm_apply v, hTnorm]
    show τ (D' (D₁ q)) = τ' (R (discTwist b q))
    rw [← hqv, hD₁, hD', hT'G _ (by rw [hsn, hdv]; exact hq.le.trans (min_le_left _ _))]
    show τ (solidTorusCoord (G (W (T (T.symm v))))) = _
    rw [T.apply_symm_apply, hG₀ _ (by
      rw [show W v = turn _ v from rfl, norm_discPart_turn, hdv]
      exact hq.le.trans (min_le_right _ _)), hW]
    rfl

end Canon

end
