/-
Bounded paths in Coulomb gauge converge at both ends.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Below
import Canon.Lemmas.MonopoleFloer.Limits.Trajectories
import Canon.Lemmas.MonopoleFloer.Push.Nearby

/-!
# Gauge transformations along trajectories

The gauge transformations `exp (i θ)` which move a trajectory into Coulomb gauge are unique up to
gauge transformations that do not depend on the time, if the velocity of `θ` and the forms stay
bounded.  So `θ` converges at both ends.

## Main results

* `MonopoleFloer.IsCoulombPath.isCoulombGauge`: the functions `θ` of a bounded path converge.
* `MonopoleFloer.IsRatedLine.isCoulombGauge`: those of a bounded line on the blow-up.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder (exists_norm_le_of_tendsto)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- Derivatives of the multiples of a difference. -/
private theorem frameDeriv_smul_sub {f g : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (c : ℝ) (k : Fin 3) (y : Y) :
    frameDeriv e.toFun k (fun y => c * (f y - g y)) y =
      c * (frameDeriv e.toFun k f y - frameDeriv e.toFun k g y) := by
  have h1 := frameDeriv_clm_apply e.toFun k (c • ContinuousLinearMap.id ℝ ℝ)
    ((hf.sub hg).mdifferentiableAt (x := y) (by simp))
  have h2 := frameDeriv_clm_apply e.toFun k (-ContinuousLinearMap.id ℝ ℝ)
    (hg.mdifferentiableAt (x := y) (by simp))
  have h3 := frameDeriv_fun_add e.toFun k (hf.mdifferentiableAt (x := y) (by simp))
    (hg.neg.mdifferentiableAt (x := y) (by simp))
  have h4 : frameDeriv e.toFun k (fun y => f y - g y) y =
      frameDeriv e.toFun k f y - frameDeriv e.toFun k g y := by
    simp only [sub_eq_add_neg]
    exact h3.trans (congrArg (frameDeriv e.toFun k f y + ·) h2)
  exact h1.trans (congrArg (c * ·) h4)

/-- The gauge condition is linear in the form. -/
private theorem orbitAdjoint_smul_sub {f g : Y → Fin 3 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ g) (c : ℝ)
    (y : Y) : orbitAdjoint e.isFrame u 0 (fun y k => c * (f y k - g y k), 0) y =
      c * (orbitAdjoint e.isFrame u 0 (f, 0) y - orbitAdjoint e.isFrame u 0 (g, 0) y) := by
  simp only [orbitAdjoint, frameDeriv_smul_sub (contMDiff_pi_space.1 hf _)
    (contMDiff_pi_space.1 hg _), Fin.sum_univ_three, Pi.zero_apply, Prod.snd_zero, inner_zero_right]
  ring

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- Two bounded solutions of the gauge condition with the same integrals have the same velocity and
change the form in the same way. -/
private theorem eq_of_bounded {a : ℝ → Y → Fin 3 → ℝ} {θ θ' : ℝ → Y → ℝ}
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hθ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ' p.1 p.2)
    (hm : ∀ t, ∫ y, θ t y ∂frameVolume e.toFun = ∫ y, θ' t y ∂frameVolume e.toFun)
    (h2 : ∀ t y, iteratedDeriv 2 (fun s => θ s y) t = orbitAdjoint e.isFrame u 0
      (fun y k => a t y k - 2 * frameDeriv e.toFun k (θ t) y, 0) y)
    (h2' : ∀ t y, iteratedDeriv 2 (fun s => θ' s y) t = orbitAdjoint e.isFrame u 0
      (fun y k => a t y k - 2 * frameDeriv e.toFun k (θ' t) y, 0) y)
    {r r' : ℝ → FrameFields e.isFrame SpinorPair} (hr : ∀ t, ⇑(r t) =
      extendedSection (fun y => -deriv (fun s => θ s y) t,
        (fun y k => a t y k - 2 * frameDeriv e.toFun k (θ t) y, 0))) (hr' : ∀ t, ⇑(r' t) =
      extendedSection (fun y => -deriv (fun s => θ' s y) t,
        (fun y k => a t y k - 2 * frameDeriv e.toFun k (θ' t) y, 0))) {b b' : ℝ}
    (hb : ∀ t, ‖r t‖ ≤ b) (hb' : ∀ t, ‖r' t‖ ≤ b') (t : ℝ) : r t = r' t := by
  obtain ⟨C, hC⟩ := exists_norm_le_add (e := e) hu hu0
    (fieldNorm e.toFun 0 (gradient e.isFrame u (fun _ => 0) (0, 0)) ^ 2)
  have hs {θ : ℝ → Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y => θ p.1 p.2) (y : Y) : ContDiff ℝ ∞ fun s => θ s y :=
    (hθ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hc {θ : ℝ → Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y => θ p.1 p.2) (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t) := contMDiff_slice hθ t
  have hf {θ : ℝ → Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y => θ p.1 p.2) (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
        fun y k => a t y k - 2 * frameDeriv e.toFun k (θ t) y := contMDiff_pi_space.2 fun k =>
    (contMDiff_pi_space.1 (contMDiff_slice ha t) k).sub (contMDiff_const.mul (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn e.isFrame k) (hc hθ t)))
  have key (c : ℝ) : |c| * ‖r t - r' t‖ ≤ fieldNorm e.toFun 0 (0, 0) + C := by
    have h1 := (hC 0 (fun t y => c * (θ t y - θ' t y)) (fun t => c • (r t - r' t)) contMDiff_const
      (contMDiff_const.mul (hθ.sub hθ')) (fun t => ?_) (fun t y => ?_)
      (fun t => ?_) ⟨|c| * (b + b'), fun t => ?_⟩ fun s => ?_).1 t
    · rwa [norm_smul, Real.norm_eq_abs] at h1
    · rw [integral_const_mul, integral_sub (integrable_frameVolume e.isFrame (hc hθ t).continuous)
        (integrable_frameVolume e.isFrame (hc hθ' t).continuous), hm, sub_self, mul_zero]
    · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub, h2, h2',
        ← orbitAdjoint_smul_sub (hf hθ t) (hf hθ' t)]
      · refine congrArg (fun f => orbitAdjoint e.isFrame u 0 (f, 0) y) (funext₂ fun y k => ?_)
        rw [frameDeriv_smul_sub (hc hθ t) (hc hθ' t)]
        simp only [Pi.zero_apply]
        ring
      · exact (contDiff_infty.1 (hs hθ y) 2).contDiffAt
      · exact (contDiff_infty.1 (hs hθ' y) 2).contDiffAt
    · rw [FrameFields.coe_smul, FrameFields.coe_sub, hr, hr', ← map_sub, ← map_smul]
      refine congrArg extendedSection (Prod.ext (funext fun y => ?_) (Prod.ext
        (funext₂ fun y k => ?_) (by simp)))
      · have h3 := (((hs hθ y).differentiable (by simp) t).hasDerivAt.sub
          ((hs hθ' y).differentiable (by simp) t).hasDerivAt).const_mul c
        refine Eq.trans ?_ (congrArg Neg.neg h3.deriv).symm
        simp
        ring
      · refine Eq.trans ?_ (congrArg (0 - 2 * ·)
          (frameDeriv_smul_sub (hc hθ t) (hc hθ' t) c k y)).symm
        simp
        ring
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb t) (hb' t)))
        (abs_nonneg c)
    · have h3 (τ : ℝ) :
          timeDeriv 1 (fun t => ((0 : ℝ → Y → Fin 3 → ℝ) t, (0 : Y → ℍ[ℝ]))) τ = 0 := by
        rw [timeDeriv_one]
        exact Prod.ext (funext fun y => deriv_const τ _) (funext fun y => deriv_const τ _)
      simp only [h3, fieldNorm_zero_right]
      simp
  by_contra h0
  have h3 := norm_pos_iff.2 (sub_ne_zero.2 h0)
  have h4 := key ((fieldNorm e.toFun 0 (0, 0) + C + 1) / ‖r t - r' t‖)
  rw [abs_div, abs_of_pos h3, div_mul_cancel₀ _ h3.ne'] at h4
  linarith [le_abs_self (fieldNorm e.toFun 0 ((0, 0) : Field Y) + C + 1)]

/-- **The functions of a bounded path in Coulomb gauge** converge at both ends. -/
theorem IsCoulombPath.isCoulombGauge {q : Field Y → Field Y} {a b : CriticalClass e.isFrame u q}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u q a b γ) {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    (hb : ∃ C, ∀ t, ‖v t‖ ≤ C)
    (hm : ∀ t, ∫ y, deriv (fun s => θ s y) t ∂frameVolume e.toFun = 0)
    (h2 : ∀ t y, iteratedDeriv 2 (fun s => θ s y) t = orbitAdjoint e.isFrame u 0
      (fun y k => (γ t).form y k - 2 * frameDeriv e.toFun k (θ t) y, 0) y) :
    IsCoulombGauge e.isFrame u γ θ := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨C, hC⟩ := hb
  obtain ⟨hγs, hγc, -, ⟨c₀, hc₀, h₀⟩, ⟨c₁, hc₁, h₁⟩⟩ := hγ
  obtain ⟨θ', θ₀, θ₁, hθ', hθ₀, hθ₁, hl₀, hl₁, hd₀, hd₁, hm', h2'⟩ := exists_coulombGauge hu hu0
    (a := fun t => (γ t).form) hγs.1.1 hc₀.1.1.1.1 hc₁.1.1.1.1 h₀.1 h₁.1
  have hE := isSmoothFamily_coulomb (e := e) hu hu0 hγs hθ'
  set v' : ℝ → FrameFields e.isFrame SpinorPair := fun t => .mk e.isFrame _ (contMDiff_slice hE t)
  have hv' : IsCoulombPath u γ θ' v' := ⟨hθ', fun _ => rfl⟩
  have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  have hp {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {f : Y → ℝ}
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) := (hc.gauge hn (hg hf) hu0).isSmoothField_toPair
  obtain ⟨C', hC'⟩ := exists_norm_le_of_tendsto (hj.continuous_embed hE 0)
    (hv'.tendsto_embed hj hγc hc₁.1.1 hθ₁ h₁ hl₁ hd₁
      (x := pairSection e.isFrame (hp hc₁.1.1 hθ₁)) rfl 0)
    (hv'.tendsto_embed hj hγc hc₀.1.1 hθ₀ h₀ hl₀ hd₀
      (x := pairSection e.isFrame (hp hc₀.1.1 hθ₀)) rfl 0)
  obtain ⟨r, hr, hrb⟩ := hv.exists_form
  obtain ⟨r', hr', hrb'⟩ := hv'.exists_form
  -- the functions differ by one that does not depend on the time
  have h3 (t : ℝ) : ∫ y, θ t y ∂frameVolume e.toFun = ∫ y, θ 0 y ∂frameVolume e.toFun :=
    is_const_of_deriv_eq_zero (fun t => (hasDerivAt_integral e.isFrame hv.contMDiff t
      ).differentiableAt) (fun t => (hasDerivAt_integral e.isFrame hv.contMDiff t).deriv.trans
        (hm t)) t 0
  have := SeibergWitten.isFiniteMeasure_frameVolume e.isFrame
  have := isOpenPosMeasure_frameVolume e.isFrame
  have hvol : (frameVolume e.toFun).real univ ≠ 0 :=
    (ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)).ne'
  set m := (∫ y, θ 0 y ∂frameVolume e.toFun) / (frameVolume e.toFun).real univ
  have h4 (t : ℝ) (k : Fin 3) (y : Y) : frameDeriv e.toFun k (fun y => θ' t y + m) y =
      frameDeriv e.toFun k (θ' t) y :=
    (frameDeriv_fun_add e.toFun k ((contMDiff_slice hθ' t).mdifferentiableAt (by simp))
      mdifferentiableAt_const).trans (by simp [FrameHodge.frameDeriv_constant])
  have h5 (t : ℝ) : r t = r' t := by
    refine eq_of_bounded hu hu0 hγs.1.1 hv.contMDiff (θ' := fun t y => θ' t y + m)
      (hθ'.add contMDiff_const) (fun t => ?_) h2 (fun t y => ?_) hr (fun t => ?_)
      (fun t => (hrb t).trans (hC t)) (fun t => (hrb' t).trans
        ((Completion.norm_coe (v' t)).symm.trans_le (hC' t))) t
    · rw [h3, integral_add (integrable_frameVolume e.isFrame (contMDiff_slice hθ' t).continuous)
        (integrable_const _), hm', integral_const, zero_add, smul_eq_mul, mul_div_cancel₀ _ hvol]
    · simp only [h4, ← h2', iteratedDeriv_succ, iteratedDeriv_zero, deriv_add_const']
    · simp only [h4, deriv_add_const]
      exact hr' t
  have h6 (t : ℝ) (y : Y) : deriv (fun s => θ s y) t = deriv (fun s => θ' s y) t := by
    have h6 := congrArg (fun v : FrameFields e.isFrame SpinorPair => (extendedSection.symm ⇑v).1 y)
      (h5 t)
    simpa only [hr, hr', LinearEquiv.symm_apply_apply, neg_inj] using h6
  obtain ⟨f, hf, h7⟩ : ∃ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ θ = fun t => θ' t + f := by
    have hd {θ : ℝ → Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × Y => θ p.1 p.2) (y : Y) : Differentiable ℝ fun s => θ s y :=
      (hθ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
    refine ⟨θ 0 - θ' 0, (contMDiff_slice hv.contMDiff 0).sub (contMDiff_slice hθ' 0),
      funext₂ fun t y => sub_eq_iff_eq_add'.1 (is_const_of_deriv_eq_zero
        ((hd hv.contMDiff y).fun_sub (hd hθ' y)) (fun s => ?_) t 0)⟩
    rw [deriv_fun_sub (hd hv.contMDiff y s) (hd hθ' y s), h6, sub_self]
  have h8 (l : Filter ℝ) : TendsSmoothly e.toFun l (fun _ => f) f :=
    fun w ε hε => .of_forall fun t x => by simpa using hε
  refine ⟨hv.contMDiff, hm, h2, fun {l} hl => ?_⟩
  rw [funext₂ h6, h7]
  rcases hl with rfl | rfl
  · exact ⟨_, hθ₀.add hf, tendsSmoothly_add e.isFrame (contMDiff_slice hθ') (fun _ => hf) hθ₀ hf
      hl₀ (h8 _), hd₀⟩
  · exact ⟨_, hθ₁.add hf, tendsSmoothly_add e.isFrame (contMDiff_slice hθ') (fun _ => hf) hθ₁ hf
      hl₁ (h8 _), hd₁⟩

/-- **The gauge transformations of a bounded line** converge at both ends. -/
theorem IsRatedLine.isCoulombGauge {q p : Field Y → Field Y} {A L : ℝ}
    {v w : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsRatedLine u q A L p v w)
    {a b : CriticalClass e.isFrame u p} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u p a b γ)
    {θ : ℝ → Y → ℝ} (hγv : IsCoulombPath u γ θ v) (hb : ∃ C, ∀ t, ‖v t‖ ≤ C) :
    IsCoulombGauge e.isFrame u γ θ := by
  have h0 (t : ℝ) : (extendedSection.symm ⇑(v t)).1 = fun y => -deriv (fun s => θ s y) t := by
    rw [hγv.coe_eq, LinearEquiv.symm_apply_apply]
  have hm (t : ℝ) : ∫ y, (extendedSection.symm ⇑(v t)).1 y ∂frameVolume e.toFun = 0 := by
    have h1 := hv.isFiniteLine.integral_eq_zero t trivial
    rwa [hv.coe_eq, LinearEquiv.symm_apply_apply] at h1
  refine hγv.isCoulombGauge hu hu0 hγ hb (fun t => ?_) fun t y => ?_
  · simpa only [h0, integral_neg, neg_eq_zero] using hm t
  · have h1 := (isSmoothLine_iff.1 hv.toIsSmoothLine).2.2 t trivial y
    have h2 : HasDerivAt (deriv fun s => θ s y)
        (orbitAdjoint e.isFrame u 0 (extendedSection.symm ⇑(v t)).2 y) t := by
      refine (h1.1.fun_neg.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
      · simp only [h0, neg_neg]
      · rw [neg_neg]
        exact (congrArg (_ + ·) (hm t)).trans (add_zero _)
    rw [iteratedDeriv_succ, iteratedDeriv_one, h2.deriv, hγv.coe_eq, LinearEquiv.symm_apply_apply,
      toPair_gauge]
    simp [orbitAdjoint, gaugeField_exp_fst (contMDiff_slice hγv.contMDiff t), BlownUp.toPair,
      SeibergWitten.spinorSMul]

end MonopoleFloer
