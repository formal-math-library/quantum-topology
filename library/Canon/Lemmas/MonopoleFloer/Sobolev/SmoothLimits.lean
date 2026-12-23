/-
Limits of approximate solutions of the monopole equations on the cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Sobolev.FirstOrderLimits
import Canon.Lemmas.MonopoleFloer.Sobolev.LimitFlow

/-!
# Smooth limits up to gauge

If smooth configurations on the cylinder converge in the second order in the slices, locally
uniformly in the time, and if they solve the monopole equations up to terms which tend to zero, then
the limit is a smooth solution after a gauge transformation with continuous first derivatives.

## Main results

* `MonopoleFloer.IsExactPart.exists_phase`: the limits of the gauge transformations.
* `MonopoleFloer.IsExactPart.exists_isCylinderMonopole`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold UniformSpace Module Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)
open FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (frameDeriv_cylinderFrame_succ frameDeriv_cylinderFrame_zero)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {κ : End ℝ (FrameFields e.isFrame SpinorPair)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- The limits of the functions of the gauge transformations, with their first derivatives. -/
theorem IsExactPart.exists_phase (hκ : IsExactPart hT κ) {c : ℕ → ℝ → Y → ℝ}
    (hc : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c n p.1 p.2)
    {c₀ : ℝ → Y → ℝ}
    (hc₀ : TendstoLocallyUniformly (fun n (p : ℝ × Y) => c n p.1 p.2) (fun p => c₀ p.1 p.2) atTop)
    {p d : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hp : ∀ n, FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p n t))
    {x : ℝ → Completion (FrameFields e.isFrame SpinorPair)} (hx : Continuous x)
    (hpx : ∀ t, Tendsto (fun k : ℕ × ℝ => hT.embed 2 (p k.1 k.2)) (atTop ×ˢ 𝓝 t) (𝓝 (x t)))
    (hd : ∀ n t y, deriv (fun s => coclosedPhase κ (c n) (p n) s y) t =
      c n t y / 2 - (extendedSection.symm ⇑(d n t)).1 y) {d₀ : ℝ → FrameFields e.isFrame SpinorPair}
    (hd₀ : Continuous fun t => hT.embed 2 (d₀ t))
    (hdd : ∀ t, Tendsto (fun k : ℕ × ℝ => hT.embed 2 (d k.1 k.2)) (atTop ×ˢ 𝓝 t)
      (𝓝 (hT.embed 2 (d₀ t)))) :
    ∃ θ : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × Y => θ p.1 p.2) ∧
      (∀ t y, Tendsto (fun n => coclosedPhase κ (c n) (p n) t y) atTop (𝓝 (θ t y))) ∧
      (∀ t y, deriv (fun s => θ s y) t = c₀ t y / 2 - (extendedSection.symm ⇑(d₀ t)).1 y) ∧
      ∀ k t y, Tendsto (fun n => frameDeriv e.toFun k (coclosedPhase κ (c n) (p n) t) y) atTop
        (𝓝 (frameDeriv e.toFun k (θ t) y)) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨L, hL, hLu⟩ := exists_valueMap hj
  have h1 : hT.IsScaleBounded 2 2 κ :=
    (hT.isScaleBounded_id (Nat.le_succ 2)).comp (hκ.isScaleBounded 2)
  have h2 : hT.IsScaleBounded 2 2 (freeOperator hn ∘ₗ κ) :=
    (hT.isScaleBounded_self 2).comp (hκ.isScaleBounded 2)
  let A : SpinorPair →L[ℝ] ℝ := .fst ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ]) ∘L
    (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])
  let B (k : Fin 3) : SpinorPair →L[ℝ] ℝ := .proj k ∘L .fst ℝ (Fin 3 → ℝ) ℍ[ℝ] ∘L
    .snd ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ]) ∘L
      (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])
  have hA (v : FrameFields e.isFrame SpinorPair) (y : Y) :
      (extendedSection.symm ⇑v).1 y = A (v y) := rfl
  have hθ (n : ℕ) := hκ.contMDiff_coclosedPhase (hc n) hu hu0 (hp n)
  have hsp (n : ℕ) (t : ℝ) (k : Fin 3) (y : Y) :
      frameDeriv e.toFun k (coclosedPhase κ (c n) (p n) t) y =
        -(1 / 2) * B k (freeOperator hn (κ (p n t)) y) := by
    have h3 : ⇑(κ (p n t)) = extendedSection ((extendedSection.symm ⇑(κ (p n t))).1, 0) := by
      conv_lhs => rw [← hκ.extendedFunction_apply]
      exact coe_extendedFunction (extendedSection.apply_symm_apply _).symm
    have h4 : B k (freeOperator hn (κ (p n t)) y) =
        2 * frameDeriv e.toFun k (extendedSection.symm ⇑(κ (p n t))).1 y := by
      have h5 := congrArg (fun v : Y → SpinorPair => (extendedSection.symm v).2.1 y k)
        (coe_freeOperator_function (hn := hn) h3)
      beta_reduce at h5
      rw [LinearEquiv.symm_apply_apply] at h5
      refine Eq.trans rfl (h5.trans ?_)
      simp [orbitDirection]
    have h5 := frameDeriv_fun_add e.toFun k ((contMDiff_slice (hθ n) t).mdifferentiableAt (x := y)
      (by simp)) ((isSmoothExtended_symm (κ (p n t)).contMDiff).1.mdifferentiableAt (by simp))
    rw [show (fun y => coclosedPhase κ (c n) (p n) t y + (extendedSection.symm ⇑(κ (p n t))).1 y) =
      fun _ => meanPhase e (c n) t from funext fun y => sub_add_cancel _ _,
      FrameHodge.frameDeriv_constant] at h5
    rw [h4]
    linarith
  have hpt (q : ℝ × Y) : Tendsto (fun n => coclosedPhase κ (c n) (p n) q.1 q.2) atTop
      (𝓝 (meanPhase e c₀ q.1 - A (L q.2 (SolvableOperator.scaleMap h1 (x q.1))))) := by
    have h3 : Tendsto (fun n : ℕ => (n, q.1)) atTop (atTop ×ˢ 𝓝 q.1) :=
      tendsto_id.prodMk tendsto_const_nhds
    have h4 := ((A ∘L L q.2 ∘L SolvableOperator.scaleMap h1).continuous.tendsto _).comp
      ((hpx q.1).comp h3)
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, SolvableOperator.scaleMap_embed,
      hL] at h4
    exact (((tendsto_meanPhase (e := e) (fun n => (hc n).continuous) hc₀).2 q.1).comp h3).sub h4
  have htime : TendstoLocallyUniformly
      (fun n => frameDeriv (cylinderFrame e.toFun) 0 fun q : ℝ × Y =>
        coclosedPhase κ (c n) (p n) q.1 q.2) (fun q => c₀ q.1 q.2 / 2 - A (d₀ q.1 q.2)) atTop := by
    have h3 := A.uniformContinuous.comp_tendstoLocallyUniformly (hLu hd₀ hdd)
    have h4 := (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ
      ℝ).uniformContinuous.comp_tendstoLocallyUniformly hc₀).sub h3
    refine (h4.congr fun n q => ?_).congr_right fun q => ?_
    · rw [frameDeriv_cylinderFrame_zero ((hθ n).mdifferentiableAt (by simp)), hd, hA,
        ← one_div_mul_eq_div 2 (c n q.1 q.2)]
      rfl
    · rw [← hL, ← one_div_mul_eq_div 2 (c₀ q.1 q.2)]
      rfl
  have hspace (k : Fin 3) : TendstoLocallyUniformly
      (fun n => frameDeriv (cylinderFrame e.toFun) k.succ fun q : ℝ × Y =>
        coclosedPhase κ (c n) (p n) q.1 q.2)
      (fun q => -(1 / 2) * B k (L q.2 (SolvableOperator.scaleMap h2 (x q.1)))) atTop := by
    have h3 := (-(1 / 2 : ℝ) • B k).uniformContinuous.comp_tendstoLocallyUniformly
      (hLu (v := fun n t => freeOperator hn (κ (p n t)))
        ((SolvableOperator.scaleMap h2).continuous.comp hx) fun t =>
          (((SolvableOperator.scaleMap h2).continuous.tendsto _).comp (hpx t)).congr fun k =>
            SolvableOperator.scaleMap_embed h2 _)
    refine h3.congr fun n q => ?_
    rw [frameDeriv_cylinderFrame_succ
      ((hθ n).mdifferentiableAt (by simp))]
    exact (hsp n q.1 k q.2).symm
  obtain ⟨h3, h4⟩ := contMDiff_one_of_tendsto (isLocalFrameOn_cylinderFrame e.isFrame) hθ hpt
    (g' := Fin.cons (fun q => c₀ q.1 q.2 / 2 - A (d₀ q.1 q.2))
      fun k q => -(1 / 2) * B k (L q.2 (SolvableOperator.scaleMap h2 (x q.1))))
    (Fin.cases htime hspace)
  refine ⟨fun t y => meanPhase e c₀ t - A (L y (SolvableOperator.scaleMap h1 (x t))), h3,
    fun t y => hpt (t, y), fun t y => ?_, fun k t y => ?_⟩
  · exact (frameDeriv_cylinderFrame_zero (f := e.toFun) (p := (t, y))
      (h3.mdifferentiableAt one_ne_zero)).symm.trans (h4 0 (t, y))
  · have h5 := tendstoLocallyUniformlyOn_univ.2 (hspace k) |>.tendsto_at (mem_univ (t, y))
    rw [← frameDeriv_cylinderFrame_succ (f := e.toFun) (p := (t, y))
      (h3.mdifferentiableAt one_ne_zero), h4 k.succ (t, y)]
    refine h5.congr fun n => ?_
    rw [frameDeriv_cylinderFrame_succ
      ((hθ n).mdifferentiableAt (by simp))]

/-- **Limits of approximate solutions** of the monopole equations are smooth solutions after a gauge
transformation with continuous first derivatives. -/
theorem IsExactPart.exists_isCylinderMonopole (hκ : IsExactPart hT κ) {q : Field Y → Field Y}
    (hq : IsTame e.isFrame u q) {s : ℝ} (hs : 0 ≤ s) {c : ℕ → ℝ → Y → ℝ}
    (hc : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c n p.1 p.2)
    {c₀ : ℝ → Y → ℝ}
    (hc₀ : TendstoLocallyUniformly (fun n (p : ℝ × Y) => c n p.1 p.2) (fun p => c₀ p.1 p.2) atTop)
    {z : ℕ → ℝ → Field Y} (hz : ∀ n, IsSmoothFamily (z n)) {z₀ : ℝ → Field Y}
    (hz₀ : ∀ t y, Tendsto (fun n => ((z n t).1 y, (z n t).2 y)) atTop
      (𝓝 ((z₀ t).1 y, (z₀ t).2 y))) (hne : ∃ t, (z₀ t).2 ≠ 0)
    {p ρ : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hp : ∀ n t, ⇑(p n t) = extendedSection (0, z n t)) (hρ : ∀ n t, ⇑(ρ n t) = extendedSection
      (0, gaugeVelocity e.isFrame u (c n) (z n) t + rayGradient e.isFrame u q s (z n t)))
    {x : ℝ → Completion (FrameFields e.isFrame SpinorPair)} (hx : Continuous x)
    (hpx : ∀ t, Tendsto (fun k : ℕ × ℝ => hT.embed 2 (p k.1 k.2)) (atTop ×ˢ 𝓝 t) (𝓝 (x t)))
    (hρ0 : ∀ t, Tendsto (fun k : ℕ × ℝ => hT.embed 2 (ρ k.1 k.2)) (atTop ×ˢ 𝓝 t) (𝓝 0)) :
    ∃ θ : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × Y => θ p.1 p.2) ∧
      (∀ t y, Tendsto (fun n => coclosedPhase κ (c n) (p n) t y) atTop (𝓝 (θ t y))) ∧
      IsCylinderMonopole e.isFrame u q ((⟨c₀, z₀, s⟩ : CylinderField Y).gauge e.isFrame u
        (fun t y => Complex.exp (θ t y * Complex.I)) 1) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨N, hN, h⟩ := exists_rayTerm hu hu0 (hT := hT) hq s
  choose G hG hNG using h
  let F (v : FrameFields e.isFrame SpinorPair) := G v + freeOperator hn v
  have hF (v) : ⇑(F v) = extendedSection (rayField e.isFrame u q s (extendedSection.symm ⇑v)) +
      ⇑(freeOperator hn v) := by rw [← hG]; rfl
  have hNF (n v) : N n (hT.embed (n + 2) v) = hT.embed (n + 2) (F v) := hNG v n
  obtain ⟨v, r, w, hv, hcv, hl, hr0, hws, hw', h0⟩ :=
    hκ.exists_limit hu hu0 hq hF hN hNF hc hc₀ hz hp hρ hx hpx hρ0
  have hb : hT.IsScaleBounded 2 2 κ :=
    (hT.isScaleBounded_id (Nat.le_succ 2)).comp (hκ.isScaleBounded 2)
  have hps (n : ℕ) : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p n t) := by
    simp only [hp]
    exact isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hz n⟩
  obtain ⟨θ, hθ, hθl, hθt, hθs⟩ := hκ.exists_phase hu hu0 hc hc₀ hps hx hpx
    (d := fun n t => κ (r n t - F (v n t))) (d₀ := fun t => -κ (F (w t))) (fun n t y => by
      have h1 := congrArg (fun v : Y → SpinorPair => (extendedSection.symm v).1 y) (hcv n t)
      simp only [LinearEquiv.symm_apply_apply] at h1
      linarith) (by
      simp only [map_neg, ← SolvableOperator.scaleMap_embed hb, ← hNF 0]
      exact ((SolvableOperator.scaleMap hb).continuous.comp
        ((hN 0).continuous.comp (hws 2).continuous)).neg) (fun t => by
      simp only [map_neg, map_sub, ← SolvableOperator.scaleMap_embed hb, ← hNF 0]
      have h1 := (((SolvableOperator.scaleMap hb).continuous.tendsto _).comp (hr0 t)).sub
        (((SolvableOperator.scaleMap hb).continuous.comp (hN 0).continuous).tendsto _ |>.comp
          (hl t))
      rw [map_zero, zero_sub] at h1
      exact h1)
  refine ⟨θ, hθ, hθl, ?_⟩
  obtain ⟨L, hL, -⟩ := exists_valueMap hj
  have hE (s a : ℝ) : ((Complex.exp (s * Complex.I))⁻¹ *
      (a • (Complex.I * Complex.exp (s * Complex.I)))).im = a := by
    rw [mul_smul_comm, mul_left_comm, inv_mul_cancel₀ (Complex.exp_ne_zero _)]
    simp
  -- the slices of the limit
  have hW (t : ℝ) : (extendedSection.symm ⇑(w t)).2 =
      gaugeField e.isFrame u (fun y => Complex.exp (θ t y * Complex.I)) (z₀ t) := by
    have hv' (y : Y) : Tendsto (fun n => v n t y) atTop (𝓝 (w t y)) := by
      have h1 := ((L y).continuous.tendsto _).comp
        ((hl t).comp (tendsto_id.prodMk (tendsto_const_nhds (x := t))))
      simpa only [Function.comp_def, hL, id_eq] using h1
    refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · have h1 : Tendsto (fun n => (extendedSection.symm ⇑(v n t)).2.1 y k) atTop
          (𝓝 ((extendedSection.symm ⇑(w t)).2.1 y k)) :=
        ((show Continuous fun v : SpinorPair => (extendedValue.symm v).2.1 k by fun_prop).tendsto
          _).comp (hv' y)
      have h2 (n : ℕ) : (extendedSection.symm ⇑(v n t)).2.1 y k =
          (z n t).1 y k - 2 * frameDeriv e.toFun k (coclosedPhase κ (c n) (p n) t) y := by
        rw [hv, LinearEquiv.symm_apply_apply, gaugeField_exp_fst
          (contMDiff_slice (hκ.contMDiff_coclosedPhase (hc n) hu hu0 (hps n)) t)]
      simp only [h2] at h1
      refine (tendsto_nhds_unique h1 ((tendsto_pi_nhds.1 (hz₀ t y).fst_nhds k).sub
        ((hθs k t y).const_mul 2))).trans ?_
      have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (θ t) y :=
        (hθ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt one_ne_zero
      simp only [gaugeField, SeibergWitten.frameDeriv_expI h3, hE]
    · have h1 : Tendsto (fun n => (extendedSection.symm ⇑(v n t)).2.2 y) atTop
          (𝓝 ((extendedSection.symm ⇑(w t)).2.2 y)) :=
        ((show Continuous fun v : SpinorPair => (extendedValue.symm v).2.2 by fun_prop).tendsto
          _).comp (hv' y)
      have h2 : Continuous fun a : ℝ × ℍ[ℝ] =>
          spinorSMul (direction e.isFrame u y) (Complex.exp (a.1 * Complex.I)) a.2 := by
        exact continuous_snd.mul ((Quaternion.continuous_coe.comp (by fun_prop)).sub (by fun_prop))
      simp only [hv, LinearEquiv.symm_apply_apply] at h1
      exact tendsto_nhds_unique h1 ((h2.tendsto _).comp ((hθl t y).prodMk_nhds (hz₀ t y).snd_nhds))
  have hne' : ∃ t, (extendedSection.symm ⇑(w t)).2.2 ≠ 0 := by
    obtain ⟨t, ht⟩ := hne
    refine ⟨t, fun h => ht (funext fun y => norm_eq_zero.1 ?_)⟩
    have h1 := congrFun ((congrArg Prod.snd (hW t)).symm.trans h) y
    rw [← SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y))
      (Complex.norm_exp_ofReal_mul_I (θ t y))]
    exact norm_eq_zero.2 h1
  have hP := hκ.isCylinderMonopole hu hu0 hs hF hN hNF hws hw' (fun t => (h0 t).1)
    (fun t => (h0 t).2) hne'
  refine cast (congrArg _ (CylinderField.ext (funext fun t => funext fun y => ?_)
    (funext fun t => ?_) ?_)) hP
  · have h1 : DifferentiableAt ℝ (fun s => θ s y) t :=
      (hθ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable one_ne_zero t
    have h2 : deriv (fun s => Complex.exp (θ s y * Complex.I)) t =
        deriv (fun s => θ s y) t • (Complex.I * Complex.exp (θ t y * Complex.I)) :=
      (h1.hasDerivAt.ofReal_comp.mul_const Complex.I).cexp.deriv.trans (by
        rw [Complex.real_smul]
        ring)
    have h3 : (extendedSection.symm ⇑(-κ (F (w t)))).1 y =
        -(extendedSection.symm ⇑(κ (F (w t)))).1 y := by
      rw [← zero_sub, FrameFields.coe_sub, FrameFields.coe_zero, zero_sub, map_neg]
      rfl
    simp only [CylinderField.gauge, h2, hE, hθt, h3]
    ring
  · exact (hW t).trans (by simp [CylinderField.gauge])
  · simp [CylinderField.gauge]

end MonopoleFloer
