/-
The growth of the function and the form of a path in Coulomb gauge.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.SlowCoordinates
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombGauge
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.MonopoleFloer.Limits.Triples
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate

/-!
# The function and the form in Coulomb gauge

Along a path in Coulomb gauge the function and the one-form solve a linear equation, up to the
velocity of the form and the curvature.  So they are bounded by the form before the change of the
gauge, and they grow at most linearly.

## Main results

* `MonopoleFloer.exists_formTerm`: the equation.
* `MonopoleFloer.exists_eq_const_of_freeOperator_eq_zero`: the kernel of the linear operator.
* `MonopoleFloer.exists_norm_le_add`: the bounds.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder (IsSolution cut_apply sum_inner_sq_le)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction spinorSMul contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- If the gauge condition holds, the function and the form solve the linear equation up to a term
without derivatives of the form. -/
theorem exists_formTerm (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) {I : Set ℝ}
    {ξ : ℝ → Y → ℝ} {b g : ℝ → Y → Fin 3 → ℝ}
    (hξ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ξ p.1 p.2)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => b p.1 p.2)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => g p.1 p.2)
    (h1 : ∀ t ∈ I, ∀ y, HasDerivAt (fun s => ξ s y) (-orbitAdjoint e.isFrame u 0 (b t, 0) y) t)
    (h2 : ∀ t ∈ I, ∀ y, HasDerivAt (fun s => b s y)
      (fun k => g t y k + 2 * frameDeriv e.toFun k (ξ t) y) t) :
    ∃ r f : ℝ → FrameFields e.isFrame SpinorPair,
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(r t)) ∧
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(f t)) ∧
      (∀ t, ⇑(r t) = extendedSection (ξ t, b t, 0)) ∧
      (∀ t ∈ I, ∀ y, HasDerivAt (fun s => r s y) ((freeOperator hn (r t) + f t) y) t) ∧
      ∀ t, ‖f t‖ ^ 2 ≤ ∫ y, ∑ k, g t y k ^ 2 ∂frameVolume e.toFun +
        ∫ y, ∑ k, starCurvature e.isFrame u (b t) y k ^ 2 ∂frameVolume e.toFun +
          ∫ y, ∑ k, starCurvature e.isFrame u 0 y k ^ 2 ∂frameVolume e.toFun := by
  have hS {z : ℝ → Field Y} (hz : IsSmoothFamily z) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => starCurvature e.isFrame u (z p.1).1 p.2 :=
    contMDiff_pi_space.2 fun k => contMDiff_starCurvature_family e.isFrame hn hz k
  have hSb := hS (z := fun t => (b t, 0)) ⟨hb, contMDiff_const⟩
  have hS0 := hS (z := fun _ => 0) ⟨contMDiff_const, contMDiff_const⟩
  let K (t : ℝ) (y : Y) (k : Fin 3) : ℝ :=
    g t y k + (starCurvature e.isFrame u (b t) y k - starCurvature e.isFrame u 0 y k)
  have hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => K p.1 p.2 :=
    hg.add (hSb.sub hS0)
  have hr : FarTopology.InstantonClosed.IsSmoothFamily fun t =>
      extendedSection (ξ t, b t, (0 : Y → ℍ[ℝ])) :=
    isSmoothFamily_extendedSection_iff.2 ⟨hξ, hb, contMDiff_const⟩
  have hf : FarTopology.InstantonClosed.IsSmoothFamily fun t =>
      extendedSection ((0 : Y → ℝ), K t, (0 : Y → ℍ[ℝ])) :=
    isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hK, contMDiff_const⟩
  refine ⟨fun t => .mk e.isFrame _ (contMDiff_slice hr t), fun t => .mk e.isFrame _
    (contMDiff_slice hf t), hr, hf, fun t => rfl, fun t ht y => ?_, fun t => ?_⟩
  · refine ((extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).hasFDerivAt.comp_hasDerivAt t
      ((h1 t ht y).prodMk ((h2 t ht y).prodMk (hasDerivAt_const t 0)))).congr_deriv ?_
    have h3 := coe_freeOperator hn (v := .mk e.isFrame _ (contMDiff_slice hr t)) rfl
    have h4 := fieldDerivative_gradient_zero (he := e.isFrame) (u := u) (h := (b t, 0))
      ⟨contMDiff_slice hb t, contMDiff_const⟩
    have h5 : (FrameFields.mk e.isFrame _ (contMDiff_slice hf t)) y =
        extendedSection (0, K t, 0) y := rfl
    rw [FrameFields.coe_add, Pi.add_apply, h3, h5, ← map_neg, ← Pi.add_apply, ← map_add,
      extendedSection_eq]
    refine congrArg extendedValue (Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_))
    · simp [pairHessian]
    · simp [pairHessian, h4, orbitDirection, K, gradient, quadraticPart]
      ring
    · have h6 (a : Y → Fin 3 → ℝ) : diracOperator e.isFrame u a 0 y = 0 := by
        have h7 := diracOperator_smul (he := e.isFrame) (u := u) a 0 (φ := 0) contMDiff_const y
        rwa [zero_smul, zero_smul] at h7
      simp [pairHessian, h4, orbitDirection, gradient, quadraticPart, spinorSMul, h6]
  · rw [norm_sq_extendedSection (x := (0, K t, 0)) rfl]
    have hi {F : ℝ → Y → Fin 3 → ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
        fun p : ℝ × Y => F p.1 p.2) : Integrable (fun y => ∑ k, F t y k ^ 2)
          (frameVolume e.toFun) :=
      integrable_frameVolume e.isFrame (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp (contMDiff_slice hF t).continuous).pow 2)
    have h3 := hi (F := fun t => starCurvature e.isFrame u (b t)) hSb
    have h4 := hi (F := fun _ => starCurvature e.isFrame u 0) hS0
    have h5 : Integrable (fun y => ∑ k, g t y k ^ 2 + ∑ k, starCurvature e.isFrame u (b t) y k ^ 2)
      (frameVolume e.toFun) := (hi hg).add h3
    rw [← integral_add (hi hg) h3, ← integral_add h5 h4]
    refine integral_mono ?_ (h5.add h4) fun y => ?_
    · simpa using (hi hK).const_mul (1 / 4)
    · have h6 : ∑ k, K t y k ^ 2 ≤ 3 * (∑ k, g t y k ^ 2 +
          ∑ k, starCurvature e.isFrame u (b t) y k ^ 2 +
            ∑ k, starCurvature e.isFrame u 0 y k ^ 2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [K]
        nlinarith [sq_nonneg (g t y k - starCurvature e.isFrame u (b t) y k),
          sq_nonneg (g t y k + starCurvature e.isFrame u 0 y k),
          sq_nonneg (starCurvature e.isFrame u (b t) y k + starCurvature e.isFrame u 0 y k)]
      have h7 : 0 ≤ ∑ k, K t y k ^ 2 := by positivity
      simp only [Pi.zero_apply, norm_zero]
      linarith

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- In the kernel of the free operator the functions are constant, and the pairs are orthogonal to
the gauge orbit. -/
theorem exists_eq_const_of_freeOperator_eq_zero [ConnectedSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    {x : FrameFields e.isFrame SpinorPair} (hx : freeOperator hn x = 0) :
    (∃ r, (extendedSection.symm ⇑x).1 = fun _ => r) ∧
      orbitAdjoint e.isFrame u 0 (extendedSection.symm ⇑x).2 = 0 := by
  have hw := isSmoothExtended_symm x.contMDiff
  have h1 := coe_freeOperator hn (extendedSection.apply_symm_apply ⇑x).symm
  rw [hx] at h1
  have h2 : pairHessian e.isFrame u (fun _ => 0) 0 (extendedSection.symm ⇑x) = 0 :=
    extendedSection.map_eq_zero_iff.1 (neg_eq_zero.1 h1.symm)
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
  refine ⟨?_, h3⟩
  have ht : IsTame e.isFrame u 0 := isTame_zero_of_frame hu hu0
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hS := isSmoothField_orbitDirection hw.1 hn h0
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 ht
  have h5 := hL.fieldInner_fieldDerivative e.isFrame (isSmoothMap_gradient hn ht.smooth) h0 hw.2 hS
  rw [fieldDerivative_gradient_orbitDirection hw.1 hu hu0 ht h0,
    show (gradient e.isFrame u 0 0).2 = 0 from
      gradient_reducible_snd hu hu0 ht contMDiff_const] at h5
  have h6 : fieldDerivative (gradient e.isFrame u 0) ![(extendedSection.symm ⇑x).2] 0 =
      -orbitDirection e.isFrame u 0 (extendedSection.symm ⇑x).1 := eq_neg_of_add_eq_zero_left h4
  refine exists_eq_const e.isFrame hw.1 (congrArg Prod.fst
    (eq_zero_of_fieldInner_self e.isFrame hS ?_))
  rw [h6] at h5
  refine neg_eq_zero.1 (Eq.trans ?_ (h5.trans ?_))
  · simp [fieldInner, ← integral_neg, add_comm]
  · simp [fieldInner, spinorSMul]

/-- **The function and the form in Coulomb gauge** are bounded by the form before the change of the
gauge, and they grow at most linearly.  The bounds depend on the velocity of the form and the
curvature. -/
theorem exists_norm_le_add [ConnectedSpace Y] (B : ℝ) : ∃ C : ℝ, ∀ (a : ℝ → Y → Fin 3 → ℝ)
    (θ : ℝ → Y → ℝ) (v : ℝ → FrameFields e.isFrame SpinorPair),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => a p.1 p.2) →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) →
    (∀ t, ∫ y, θ t y ∂frameVolume e.toFun = 0) →
    (∀ t y, iteratedDeriv 2 (fun s => θ s y) t = orbitAdjoint e.isFrame u 0
      (fun y k => a t y k - 2 * frameDeriv e.toFun k (θ t) y, 0) y) →
    (∀ t, ⇑(v t) = extendedSection (fun y => -deriv (fun s => θ s y) t,
      (fun y k => a t y k - 2 * frameDeriv e.toFun k (θ t) y, 0))) →
    (∃ b, ∀ t, ‖v t‖ ≤ b) →
    (∀ s, ∫ τ in s..(s + 1), (fieldNorm e.toFun 0 (timeDeriv 1 (fun t => (a t, 0)) τ) ^ 2 +
      fieldNorm e.toFun 0 (gradient e.isFrame u (fun _ => 0) (a τ, 0)) ^ 2) ≤ B) →
    (∀ t, ‖v t‖ ≤ fieldNorm e.toFun 0 (a t, 0) + C) ∧
      ∀ s t, ‖v t‖ ≤ ‖v s‖ + C * (1 + |t - s|) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨ι, b, f₀, lam, hb, hlam, hfin⟩ :=
    FarTopology.InstantonClosed.Cylinder.exists_eigenBasis hT.toRegularOperator
  obtain ⟨μ, hμ, hμ0⟩ : ∃ μ > 0, ∀ k, -lam k = 0 ∨ μ ≤ |-lam k| := by
    obtain ⟨F, hF⟩ := hfin 1
    have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ k ∈ F, lam k = 0 ∨ μ ≤ |lam k| := by
      refine F.eventually_all.2 fun k _ => ?_
      by_cases h0 : lam k = 0
      · exact .of_forall fun _ => .inl h0
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (abs_pos.2 h0))] with μ h
        exact .inr h.le
    obtain ⟨μ, ⟨h2, h3⟩, h4⟩ := ((h1.and (nhdsWithin_le_nhds (eventually_lt_nhds one_pos))).and
      self_mem_nhdsWithin).exists
    refine ⟨μ, h4, fun k => ?_⟩
    rw [neg_eq_zero, abs_neg]
    by_cases h5 : k ∈ F
    · exact h2 k h5
    · exact .inr (h3.le.trans (hF k h5))
  obtain ⟨C, hC⟩ := SemilinearFlow.exists_norm_le_add_mul (b := b) hμ hμ0
  set K₀ := ∫ y, ∑ k, starCurvature e.isFrame u 0 y k ^ 2 ∂frameVolume e.toFun
  set M := 1 + (B + K₀)
  refine ⟨max (C * M) (2 / (1 - Real.exp (-μ)) * M), fun a θ v ha hθ hm hθ2 hv hvb hB => ?_⟩
  set z : ℝ → Field Y := fun t => (a t, 0)
  have hz : IsSmoothFamily z := ⟨ha, contMDiff_const⟩
  let G (t : ℝ) (y : Y) : ℂ := Complex.exp (θ t y * Complex.I)
  have hθt (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t) := contMDiff_slice hθ t
  have hG (t : ℝ) : G t ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (hθt t) 1
  have hW : (fun t => gaugeField e.isFrame u (G t) (z t)) =
      fun t => (fun y k => a t y k - 2 * frameDeriv e.toFun k (θ t) y, (0 : Y → ℍ[ℝ])) := by
    funext t
    refine Prod.ext (gaugeField_exp_fst (hθt t) (z t)) ?_
    funext y
    simp [gaugeField, spinorSMul, z]
  have hWs := isSmoothFamily_gaugeField e.isFrame hu hu0 hz (G := G) ((show ContDiff ℝ ∞
    fun t : ℝ => Complex.exp (t * Complex.I) from (Complex.ofRealCLM.contDiff.mul
      contDiff_const).cexp).comp_contMDiff hθ) fun t y => Complex.norm_exp_ofReal_mul_I _
  have hW1 := timeDeriv_gaugeField_exp e.isFrame (u := u) hu0 hθ hz
  rw [hW] at hWs hW1
  have h1 (t : ℝ) (y : Y) : HasDerivAt (fun s => -deriv (fun s => θ s y) s) (-orbitAdjoint e.isFrame
      u 0 (fun y k => a t y k - 2 * frameDeriv e.toFun k (θ t) y, 0) y) t := by
    have h2 : ContDiff ℝ ∞ fun s => θ s y :=
      (hθ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    rw [← hθ2, iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiff_infty_iff_deriv.1 h2).2.differentiable (by simp) t).hasDerivAt.neg
  obtain ⟨r, f, hr, hf, hrv, hrd, hfn⟩ := exists_formTerm (I := univ) hn
    (ξ := fun t y => -deriv (fun s => θ s y) t) (g := fun t => (timeDeriv 1 z t).1)
    (FarTopology.InstantonClosed.contMDiff_timeDeriv hθ).neg hWs.1 (isSmoothFamily_timeDeriv hz 1).1
    (fun t _ y => h1 t y) fun t _ y => (hasDerivAt_timeDeriv hWs t y).1.congr_deriv (by
      funext k
      rw [hW1]
      simp [turnField, orbitDirection])
  have h0 (x : FrameFields e.isFrame SpinorPair) : ‖hT.embed 0 x‖ = ‖x‖ := Completion.norm_coe x
  have h4 (k : ι) (x : FrameFields e.isFrame SpinorPair) : ⟪b k, hT.embed 0 x⟫ = ⟪f₀ k, x⟫ := by
    rw [← hb]
    exact Completion.inner_coe _ _
  have h5 : r = v := funext fun t => FrameFields.ext' ((hrv t).trans (hv t).symm)
  have hsol : IsSolution b (fun k => -lam k) (fun t => hT.embed 0 (f t))
      fun t => hT.embed 0 (v t) := fun k t => by
    have h3 := (hasDerivAt_const t (b k)).inner ℝ
      (hj.hasDerivAt_embed hr (v := freeOperator hn (r t) + f t) (hrd t trivial) 0)
    simp only [h4, inner_zero_left, add_zero, h5] at h3 ⊢
    refine h3.congr_deriv ?_
    rw [inner_add_right, ← hT.isSymmetric, hlam, real_inner_smul_left]
    ring
  have hwin (s : ℝ) : ∫ τ in s..(s + 1), ‖hT.embed 0 (f τ)‖ ≤ M := by
    let E (τ : ℝ) : ℝ := fieldNorm e.toFun 0 (timeDeriv 1 z τ) ^ 2 +
      fieldNorm e.toFun 0 (gradient e.isFrame u (fun _ => 0) (z τ)) ^ 2
    have hgz := isSmoothFamily_gradient e.isFrame hn hz
    have hz1 := isSmoothFamily_timeDeriv hz 1
    have hE : Continuous E := ((continuous_fieldNorm_family e.isFrame hz1 0).pow 2).add
      ((continuous_fieldNorm_family e.isFrame hgz 0).pow 2)
    have h3 (τ : ℝ) : ‖f τ‖ ^ 2 ≤ E τ + K₀ := by
      have h4 := congrArg Prod.fst (gradient_gaugeField_of_equivariant hu0 hn (hG τ)
        (q := fun _ => 0) (isSmoothField_slice hz τ)
          (Prod.ext rfl (funext fun y => (zero_mul _).symm)))
      rw [congrFun hW τ] at h4
      have h5 (y : Y) (k : Fin 3) : starCurvature e.isFrame u
          (fun y k => a τ y k - 2 * frameDeriv e.toFun k (θ τ) y) y k =
            (gradient e.isFrame u (fun _ => 0) (z τ)).1 y k := by
        simpa [gradient, turnField, SeibergWitten.im_quadratic_eq_cliffordCLM, z] using
          congrFun (congrFun h4 y) k
      have hc {x : Field Y} (hx : IsSmoothField x) : Continuous fun y => ∑ k, x.1 y k ^ 2 :=
        continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hx.1.continuous).pow 2
      have hi {F : Y → ℝ} (hF : Continuous F) := integrable_frameVolume e.isFrame hF
      have h6 {x : Field Y} (hx : IsSmoothField x) :
          ∫ y, ∑ k, x.1 y k ^ 2 ∂frameVolume e.toFun ≤ fieldNorm e.toFun 0 x ^ 2 := by
        rw [fieldNorm_zero_sq]
        exact integral_mono (hi (hc hx)) (hi ((hx.2.continuous.norm.pow 2).add (hc hx)))
          fun y => le_add_of_nonneg_left (sq_nonneg _)
      have h7 := isSmoothField_slice hz1 τ
      have h8 := isSmoothField_slice hgz τ
      have h9 := hfn τ
      simp only [h5] at h9
      linarith [h6 h7, h6 h8]
    have hfc : Continuous fun τ => ‖hT.embed 0 (f τ)‖ := (hj.continuous_embed hf 0).norm
    have h4 : ∫ τ in s..(s + 1), ‖hT.embed 0 (f τ)‖ ≤ ∫ τ in s..(s + 1), (1 + K₀ + E τ) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hfc.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun τ _ => ?_
      rw [h0]
      nlinarith [h3 τ, sq_nonneg (‖f τ‖ - 1), norm_nonneg (f τ)]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hE.intervalIntegrable _ _),
      intervalIntegral.integral_const] at h4
    have h5 := hB s
    simp only [add_sub_cancel_left, one_smul] at h4
    linarith
  have hfc := hj.continuous_embed hf 0
  obtain ⟨b₀, hb₀⟩ := hvb
  refine ⟨fun t => ?_, fun s t => ?_⟩
  · let p : FrameFields e.isFrame SpinorPair := pairSection e.isFrame (isSmoothField_slice hz t)
    have h6 (k : ι) (hk : lam k = 0) : ⟪f₀ k, v t⟫ = ⟪f₀ k, p⟫ := by
      obtain ⟨⟨r, hr⟩, h7⟩ := exists_eq_const_of_freeOperator_eq_zero hu hu0 hn (x := f₀ k)
        (by rw [hlam, hk, zero_smul])
      have hh := (isSmoothExtended_symm (f₀ k).contMDiff).2
      have h8 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
      have hO := isSmoothField_orbitDirection (hθt t) hn h8
      have h9 : (fun y k => a t y k - 2 * frameDeriv e.toFun k (θ t) y, 0) =
          z t + orbitDirection e.isFrame u 0 (θ t) := by
        refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
        · simp [orbitDirection, z]
          ring
        · simp [orbitDirection, z, spinorSMul]
      have h10 := hasDerivAt_integral e.isFrame hθ t
      simp only [hm] at h10
      rw [real_inner_comm, real_inner_comm p, inner_eq_integral_add (hv t),
        inner_eq_integral_add (a := (0, z t)) rfl, h9, fieldInner_add_left e.isFrame
          (isSmoothField_slice hz t) hO hh, fieldInner_orbitDirection hn h8 hh (hθt t), h7, hr]
      simp [integral_mul_const, integral_neg, h10.unique (hasDerivAt_const t (0 : ℝ))]
    have h7 : ‖p‖ ≤ fieldNorm e.toFun 0 (a t, 0) := by
      refine norm_le_fieldNorm_of_le (x := (0, z t)) rfl (isSmoothField_slice hz t) fun y => ?_
      simp only [Pi.zero_apply, z]
      nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (a t y k)]
    have h8 := SemilinearFlow.norm_le_windows_add hμ hfc hsol (by simpa only [h0] using hb₀)
      (M := M) (t := t) (D := fieldNorm e.toFun 0 (a t, 0)) le_rfl hwin fun F hF => by
        refine le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) ((h0 p).trans_le h7)
        rw [cut_apply, SemilinearFlow.norm_sq_sum_smul]
        refine (Finset.sum_congr rfl fun k hk => ?_).trans_le
          (sum_inner_sq_le (b := b) F (hT.embed 0 p))
        rw [h4, h4, h6 k (neg_eq_zero.1 ((hμ0 k).resolve_right (hF k hk).not_ge))]
    simp only [h0, mul_zero, Real.exp_zero, one_mul, sub_zero, add_zero,
      intervalIntegral.integral_same] at h8
    rw [add_comm]
    exact h8.trans (add_le_add_left (le_max_right _ _) _)
  · have h2 := hC _ _ hfc hsol ⟨b₀, by simpa only [h0] using hb₀⟩ M hwin s t
    simp only [h0] at h2
    exact h2.trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) _)

end MonopoleFloer
