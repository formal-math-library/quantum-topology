/-
The meridian loop of a carried turned framing, and the parity that lets it extend.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.Extension
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.PositiveEndoLoop

/-!
# Meridian loops of carried framings

On a meridian of a new solid torus a carried framing turned by a circle-valued map is, up to a
constant, the loop of the framing along the parallel of the old solid torus, turned once on the
left and by the values of the map on the right.  So it extends over the new solid torus exactly
for one parity of the degree of the map along the parallel.

## Main results

* `Manifold3.ParallelGluing.exists_coefficientLoop`: the loop along the parallel.
* `Manifold3.ParallelGluing.exists_isTubeExtension_of_parity`: the extension.
-/

open Set Module Function Filter Metric
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Manifold3

open Manifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ

namespace KKT

/-- A periodic continuous function read on the circle by the angle is continuous. -/
theorem continuous_comp_arg {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    (hper : Function.Periodic f (2 * π)) : Continuous fun z : Circle => f (z : ℂ).arg := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  refine ((hf.continuousAt.comp (Manifold.contMDiffAt_circleSection (n := ∞) z₀).continuousAt)
    ).congr (Eventually.of_forall fun z => ?_)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
    ((Manifold.circleExp_circleSection z₀ z).trans (Circle.exp_arg z).symm)
  show f (Manifold.circleSection z₀ z) = f (z : ℂ).arg
  rw [hk]
  exact hper.int_mul k _

/-- The regluing differential has determinant one. -/
theorem det_regluingDeriv (t : ℝ) {w : ℂ} (hw : w ≠ 0) : (regluingDeriv t w).det = 1 := by
  show LinearMap.det (regluingDeriv t w : V₃ →ₗ[ℝ] V₃) = 1
  have hn : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [det_eq_det_matrix, Matrix.det_fin_three]
  simp [regluingDeriv_apply, realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two,
    realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  field_simp
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (w.re * w.re + w.im * w.im) * Real.sin_sq_add_cos_sq t + hn

/-- The regluing differential on the meridian over `0` splits off the turn. -/
theorem regluingDeriv_zero_smul {r : ℝ} (hr : 0 < r) (z : Circle) :
    regluingDeriv 0 (r • (z : ℂ)) = (axisTurn z).comp (regluingDeriv 0 (r : ℂ)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, regluingDeriv_apply, regluingDeriv_apply, axisTurn_apply,
    norm_smul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
  refine Prod.ext rfl ?_
  simp only [Complex.real_smul]
  ring

end KKT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N}

namespace ParallelGluing

open KKT

variable (G : ParallelGluing oM κ I oN) {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {U : Set M}

include G in
/-- **The loop of a framing along the parallel of an old solid torus.** -/
theorem exists_coefficientLoop (hU : IsOpen U)
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) U)
    (hpos : ∀ x ∈ U, _root_.Orientation.map (Fin (finrank ℝ E₃)) (τ x)
      ((Orientation.euclidean 3).toFun 0) = oM.toFun x)
    {c : ι} (hc : c ∈ I) {r : ℝ} (hr : 0 < r) (hκ : ∀ θ : ℝ, κ c (θ, (r : ℂ)) ∈ U) :
    ∃ A : C(Circle, posEndo), ∀ z : Circle,
      (A z : V₃ →L[ℝ] V₃) = frameCoefficient (κ c) τ ((z : ℂ).arg, (r : ℂ)) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz : Complex.exp ((Real.log r : ℝ) - (0 : ℝ) * Complex.I) = r := by
    simp [← Complex.ofReal_exp, Real.exp_log hr]
  have hdet : ∀ θ : ℝ, 0 < (frameCoefficient (κ c) τ (θ, (r : ℂ))).det := fun θ => by
    have h := G.frameCoefficient_tube τ hc 0 θ (Real.log r)
    rw [hz] at h
    have hp : 0 < (frameCoefficient (G.tube c) (G.pushFraming τ)
        (0, Complex.exp ((Real.log r : ℝ) + θ * Complex.I))).det := by
      refine det_frameCoefficient_pos (G.preserves_tube c hc _) ?_
      rw [← G.map_old c hc, hz]
      exact G.orientation_pushFraming (G.old_notMem c hc θ _ hr0) (hpos _ (hκ θ))
    rw [h] at hp
    have hmul : ∀ a b : V₃ →L[ℝ] V₃, (a.comp b).det = a.det * b.det :=
      fun a b => LinearMap.det_comp a.toLinearMap b.toLinearMap
    rwa [hmul, det_regluingDeriv _ (Complex.exp_ne_zero _), one_mul] at hp
  have hcont : Continuous fun θ : ℝ => frameCoefficient (κ c) τ (θ, (r : ℂ)) :=
    continuous_iff_continuousAt.2 fun θ => (contDiffAt_frameCoefficient hU hτ (hκ θ)
      (G.contMDiff_old c hc _) (G.bijective_mfderiv_old hc θ hr0)).continuousAt.comp
        (f := fun θ : ℝ => ((θ, (r : ℂ)) : V₃)) (Continuous.continuousAt (by fun_prop))
  have hper : Function.Periodic (fun θ : ℝ => frameCoefficient (κ c) τ (θ, (r : ℂ))) (2 * π) := by
    intro θ
    refine frameCoefficient_eq_of_mfderiv (G.bijective_mfderiv_old hc _ hr0) _ fun v => ?_
    have hs : HasFDerivAt (fun x : V₃ => (x.1 + 2 * π, x.2)) (ContinuousLinearMap.id ℝ V₃)
        (θ, (r : ℂ)) :=
      (hasFDerivAt_id _).add_const ((2 * π : ℝ), (0 : ℂ)) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [Prod.ext_iff])
    have hev : κ c ∘ (fun x : V₃ => (x.1 + 2 * π, x.2)) =ᶠ[𝓝 (θ, (r : ℂ))] κ c := by
      filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hr0] with x hx using
        G.old_periodic hc x.1 hx
    have he := congrArg (fun L : V₃ →L[ℝ] E₃ => L (frameCoefficient (κ c) τ (θ, (r : ℂ)) v))
      (hev.mfderiv_eq (I := 𝓘(ℝ, V₃)) (I' := 𝓡 3))
    have hchain : mfderiv 𝓘(ℝ, V₃) (𝓡 3) (κ c ∘ fun x : V₃ => (x.1 + 2 * π, x.2)) (θ, (r : ℂ)) =
        (mfderiv 𝓘(ℝ, V₃) (𝓡 3) (κ c) (θ + 2 * π, (r : ℂ))).comp
          (mfderiv 𝓘(ℝ, V₃) 𝓘(ℝ, V₃) (fun x : V₃ => (x.1 + 2 * π, x.2)) (θ, (r : ℂ))) :=
      mfderiv_comp _ ((G.contMDiff_old c hc).mdifferentiableAt (n := ∞) (by simp))
        hs.differentiableAt.mdifferentiableAt
    rw [hchain, mfderiv_eq_fderiv, hs.fderiv] at he
    refine he.trans ((mfderiv_frameCoefficient (G.bijective_mfderiv_old hc θ hr0) v).trans ?_)
    rw [G.old_periodic hc θ hr0]
  exact ⟨⟨fun z => ⟨_, mem_posEndo.2 (hdet (z : ℂ).arg)⟩,
    (continuous_comp_arg hcont hper).subtype_mk _⟩, fun z => rfl⟩

include G in
/-- **The parity for extension.** A framing turned by a map to the circle extends over a new
solid torus when the loop of the framing along the parallel is null-homotopic exactly if the
degree of the map there is odd. -/
theorem exists_isTubeExtension_of_parity {Φ : M → ℂ} (hU : IsOpen U)
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) U)
    (hpos : ∀ x ∈ U, _root_.Orientation.map (Fin (finrank ℝ E₃)) (τ x)
      ((Orientation.euclidean 3).toFun 0) = oM.toFun x)
    (hΦ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ U) (hΦ0 : ∀ x ∈ U, Φ x ≠ 0)
    {c : ι} (hc : c ∈ I) (hκ : ∀ θ : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → κ c (θ, z) ∈ U)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (A : C(Circle, posEndo))
    (hA : ∀ z : Circle, (A z : V₃ →L[ℝ] V₃) =
      frameCoefficient (κ c) τ ((z : ℂ).arg, ((ρ / 2 : ℝ) : ℂ)))
    (v : C(Circle, Circle))
    (hv : ∀ z : Circle, (v z : ℂ) = Φ (κ c ((z : ℂ).arg, ((ρ / 2 : ℝ) : ℂ))))
    (hparity : A.Nullhomotopic ↔ ¬ Even (Circle.degree v)) :
    ∃ F, IsTubeExtension (κ c) (turnFraming τ Φ) ρ F := by
  have hr : 0 < ρ / 2 := half_pos hρ0
  have hr0 : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hσpos : ∀ x ∈ U, _root_.Orientation.map (Fin (finrank ℝ E₃)) (turnFraming τ Φ x)
      ((Orientation.euclidean 3).toFun 0) = oM.toFun x := fun x hx =>
    orientation_turnFraming (hΦ0 x hx) (hpos x hx)
  let P : posEndo := ⟨regluingDeriv 0 ((ρ / 2 : ℝ) : ℂ), by
    rw [mem_posEndo, det_regluingDeriv _ hr0]
    exact one_pos⟩
  have hPA : (ContinuousMap.const Circle P * A).Homotopic A := by
    have h := homotopic_mul (homotopic_one_of_nullhomotopic
      (A := ContinuousMap.const Circle P) ⟨P, ContinuousMap.Homotopic.refl _⟩)
      (ContinuousMap.Homotopic.refl A)
    rwa [loop_one_mul] at h
  set L := turnMap (ContinuousMap.id Circle) * (ContinuousMap.const Circle P * A) * turnMap v
  have hL : (frameLoop L).Nullhomotopic := by
    rw [nullhomotopic_frameLoop_iff, nullhomotopic_turn_mul_turn_iff, nullhomotopic_congr hPA,
      Circle.degree_id, hparity, add_comm, Int.even_add_one]
  refine G.exists_isTubeExtension hU (isLocalFrameOn_turnFraming hτ hΦ hΦ0) hσpos hc hκ hρ0 hρ hL
    fun z => ?_
  show coefficientFrames (L z : V₃ →L[ℝ] V₃) = _
  refine congrArg coefficientFrames ?_
  have hz : Complex.exp ((Real.log ‖(ρ / 2) • (z : ℂ)‖ : ℝ) - ((0 : ℝ) : ℂ) * Complex.I) =
      ((ρ / 2 : ℝ) : ℂ) := by
    rw [norm_smul, Circle.norm_coe, Real.norm_of_nonneg hr.le, mul_one]
    simp [← Complex.ofReal_exp, Real.exp_log hr]
  show (axisTurn z).comp ((regluingDeriv 0 ((ρ / 2 : ℝ) : ℂ)).comp (A z : V₃ →L[ℝ] V₃)) *
    axisTurn (v z) = _
  rw [gluedCoefficient, hz, regluingDeriv_zero_smul hr,
    show ((ρ / 2) • (z : ℂ)).arg = (z : ℂ).arg by
      rw [Complex.real_smul, Complex.arg_real_mul _ hr],
    frameCoefficient_turnFraming (hΦ0 _ (hκ _ _ hr0 (by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le]; linarith))), hA z, hv z]
  rfl

end ParallelGluing

end Manifold3

end
