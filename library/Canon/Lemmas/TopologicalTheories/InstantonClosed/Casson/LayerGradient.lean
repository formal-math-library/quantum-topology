/-
Cylinder data of layers and their gradients.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerVolume
import Canon.Lemmas.InstantonFloer.Closed.HolonomyGradient
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The cylinder function of a layer

A layer is a positively oriented embedded solid torus.  Its cylinder data take the real part of
the holonomy against a fixed density of the disc.  Any gradient of this function vanishes off the
layer, and at the point of coordinates `t` it is the density over the Jacobian, times the
coefficients of `∂τ`, times the imaginary part of the holonomy based at the point.

## Main definitions

* `FarTopology.InstantonClosed.Casson.IsLayer`, `IsLayer.datum`: layers and their cylinder data.
* `FarTopology.InstantonClosed.Casson.layerHolonomy`: the holonomy based at a point.

## Main results

* `FarTopology.InstantonClosed.Casson.IsLayer.gradient_eq_zero`, `IsLayer.gradient_apply`.
-/

noncomputable section

open InstantonFloer.Closed MeasureTheory Metric Set Filter
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- A layer: a positively oriented embedded solid torus, as a periodic map of time and disc. -/
structure IsLayer (φ : ℝ × EuclideanSpace ℝ (Fin 2) → M) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ
  /-- The loops are closed. -/
  periodic : ∀ y, Function.Periodic (fun τ => φ (τ, y)) (2 * Real.pi)
  /-- Over the disc it is injective up to the period. -/
  injective : ∀ t t' : ℝ × EuclideanSpace ℝ (Fin 2), ‖t.2‖ ≤ 1 → ‖t'.2‖ ≤ 1 → φ t = φ t' →
    t.2 = t'.2 ∧ ∃ k : ℤ, t'.1 = t.1 + k * (2 * Real.pi)
  /-- Over the disc time and disc are positive in the frame. -/
  jacobian_pos : ∀ t : ℝ × EuclideanSpace ℝ (Fin 2), ‖t.2‖ ≤ 1 → 0 < layerJacobian e φ t

/-- The bump of the layers. -/
def layerBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The density of the layers: of integral one, supported in the disc of radius `1/2`. -/
def layerDensity : EuclideanSpace ℝ (Fin 2) → ℝ :=
  layerBump.normed volume

/-- The density is smooth. -/
theorem contDiff_layerDensity : ContDiff ℝ ∞ layerDensity :=
  layerBump.contDiff_normed

/-- The density vanishes outside the disc of radius `1/2`. -/
theorem layerDensity_eq_zero {y : EuclideanSpace ℝ (Fin 2)} (hy : 1 / 2 ≤ ‖y‖) :
    layerDensity y = 0 := by
  by_contra h
  have h1 : y ∈ Function.support (layerBump.normed volume) := h
  rw [layerBump.support_normed_eq, mem_ball_zero_iff] at h1
  exact absurd hy (not_le.2 h1)

/-- The holonomy around the loop through the point `t`, based there. -/
def layerHolonomy (φ : ℝ × EuclideanSpace ℝ (Fin 2) → M) (A : Form M)
    (t : ℝ × EuclideanSpace ℝ (Fin 2)) : ℍ[ℝ] :=
  holonomy e A fun r => φ (t.1 + r, t.2)

variable {e} {φ : ℝ × EuclideanSpace ℝ (Fin 2) → M} {A ν : Form M}

/-- The value of a form on the velocity of a curve through a map is the pull-back of the form on
the velocity of the curve. -/
theorem alongCurve_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {q : P → M}
    (hq : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ q) {c : ℝ → P} {c' : P} {σ : ℝ} (hc : HasDerivAt c c' σ) :
    alongCurve e A (q ∘ c) σ = layerPullback e q A (c σ) c' := by
  have h : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (q ∘ c) σ (1 : ℝ) = mfderiv 𝓘(ℝ, P) (𝓡 3) q (c σ) c' := by
    have h1 := mfderiv_comp σ (g := q) (f := c) ((hq (c σ)).mdifferentiableAt (by simp))
      hc.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hc.hasFDerivAt.fderiv] at h1
    refine (congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).trans ?_
    exact congrArg (mfderiv 𝓘(ℝ, P) (𝓡 3) q (c σ)) (one_smul ℝ _)
  simp only [alongCurve, layerPullback, layerCoeff, h, Function.comp_apply]

variable (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
  (hper : ∀ y, Function.Periodic (fun τ => φ (τ, y)) (2 * Real.pi)) (hA : IsConnection A)
include hs hA

/-- The holonomy based at a point, from the transports from the time `0`. -/
theorem layerHolonomy_eq (L : ℝ) (t : ℝ × EuclideanSpace ℝ (Fin 2)) :
    layerHolonomy e φ A t =
      LinearTransport.transport L (loopPullback e φ A) (t.1 + 2 * Real.pi, t.2) *
          star (LinearTransport.transport L (loopPullback e φ A) t) := by
  obtain ⟨τ, y⟩ := t
  set T := LinearTransport.transport L (loopPullback e φ A)
  have hc := contDiff_loopPullback e hs hA
  have hr := re_loopPullback e (q := φ) hA
  have hd : ∀ r, HasDerivAt (fun r' : ℝ => ((τ + r', y) : ℝ × EuclideanSpace ℝ (Fin 2)))
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) r := fun r =>
    ((hasDerivAt_id r).const_add τ).prodMk (hasDerivAt_const r y)
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 fun r : ℝ => φ (τ + r, y) :=
    (hs.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const).contMDiff).of_le (by simp)
  refine (holonomy_eq_of_isTransport e (fun a => (hA a).1.continuous) hcurve
    (u := fun r => T (τ + r, y) * star (T (τ, y))) ⟨?_, fun r _ => ?_⟩).trans rfl
  · show T (τ + 0, y) * star (T (τ, y)) = 1
    rw [add_zero]
    exact (LinearTransport.star_mul_self_of_norm_eq_one
      (LinearTransport.norm_transport L hc hr _)).2
  · have h1 : alongCurve e A (fun r' => φ (τ + r', y)) r = loopPullback e φ A (τ + r, y) :=
      alongCurve_comp hs (hd r)
    rw [h1, ← mul_assoc]
    exact (((LinearTransport.hasDerivAt_transport L hc (τ + r) y).comp_const_add τ r
      ).mul_const _).hasDerivWithinAt

/-- The holonomy based at a point is smooth. -/
theorem contDiff_layerHolonomy : ContDiff ℝ ∞ (layerHolonomy e φ A) := by
  have hT := LinearTransport.contDiff_transport 0 (contDiff_loopPullback e hs hA)
  rw [funext (layerHolonomy_eq hs hA 0)]
  exact (hT.comp (by fun_prop)).mul (LinearTransport.contDiff_quaternion_star.comp hT)

omit hs hA in
include hper in
/-- The holonomy based at a point is periodic in the time. -/
theorem layerHolonomy_periodic (t : ℝ × EuclideanSpace ℝ (Fin 2)) :
    layerHolonomy e φ A (t.1 + 2 * Real.pi, t.2) = layerHolonomy e φ A t := by
  simp only [layerHolonomy, add_right_comm t.1 (2 * Real.pi)]
  exact congrArg _ (funext fun r => hper t.2 (t.1 + r))

omit hA hs in
/-- Pairs with the imaginary part of a conjugate. -/
theorem re_conj_of_norm_eq_one {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (w : ℍ[ℝ]) :
    (g * w * star g).re = w.re := by
  have hre : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q => by simp; ring
  rw [hre, ← mul_assoc, (LinearTransport.star_mul_self_of_norm_eq_one hg).1, one_mul]

omit hA hs

variable (hφ : IsLayer e φ)
include hφ

/-- The differential of a layer is injective over the disc. -/
theorem IsLayer.injective_mfderiv {t : ℝ × EuclideanSpace ℝ (Fin 2)} (ht : ‖t.2‖ ≤ 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ t) := by
  let G : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ t
  refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun v (hv : G v = 0) => ?_)
  let C : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := fun a =>
    (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ from e.isFrame.coeff a (φ t)).comp G.toLinearMap
  have hdec : v = v.1 • layerVec 0 + v.2 0 • layerVec 1 + v.2 1 • layerVec 2 := by
    refine Prod.ext (by simp [layerVec]) ?_
    ext j
    fin_cases j <;> simp [layerVec]
  have hC : ∀ a, C a v = 0 := fun a => by
    show (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ from e.isFrame.coeff a (φ t)) (G v) = 0
    rw [hv, map_zero]
  have hr : Matrix.mulVec (Matrix.of fun a i => layerCoeff e φ t (layerVec i) a)
      ![v.1, v.2 0, v.2 1] = 0 := funext fun a => by
    have h := hC a
    rw [hdec, map_add, map_add, map_smul, map_smul, map_smul] at h
    simp only [smul_eq_mul] at h
    show dotProduct (fun i => C a (layerVec i)) ![v.1, v.2 0, v.2 1] = 0
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero (hφ.jacobian_pos t ht).ne' hr
  rw [hdec, show v.1 = 0 from congrFun h0 0, show v.2 0 = 0 from congrFun h0 1,
    show v.2 1 = 0 from congrFun h0 2]
  simp
  rfl

omit hφ in
/-- The real part is the pairing with one. -/
theorem re_apply_zero_eq : (fun w : Fin 1 → ℍ[ℝ] => (w 0).re) =
    ⇑((innerSL ℝ (1 : ℍ[ℝ])).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 1 => ℍ[ℝ]) 0)) :=
  funext fun w => by simp [Quaternion.inner_def]

omit hφ in
/-- The function of the data is smooth. -/
theorem contDiff_re_apply_zero : ContDiff ℝ ∞ fun w : Fin 1 → ℍ[ℝ] => (w 0).re := by
  rw [re_apply_zero_eq]
  exact ContinuousLinearMap.contDiff _

/-- The cylinder data of a layer. -/
def IsLayer.datum : CylinderData M where
  l := 1
  q := fun _ τ y => φ (τ, y)
  h := fun w => (w 0).re
  μ := layerDensity
  contMDiff_q := fun _ => hφ.contMDiff
  periodic_q := fun _ y => hφ.periodic y
  immersion_q := fun _ _ _ hy => hφ.injective_mfderiv hy
  base_q := ⟨1, one_pos, fun j j' τ y _ _ => rfl⟩
  contDiff_h := contDiff_re_apply_zero
  invariant_h := fun g w hg => re_conj_of_norm_eq_one hg (w 0)
  contDiff_μ := contDiff_layerDensity
  nonneg_μ := layerBump.nonneg_normed
  support_μ := ⟨1 / 2, by norm_num, fun _ hy => layerDensity_eq_zero hy⟩
  integral_μ := layerBump.integral_normed

/-- The weight of the data is the imaginary part of the holonomy based at the point. -/
theorem IsLayer.weight_eq (hA : IsConnection A) (L : ℝ) (t : ℝ × EuclideanSpace ℝ (Fin 2)) :
    weightFun (fun w : Fin 1 → ℍ[ℝ] => (w 0).re) 0 (loopArg e L (fun _ : Fin 1 => φ) 0 A t) =
      imPart (layerHolonomy e φ A t) := by
  obtain ⟨τ, y⟩ := t
  have hc := contDiff_loopPullback e hφ.contMDiff hA
  have hr := re_loopPullback e (q := φ) hA
  set T := fun r => LinearTransport.transport L (loopPullback e φ A) (r, y)
  have hone : ∀ U : Fin 1 → ℍ[ℝ], partialGradient (fun w : Fin 1 → ℍ[ℝ] => (w 0).re) 0 U = 1 :=
    fun U => by
    refine ext_inner_right ℝ fun v => ?_
    rw [re_apply_zero_eq, partialGradient, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.fderiv]
    simp
  have hw : weightFun (fun w : Fin 1 → ℍ[ℝ] => (w 0).re) 0
        (loopArg e L (fun _ : Fin 1 => φ) 0 A (τ, y)) =
      -imPart (T τ * (star (T (2 * Real.pi)) * partialGradient (fun w : Fin 1 → ℍ[ℝ] => (w 0).re) 0
        fun _ => T (2 * Real.pi)) * star (T τ)) := rfl
  rw [hw, hone, mul_one, layerHolonomy_eq hφ.contMDiff hA L,
    LinearTransport.transport_add_period L hc hr y
      (loopPullback_periodic e hφ.contMDiff (fun r => hφ.periodic y r) A) τ]
  simp only [T, imPart, StarMul.star_mul, star_star, mul_assoc]
  module

variable [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The derivative of the cylinder function, over any period of the time. -/
theorem IsLayer.hasDerivAt_eval (hA : IsConnection A) (τ₀ : ℝ) {b : Form M} (hb : IsConnection b) :
    HasDerivAt (fun s : ℝ => hφ.datum.eval e (A + s • b))
      (∫ y, layerDensity y * ∫ τ in τ₀..τ₀ + 2 * Real.pi,
        ⟪imPart (layerHolonomy e φ A (τ, y)), loopPullback e φ b (τ, y)⟫) 0 := by
  set D := hφ.datum with hD
  set L := 2 * Real.pi
  set q : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 2) → M := fun _ => φ
  have hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k) := fun _ => hφ.contMDiff
  set h₀ : (Fin 1 → ℍ[ℝ]) → ℝ := fun w => (w 0).re
  set F : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p =>
    h₀ (loopHolonomy e L q (A + p.1 • b) p.2) * layerDensity p.2
  have hline := contDiff_loopHolonomy_line e L hq hA hb
  have hFc : ContDiff ℝ ∞ F :=
    (contDiff_re_apply_zero.comp hline).mul (contDiff_layerDensity.comp contDiff_snd)
  have hev : (fun s : ℝ => D.eval e (A + s • b)) = fun s => ∫ y, F (s, y) := funext fun s =>
    D.eval_eq_loopHolonomy e L fun a => ⟨(hA a).1.add
      ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := s)).smul (hb a).1),
      fun x => by simp [(hA a).2 x, (hb a).2 x]⟩
  rw [hev]
  refine (PlaneIntegral.hasDerivAt_integral volume hFc (isCompact_closedBall 0 1)
    (fun s y hy => by
      rw [mem_closedBall_zero_iff, not_le] at hy
      simp [F, layerDensity_eq_zero (show 1 / 2 ≤ ‖y‖ by linarith)]) 0).congr_deriv ?_
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hd : _root_.deriv (fun s : ℝ => F (s, y)) 0 =
      _root_.deriv (fun s : ℝ => h₀ (loopHolonomy e L q (A + s • b) y)) 0 * layerDensity y :=
    ((((contDiff_re_apply_zero.comp hline).comp
      (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (s, y))).differentiable (by simp)
        0).hasDerivAt.mul_const (layerDensity y)).deriv
  have hw : ∀ τ, weightFun h₀ 0 (loopArg e L q 0 A (τ, y)) =
      imPart (layerHolonomy e φ A (τ, y)) := fun τ => hφ.weight_eq hA L (τ, y)
  have hp : Function.Periodic (fun τ => ⟪imPart (layerHolonomy e φ A (τ, y)),
      loopPullback e φ b (τ, y)⟫) (2 * Real.pi) := fun τ => by
    show ⟪imPart (layerHolonomy e φ A (τ + 2 * Real.pi, y)), _⟫ = _
    rw [layerHolonomy_periodic hφ.periodic (τ, y),
      loopPullback_periodic e hφ.contMDiff (fun r => hφ.periodic y r) b τ]
  dsimp only
  rw [hd, deriv_comp_loopHolonomy e L hq (h := h₀) contDiff_re_apply_zero hA hb y, Fin.sum_univ_one,
    hp.intervalIntegral_add_eq τ₀ 0, zero_add, mul_comm]
  refine congrArg (_ * ·) (intervalIntegral.integral_congr fun τ _ => ?_)
  simp only [hw]
  rfl

variable [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- The derivative against a form in one component. -/
private theorem IsLayer.integral_test (hA : IsConnection A)
    (hν : IsGradient e (hφ.datum.eval e) A ν) {g : M → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) {p : ℍ[ℝ]} (hp : p.re = 0) (a : Fin 3) (τ₀ : ℝ) :
    ∫ x, g x * ⟪ν a x, p⟫ ∂Manifold.frameVolume e.toFun =
      ∫ y, layerDensity y * ∫ τ in τ₀..τ₀ + 2 * Real.pi,
        g (φ (τ, y)) * layerCoeff e φ (τ, y) (layerVec 0) a *
          ⟪imPart (layerHolonomy e φ A (τ, y)), p⟫ := by
  classical
  set b : Form M := fun c x => if c = a then g x • p else 0
  have hb : IsConnection b := fun c => by
    by_cases hc : c = a
    · simp only [b, if_pos hc]
      exact ⟨hg.smul contMDiff_const, fun x => by simp [hp]⟩
    · simp only [b, if_neg hc]
      exact ⟨contMDiff_const, fun x => rfl⟩
  have h := (hν.2 b hb fun c => HasCompactSupport.of_compactSpace _).unique
    (hφ.hasDerivAt_eval hA τ₀ hb)
  have hl : l2Inner e ν b = ∫ x, g x * ⟪ν a x, p⟫ ∂Manifold.frameVolume e.toFun := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [b, hc]) (by simp)]
    simp [b, real_inner_smul_right]
  rw [← hl, h]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  refine congrArg (_ * ·) (intervalIntegral.integral_congr fun τ _ => ?_)
  have e1 : loopPullback e φ b (τ, y) =
      (g (φ (τ, y)) * layerCoeff e φ (τ, y) (layerVec 0) a) • p := by
    rw [loopPullback, Finset.sum_eq_single a (fun c _ hc => by simp [b, hc]) (by simp)]
    simp only [b, if_pos, smul_smul]
    rw [mul_comm]
    rfl
  simp only [e1, real_inner_smul_right]

/-- **The gradient vanishes off the layer.** -/
theorem IsLayer.gradient_eq_zero (hA : IsConnection A)
    (hν : IsGradient e (hφ.datum.eval e) A ν) {x : M}
    (hx : x ∉ φ '' (univ ×ˢ closedBall 0 (1 / 2))) (a : Fin 3) : ν a x = 0 := by
  set K := φ '' (Icc 0 (2 * Real.pi) ×ˢ closedBall 0 (1 / 2))
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall 0 _)).image hφ.contMDiff.continuous
  have hxK : x ∉ K := fun h => hx (image_mono (prod_mono (subset_univ _) subset_rfl) h)
  have hmem : ∀ τ y, ‖y‖ ≤ 1 / 2 → φ (τ, y) ∈ K := fun τ y hy => by
    obtain ⟨τ', hτ', heq⟩ := (hφ.periodic y).exists_mem_Ico₀ Real.two_pi_pos τ
    exact ⟨(τ', y), ⟨Ico_subset_Icc_self hτ', mem_closedBall_zero_iff.2 hy⟩, heq.symm⟩
  by_contra hne
  set p := ν a x
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) x).mem_iff.1
    (hKc.isClosed.isOpen_compl.mem_nhds hxK)
  have hf0 : ∀ τ y, ‖y‖ ≤ 1 / 2 → f (φ (τ, y)) = 0 := fun τ y hy => by
    by_contra h
    exact hf (subset_tsupport _ h) (hmem τ y hy)
  have hsq : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun z => f z * f z * ⟪ν a z, p⟫ :=
    (f.contMDiff.mul f.contMDiff).mul
      ((contDiff_inner.comp_contMDiff ((hν.1 a).1.prodMk_space contMDiff_const)))
  have h := hφ.integral_test hA hν hsq ((hν.1 a).2 x) a 0
  have hzero : ∀ y, (layerDensity y * ∫ τ in (0 : ℝ)..0 + 2 * Real.pi,
      f (φ (τ, y)) * f (φ (τ, y)) * ⟪ν a (φ (τ, y)), p⟫ * layerCoeff e φ (τ, y) (layerVec 0) a *
        ⟪imPart (layerHolonomy e φ A (τ, y)), p⟫) = 0 := fun y => by
    rcases le_total ‖y‖ (1 / 2) with hy | hy
    · simp [hf0 _ y hy]
    · simp [layerDensity_eq_zero hy]
  rw [integral_congr_ae (ae_of_all _ hzero), integral_zero] at h
  have hpos : 0 < ∫ z, f z * f z * ⟪ν a z, p⟫ * ⟪ν a z, p⟫ ∂Manifold.frameVolume e.toFun := by
    have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
    have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
    have hc : Continuous fun z => f z * f z * ⟪ν a z, p⟫ * ⟪ν a z, p⟫ :=
      hsq.continuous.mul ((hν.1 a).1.continuous.inner continuous_const)
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun z => ?_) (x := x) ?_
    · rw [mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · simp [p, hne]
  exact hpos.ne' h

/-- **The gradient in the layer.** -/
theorem IsLayer.gradient_apply (hA : IsConnection A)
    (hν : IsGradient e (hφ.datum.eval e) A ν) {t : ℝ × EuclideanSpace ℝ (Fin 2)} (ht : ‖t.2‖ < 1)
    (a : Fin 3) :
    ν a (φ t) = (layerDensity t.2 / layerJacobian e φ t * layerCoeff e φ t (layerVec 0) a) •
      imPart (layerHolonomy e φ A t) := by
  obtain ⟨T, hTv, hT⟩ := exists_coordEquiv
  set τ₀ := t.1 - Real.pi
  set W : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Ioo τ₀ (τ₀ + 2 * Real.pi) ×ˢ ball 0 1 ∩
    φ ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 3)) (φ t)).source
  have hWo : IsOpen W := (isOpen_Ioo.prod isOpen_ball).inter
    ((chartAt (EuclideanSpace ℝ (Fin 3)) (φ t)).open_source.preimage hφ.contMDiff.continuous)
  have hπ := Real.pi_pos
  have htW : t ∈ W := ⟨⟨⟨by linarith, by linarith⟩, mem_ball_zero_iff.2 ht⟩,
    mem_chart_source _ _⟩
  have hWn : ∀ s ∈ W, ‖s.2‖ ≤ 1 := fun s hs => (mem_ball_zero_iff.1 hs.1.2).le
  -- in the window the layer is injective
  have hwin : ∀ s ∈ W, ∀ r : ℝ × EuclideanSpace ℝ (Fin 2),
      r.1 ∈ Icc τ₀ (τ₀ + 2 * Real.pi) → ‖r.2‖ ≤ 1 → φ s = φ r → r = s := fun s hs r hr hrn h => by
    obtain ⟨hy, k, hk⟩ := hφ.injective s r (hWn s hs) hrn h
    have h1 := hs.1.1
    have hk1 : (-1 : ℝ) < k := by nlinarith [hr.1, h1.2]
    have hk2 : (k : ℝ) < 1 := by nlinarith [hr.2, h1.1]
    obtain rfl : k = 0 := by
      have h1' : (-1 : ℤ) < k := by exact_mod_cast hk1
      have h2' : k < 1 := by exact_mod_cast hk2
      omega
    exact Prod.ext (by simpa using hk) hy.symm
  have hinj : InjOn φ W := fun s hs r hr h =>
    (hwin s hs r (Ioo_subset_Icc_self hr.1.1) (hWn r hr) h).symm
  set G : ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun s => layerJacobian e φ s • ν a (φ s) -
    (layerDensity s.2 * layerCoeff e φ s (layerVec 0) a) • imPart (layerHolonomy e φ A s)
  suffices hG : G t = 0 by
    have hJ := (hφ.jacobian_pos t ht.le).ne'
    rw [sub_eq_zero] at hG
    rw [div_mul_eq_mul_div, div_eq_inv_mul, mul_smul, ← hG, inv_smul_smul₀ hJ]
  have hJc : Continuous fun s => layerJacobian e φ s :=
    Continuous.matrix_det (continuous_matrix fun c i =>
      (contDiff_layerCoeff hφ.contMDiff (layerVec i) c).continuous)
  have hPc : Continuous fun s => imPart (layerHolonomy e φ A s) :=
    (contDiff_imPart.comp (contDiff_layerHolonomy hφ.contMDiff hA)).continuous
  have hcc : Continuous fun s => layerCoeff e φ s (layerVec 0) a :=
    (contDiff_layerCoeff hφ.contMDiff _ a).continuous
  have hμc : Continuous fun s : ℝ × EuclideanSpace ℝ (Fin 2) => layerDensity s.2 :=
    contDiff_layerDensity.continuous.comp continuous_snd
  have hνc : Continuous fun s => ν a (φ s) :=
    (hν.1 a).1.continuous.comp hφ.contMDiff.continuous
  have hGc : Continuous G := (hJc.smul hνc).sub ((hμc.mul hcc).smul hPc)
  set p := G t
  have hp : p.re = 0 := by simp [p, G, (hν.1 a).2, re_imPart]
  by_contra hne
  set V := W ∩ {s | 0 < ⟪G s, p⟫}
  have hVo : IsOpen V := hWo.inter (isOpen_lt continuous_const (hGc.inner continuous_const))
  have htV : t ∈ V := ⟨htW, show 0 < ⟪G t, p⟫ by
    rw [real_inner_self_eq_norm_sq]; positivity⟩
  have hJW : ∀ s ∈ W, layerJacobian e φ s ≠ 0 := fun s hs => (hφ.jacobian_pos s (hWn s hs)).ne'
  have hVimg : IsOpen (φ '' V) := isOpen_image_of_jacobian_ne_zero T hT hφ.contMDiff hVo
    fun s hs => hJW s hs.1
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (φ t)).mem_iff.1
    (hVimg.mem_nhds ⟨t, htV, rfl⟩)
  have hfV : ∀ z, f z ≠ 0 → z ∈ φ '' V := fun z hz => hf (subset_tsupport _ hz)
  have h := hφ.integral_test hA hν f.contMDiff hp a τ₀
  -- both sides as integrals over the piece
  have hleft : ∫ x, f x * ⟪ν a x, p⟫ ∂Manifold.frameVolume e.toFun =
      ∫ s in W, layerJacobian e φ s * (f (φ s) * ⟪ν a (φ s), p⟫) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ '' W) fun z hz => by
      rw [show f z = 0 from by_contra fun h0 => hz (image_mono inter_subset_left (hfV z h0)),
        zero_mul],
      setIntegral_image_eq T hT hφ.contMDiff hTv hWo.measurableSet hinj (x₀ := φ t)
        (g := fun z => f z * ⟪ν a z, p⟫) (by
        rintro _ ⟨s, hs, rfl⟩
        exact hs.2)
        ((f.contMDiff.continuous.mul ((hν.1 a).1.continuous.inner
          continuous_const)).aestronglyMeasurable)]
    refine setIntegral_congr_fun hWo.measurableSet fun s hs => ?_
    rw [abs_of_pos (hφ.jacobian_pos s (hWn s hs))]
  set R : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun s => layerDensity s.2 *
    (f (φ s) * layerCoeff e φ s (layerVec 0) a * ⟪imPart (layerHolonomy e φ A s), p⟫)
  have hfc : Continuous fun s => f (φ s) := f.contMDiff.continuous.comp hφ.contMDiff.continuous
  have hRc : Continuous R := hμc.mul ((hfc.mul hcc).mul (hPc.inner continuous_const))
  set S : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    Ioc τ₀ (τ₀ + 2 * Real.pi) ×ˢ closedBall 0 1
  have hright : ∫ y, layerDensity y * ∫ τ in τ₀..τ₀ + 2 * Real.pi,
      f (φ (τ, y)) * layerCoeff e φ (τ, y) (layerVec 0) a *
        ⟪imPart (layerHolonomy e φ A (τ, y)), p⟫ = ∫ s in W, R s := by
    have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_closedBall
    have hi : Integrable (S.indicator R) := (integrable_indicator_iff hS).2
      ((hRc.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall 0 1))).mono_set
          (prod_mono Ioc_subset_Icc_self subset_rfl))
    calc _ = ∫ y, ∫ τ, S.indicator R (τ, y) := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
          · rw [← intervalIntegral.integral_const_mul,
              intervalIntegral.integral_of_le (by linarith),
              ← integral_indicator measurableSet_Ioc]
            refine integral_congr_ae (ae_of_all _ fun τ => ?_)
            show _ = S.indicator R (τ, y)
            by_cases hτ : τ ∈ Ioc τ₀ (τ₀ + 2 * Real.pi)
            · rw [indicator_of_mem hτ, indicator_of_mem (show (τ, y) ∈ S from ⟨hτ, hy⟩)]
            · rw [indicator_of_notMem hτ,
                indicator_of_notMem (show (τ, y) ∉ S from fun h => hτ h.1)]
          · rw [layerDensity_eq_zero (by
              rw [mem_closedBall_zero_iff, not_le] at hy
              linarith), zero_mul]
            simp [S, hy]
      _ = ∫ s, S.indicator R s := by
          rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [Measure.volume_eq_prod] at hi)]
      _ = ∫ s in S, R s := integral_indicator hS
      _ = ∫ s in W, R s := (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS
          (fun s hs => ⟨Ioo_subset_Ioc_self hs.1.1, ball_subset_closedBall hs.1.2⟩) fun s hs => by
          by_cases h0 : f (φ s) = 0
          · simp [R, h0]
          · obtain ⟨r, hr, hrs⟩ := hfV _ h0
            exact absurd ((hwin r hr.1 s (Ioc_subset_Icc_self hs.1.1)
              (mem_closedBall_zero_iff.1 hs.1.2) hrs) ▸ hr.1) hs.2)
  rw [hleft, hright] at h
  have hWb : W ⊆ Icc τ₀ (τ₀ + 2 * Real.pi) ×ˢ closedBall 0 1 := fun s hs =>
    ⟨Ioo_subset_Icc_self hs.1.1, ball_subset_closedBall hs.1.2⟩
  have hint : ∀ {H : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}, Continuous H → IntegrableOn H W :=
    fun hH => (hH.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall 0 1))).mono_set hWb
  have hzero : ∫ s in W, f (φ s) * ⟪G s, p⟫ = 0 := by
    rw [← sub_eq_zero.2 h, ← integral_sub
      (hint (hJc.fun_mul (hfc.fun_mul (hνc.inner continuous_const)))) (hint hRc)]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp [G, R, inner_sub_left, real_inner_smul_left]
    ring
  refine (lt_irrefl (0 : ℝ)) (lt_of_lt_of_eq ?_ hzero)
  have hnn : ∀ s ∈ W, 0 ≤ f (φ s) * ⟪G s, p⟫ := fun s hs => by
    by_cases h0 : f (φ s) = 0
    · rw [h0, zero_mul]
    · obtain ⟨r, hr, hrs⟩ := hfV _ h0
      rw [← hinj hr.1 hs hrs]
      exact mul_nonneg (f.nonneg) hr.2.le
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' hWo.measurableSet).2 (ae_of_all _ hnn))
    (hint (hfc.fun_mul (hGc.inner continuous_const)))).2 ?_
  have hU : IsOpen ({s | 0 < f (φ s)} ∩ V) := (isOpen_lt continuous_const hfc).inter hVo
  refine (hU.measure_pos volume ⟨t, show 0 < f (φ t) by rw [f.eq_one]; exact one_pos, htV⟩).trans_le
    (measure_mono fun s hs => ⟨(mul_pos hs.1 hs.2.2).ne', hs.2.1⟩)

end FarTopology.InstantonClosed.Casson

end
