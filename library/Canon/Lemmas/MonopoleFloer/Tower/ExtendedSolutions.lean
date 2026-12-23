/-
The solutions of the linearised equation with gauge fixing over a flat connection.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TimePrimitive
import Canon.Lemmas.MonopoleFloer.Tower.ExtendedHessian
import Canon.Lemmas.MonopoleFloer.Tower.Growth
import Canon.Lemmas.MonopoleFloer.Tower.Solutions

/-!
# Solutions with gauge fixing over a flat connection

Along a path over a flat connection the solutions of the linearised equation with gauge fixing that
decay at late times and grow less than every exponential at early times are sums of two kinds: the
variations by the eigenvectors between the ends of the path, and gauge directions.  Those of the
second kind alone vanish.

## Main results

* `MonopoleFloer.HasOneZero.exists_eq_variation_add_gauge`: the solutions.
* `MonopoleFloer.HasOneZero.eq_zero_of_eq_gauge`: solutions which are gauge directions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ComplexConjugate
open Set Manifold MeasureTheory Filter Asymptotics FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)
open Manifold.FrameHodge (codifferential)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a) (F : DiracBasis he u q a) {z : ℤ →₀ ℂ} (hz : z.support.Nonempty)

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The bounds of the paths on which the operators act. -/
theorem exists_isBigO_of_mem_weightedPaths {v : ExtendedPath Y} (hv : v ∈ weightedPaths Y) :
    ∃ δ > 0, ∀ c > 0, c ≤ δ →
      (fun p : ℝ × Y => ((v p.1).1 p.2, (v p.1).2.1 p.2, (v p.1).2.2 p.2)) =O[⊤]
        fun p => Real.exp (min (-δ * p.1) (-c * p.1)) := by
  obtain ⟨-, -, ⟨δ, hδ, C, hC⟩, h0⟩ := hv
  refine ⟨δ, hδ, fun c hc hcδ => ?_⟩
  obtain ⟨D, hD⟩ := h0 c hc
  refine isBigO_top.2 ⟨max C D, fun ⟨t, y⟩ => ?_⟩
  have h1 : ‖((v t).1 y, (v t).2.1 y, (v t).2.2 y)‖ ≤
      |(v t).1 y| + ‖(v t).2.1 y‖ + ‖(v t).2.2 y‖ := by
    have h2 := abs_nonneg ((v t).1 y)
    have h3 := norm_nonneg ((v t).2.1 y)
    have h4 := norm_nonneg ((v t).2.2 y)
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩ <;> simp only [Real.norm_eq_abs] <;>
      linarith
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 t with ht | ht
  · rw [min_eq_left (by nlinarith)]
    exact h1.trans ((hC t ht y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  · rw [min_eq_right (by nlinarith)]
    exact h1.trans ((hD t ht y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- These paths grow less than every exponential at both ends. -/
theorem isBigO_of_mem_weightedPaths {v : ExtendedPath Y} (hv : v ∈ weightedPaths Y) {c : ℝ}
    (hc : 0 < c) : (fun p : ℝ × Y => ((v p.1).1 p.2, (v p.1).2.1 p.2, (v p.1).2.2 p.2)) =O[⊤]
      fun p => Real.exp (c * |p.1|) := by
  obtain ⟨δ, hδ, h1⟩ := exists_isBigO_of_mem_weightedPaths hv
  refine (h1 _ (lt_min hc hδ) (min_le_right _ _)).trans (isBigO_of_le _ fun p => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 ((min_le_right _ _).trans ?_)
  nlinarith [neg_abs_le p.1, le_abs_self p.1, min_le_left c δ, lt_min hc hδ, abs_nonneg p.1]

omit [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- A continuous function on the compact manifold is bounded on the cylinder. -/
private theorem isBigO_snd {V : Type*} [NormedAddCommGroup V] {f : Y → V} (hf : Continuous f) :
    (fun p : ℝ × Y => f p.2) =O[⊤] fun _ => (1 : ℝ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact isBigO_top.2 ⟨C, fun p => by simpa using hC p.2 (mem_univ _)⟩

omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Scalar products with a bounded path of spinors. -/
private theorem isBigO_inner {φ ψ : ℝ × Y → ℍ[ℝ]} (hφ : φ =O[⊤] fun _ => (1 : ℝ)) {E : ℝ × Y → ℝ}
    (hψ : ψ =O[⊤] E) : (fun p => ⟪φ p, ψ p⟫) =O[⊤] E :=
  (isBigO_of_le _ fun p => (norm_inner_le_norm (φ p) (ψ p)).trans (le_abs_self _)).trans
    ((hφ.norm_left.mul hψ.norm_left).congr_right fun _ => one_mul _)

include h hz in
/-- The spinors of the path are bounded. -/
theorem DiracBasis.isBigO_path :
    (fun p : ℝ × Y => (F.path z p.1).spinor p.2) =O[⊤] fun _ => (1 : ℝ) := by
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  set N : ℝ → ℝ := fun t => √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) with hN
  have h0 (t : ℝ) : 0 < N t := Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz0 t)
  have h1 (n : ℤ) (hn : n ∈ z.support) :
      (fun p : ℝ × Y => (N p.1)⁻¹ * Real.exp (-(F.value n * p.1))) =O[⊤] fun _ => (1 : ℝ) := by
    refine isBigO_top.2 ⟨‖z n‖⁻¹, fun p => ?_⟩
    have h2 : Real.exp (-(F.value n * p.1)) * ‖z n‖ ≤ N p.1 := by
      have h3 (k : ℤ) : Real.exp (-(F.value k * p.1)) * (Real.exp (-(F.value k * p.1)) *
          (conj (z k) * z k).re) = (Real.exp (-(F.value k * p.1)) * ‖z k‖) ^ 2 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        ring
      have h4 := F.integral_inner_flow h z z p.1 p.1
      simp only [h3, real_inner_self_eq_norm_sq] at h4
      exact Real.le_sqrt_of_sq_le ((Finset.single_le_sum (f := fun k =>
        (Real.exp (-(F.value k * p.1)) * ‖z k‖) ^ 2) (fun k _ => sq_nonneg _) hn).trans_eq h4.symm)
    have h3 : 0 < ‖z n‖ := norm_pos_iff.2 (Finsupp.mem_support_iff.1 hn)
    rw [norm_one, mul_one, norm_mul, norm_inv, Real.norm_of_nonneg (h0 _).le, Real.norm_of_nonneg
      (Real.exp_pos _).le, inv_mul_le_iff₀ (h0 _), ← div_eq_mul_inv, le_div_iff₀ h3]
    exact h2
  have h2 : (fun p : ℝ × Y => (F.path z p.1).spinor p.2) = fun p => ∑ n ∈ z.support,
      ((N p.1)⁻¹ * Real.exp (-(F.value n * p.1))) • F.line n (z n) p.2 := by
    funext p
    simp [DiracBasis.path, F.flow_eq, Finset.smul_sum, smul_smul, hN]
  rw [h2]
  exact IsBigO.fun_sum fun n hn => ((h1 n hn).smul
    (isBigO_snd (F.contMDiff_line h n (z n)).continuous)).congr_right fun p => mul_one _

variable {v : ExtendedPath Y} (hv : v ∈ weightedPaths Y)
  (hv0 : pathOperator he u q (F.path z) (fun _ => 0) v = 0)

include h hz hv hv0

/-- **The equations** of the three parts of a solution with gauge fixing. -/
private theorem extendedTimeDeriv_eq (t : ℝ) :
    (∀ y, deriv (fun s => (v s).1 y) t = 1 / 2 * codifferential he (fun i z => (v t).2.1 z i) y -
      ‖(F.path z t).spinor y‖ ^ 2 * ∫ x, ⟪spinorSMul (direction he u x) Complex.I
        ((F.path z t).spinor x), (v t).2.2 x⟫ ∂frameVolume e) ∧
    (∀ y k, deriv (fun s => (v s).2.1 y k) t =
      -frameCurl he (fun i z => (v t).2.1 z i) k y + 2 * frameDeriv e k (v t).1 y) ∧
    ∀ y, deriv (fun s => (v s).2.2 y) t = -(reducibleDirac he u q a (v t).2.2 y -
      rate he u q (F.path z t) • (v t).2.2 y +
      diracVariation he u q a (v t).2.1 (F.path z t).spinor y +
      (v t).1 y • spinorSMul (direction he u y) Complex.I ((F.path z t).spinor y) +
      (3 * rate he u q (F.path z t) * ∫ x, ⟪(F.path z t).spinor x, (v t).2.2 x⟫ ∂frameVolume e -
        ∫ x, ⟪(F.path z t).spinor x, diracVariation he u q a (v t).2.1 (F.path z t).spinor x⟫
          ∂frameVolume e -
        2 * ∫ x, ⟪reducibleDirac he u q a (F.path z t).spinor x, (v t).2.2 x⟫ ∂frameVolume e) •
          (F.path z t).spinor y) := by
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  have hφ : IsSmoothFunctionFamily fun t => (F.path z t).spinor :=
    (F.isSmoothTangentPath_path h hz0).1.2
  have h1 : extendedTimeDeriv v t + extendedHessian he u q (F.path z t) (v t) = 0 := by
    simpa [pathOperator, deformedHessian] using congrFun hv0 t
  have h2 := h.extendedHessian_eq (hφ.contMDiff t) (x := v t)
    ⟨hv.1.comp (contMDiff_const.prodMk contMDiff_id), isSmoothField_slice hv.2.1 t⟩
  rw [show F.path z t = ⟨a, 0, (F.path z t).spinor⟩ from rfl, h2] at h1
  have h3 := eq_neg_of_add_eq_zero_left h1
  refine ⟨fun y => ?_, fun y k => ?_, fun y => ?_⟩
  · refine (congrFun (congrArg Prod.fst h3) y).trans ?_
    simp
    ring
  · refine (congrFun (congrFun (congrArg (fun x : Extended Y => x.2.1) h3) y) k).trans ?_
    simp
    ring
  · exact congrFun (congrArg (fun x : Extended Y => x.2.2) h3) y

/-- The solutions are tangent to the boundary of the blow-up. -/
private theorem integral_inner_spinor_eq_zero (t : ℝ) :
    ∫ y, ⟪(F.path z t).spinor y, (v t).2.2 y⟫ ∂frameVolume e = 0 := by
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  have hφ : IsSmoothFunctionFamily fun t => (F.path z t).spinor :=
    (F.isSmoothTangentPath_path h hz0).1.2
  have hΦ : IsSmoothFunctionFamily fun t => (v t).2.2 := hv.2.1.2
  have hb : IsSmoothFunctionFamily fun t => (v t).2.1 := hv.2.1.1
  have hgrow (c : ℝ) (hc : 0 < c) : (fun p : ℝ × Y => ⟪(F.path z p.1).spinor p.2, (v p.1).2.2 p.2⟫)
      =O[⊤] fun p => Real.exp (c * |p.1|) :=
    isBigO_inner (F.isBigO_path h hz)
      (isBigO_of_mem_weightedPaths hv hc).prod_left_snd.prod_left_snd
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  refine F.eq_zero_of_rate h hz (r := fun t => ∫ y, ⟪(F.path z t).spinor y, (v t).2.2 y⟫
    ∂frameVolume e) (fun t => ?_) (fun c hc => (tendsto_exp_mul_integral hgrow hc).1)
      (fun c hc => (tendsto_exp_mul_integral hgrow hc).2) t
  refine (hasDerivAt_integral_inner he hφ hΦ (F.hasDerivAt_path h hz0 t) fun y =>
    (hΦ.differentiableAt y t).hasDerivAt).congr_deriv ?_
  simp only [(extendedTimeDeriv_eq h F hz hv hv0 t).2.2]
  set φ := (F.path z t).spinor
  set Φ := (v t).2.2
  set W := diracVariation he u q a (v t).2.1 φ
  set D := reducibleDirac he u q a φ with hD
  set Λ := rate he u q (F.path z t)
  have hφt : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hφ.contMDiff t
  have hΦt : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ := hΦ.contMDiff t
  have hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ W := contMDiff_diracVariation h.contMDiff_field
    h.field_ne_zero h.isTame h.contMDiff (hb.contMDiff t) hφt
  have hDs {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :=
    contMDiff_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hψ
  have hint {ψ ρ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
      (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ρ) : Integrable (fun y => ⟪ψ y, ρ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hψ.continuous.inner hρ.continuous)
  have h1 : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e = 1 := (F.isConfiguration_path h hz0 t).2.2
  have h2 := integral_inner_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
    hφt hΦt
  set κ := 3 * Λ * ∫ y, ⟪φ y, Φ y⟫ ∂frameVolume e - ∫ y, ⟪φ y, W y⟫ ∂frameVolume e -
    2 * ∫ y, ⟪D y, Φ y⟫ ∂frameVolume e with hκ
  have i1 := hint hφt (hDs hΦt)
  have i2 := (hint hφt hΦt).const_mul Λ
  have i3 := hint hφt hW
  have i4 : Integrable (fun y => κ * ‖φ y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (continuous_const.mul (hφt.continuous.norm.pow 2))
  have h3 (y : Y) : ⟪φ y, -(reducibleDirac he u q a Φ y - Λ • Φ y + W y +
      (v t).1 y • spinorSMul (direction he u y) Complex.I (φ y) + κ • φ y)⟫ =
        -(⟪φ y, reducibleDirac he u q a Φ y⟫ - Λ * ⟪φ y, Φ y⟫ + ⟪φ y, W y⟫ + κ * ‖φ y‖ ^ 2) := by
    simp only [inner_neg_right, inner_add_right, inner_sub_right, real_inner_smul_right,
      inner_spinorSMul_I, real_inner_self_eq_norm_sq, mul_zero, add_zero]
  have h4 (y : Y) : ⟪-(D y - Λ • φ y), Φ y⟫ = -(⟪D y, Φ y⟫ - Λ * ⟪φ y, Φ y⟫) := by
    simp only [inner_neg_left, inner_sub_left, real_inner_smul_left]
  simp only [h3, h4, integral_neg]
  rw [integral_sub (hint (hDs hφt) hΦt) i2, integral_add (f := fun y =>
    ⟪φ y, reducibleDirac he u q a Φ y⟫ - Λ * ⟪φ y, Φ y⟫ + ⟪φ y, W y⟫) ((i1.sub i2).add i3) i4,
    integral_add (f := fun y => ⟪φ y, reducibleDirac he u q a Φ y⟫ - Λ * ⟪φ y, Φ y⟫) (i1.sub i2) i3,
    integral_sub i1 i2, integral_const_mul, integral_const_mul, h1, ← h2, hκ]
  ring

omit h hz hv hv0 in
omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A primitive in time of a path of functions that grows slowly grows slowly. -/
private theorem isBigO_primitive {β ξ : ℝ → Y → ℝ} (hβ0 : ∀ y, β 0 y = 0)
    (hβ : ∀ t y, HasDerivAt (fun s => β s y) (ξ t y) t)
    (hξ : ∀ c > 0, (fun p : ℝ × Y => ξ p.1 p.2) =O[⊤] fun p => Real.exp (c * |p.1|)) {c : ℝ}
    (hc : 0 < c) : (fun p : ℝ × Y => β p.1 p.2) =O[⊤] fun p => Real.exp (c * |p.1|) := by
  obtain ⟨C, hC⟩ := isBigO_top.1 (hξ (c / 2) (half_pos hc))
  refine isBigO_top.2 ⟨|C| * (2 / c), fun ⟨t, y⟩ => ?_⟩
  have h1 := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => β s y) (f' := fun s => ξ s y) (C := |C| * Real.exp (c / 2 * |t|))
    (fun s _ => (hβ s y).hasDerivWithinAt) (fun s hs => ?_) left_mem_uIcc right_mem_uIcc
  · have h2 := Real.add_one_le_exp (c / 2 * |t|)
    have h3 : |t| ≤ 2 / c * Real.exp (c / 2 * |t|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    rw [hβ0, sub_zero, sub_zero] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, show c * |t| = c / 2 * |t| + c / 2 * |t| by ring,
      Real.exp_add]
    ring
  · have h2 : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hs
    refine (hC (s, y)).trans (mul_le_mul (le_abs_self C) ?_ (norm_nonneg _) (abs_nonneg C))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 (half_pos hc).le)

/-- The forms are exact. -/
private theorem exists_potential : ∃ B : ℝ → Y → ℝ, IsSmoothFunctionFamily B ∧
    (∀ c > 0, (fun p : ℝ × Y => B p.1 p.2) =O[⊤] fun p => Real.exp (c * |p.1|)) ∧
    (∀ t y, HasDerivAt (fun s => B s y) (-(v t).1 y) t) ∧
    ∀ t, (v t).2.1 = fun y k => -2 * frameDeriv e k (B t) y := by
  obtain ⟨β, hβ, hβ0, hβ'⟩ := FarTopology.InstantonClosed.exists_timePrimitive
    (f := fun t => (v t).1) hv.1 (g := fun _ => 0) contMDiff_const
  have hβs : IsSmoothFunctionFamily β := hβ
  have hb : IsSmoothFunctionFamily fun t => (v t).2.1 := hv.2.1.1
  have hbc (k : Fin 3) : IsSmoothFunctionFamily fun t y => (v t).2.1 y k :=
    hb.clm_comp (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ)
  set d : ℝ → Y → Fin 3 → ℝ := fun t y k => (v t).2.1 y k - 2 * frameDeriv e k (β t) y
  have hd : IsSmoothFunctionFamily d := contMDiff_pi_space.2 fun k => (hbc k).sub
    ((hβs.frameDeriv he k).clm_comp ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))
  have hgrad (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => frameDeriv e k (β t) y :=
    FrameHodge.contMDiff_frameDeriv_pi he (hβs.contMDiff t)
  have hcurl (t : ℝ) (y : Y) (k : Fin 3) : frameCurl he (fun i z => d t z i) k y =
      frameCurl he (fun i z => (v t).2.1 z i) k y := by
    have h1 := SeibergWitten.Cylinder.frameCurl_add_smul (he := he) (hb.contMDiff t) (hgrad t)
      (-2) k y
    rw [frameCurl_frameDeriv he (hβs.contMDiff t), mul_zero, add_zero] at h1
    rw [← h1]
    simp [d, sub_eq_add_neg]
  have hd' (t : ℝ) (y : Y) (k : Fin 3) : HasDerivAt (fun s => d s y k)
      (-frameCurl he (fun i z => d t z i) k y) t := by
    refine (((hbc k).differentiableAt y t).hasDerivAt.sub
      (((hβs.frameDeriv he k).differentiableAt y t).hasDerivAt.const_mul 2)).congr_deriv ?_
    have h1 : (fun y => deriv (fun s => β s y) t) = (v t).1 := funext fun y => (hβ' t y).deriv
    rw [(extendedTimeDeriv_eq h F hz hv hv0 t).2.1, deriv_frameDeriv hβs, h1, hcurl]
    ring
  obtain ⟨δ, hδ, hb0⟩ := exists_isBigO_of_mem_weightedPaths hv
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have h0 := frameCurl_eq_zero_of_weighted he hd (fun t y k => (hd' t y k).deriv) (η := 2 * (δ / 3))
    fun α hα => by
      set c : Y → Fin 3 → ℝ := fun y k => frameCurl he (fun i z => α z i) k y
      have hc (k : Fin 3) : Continuous fun y => c y k :=
        (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he hα) k).continuous
      have h1 (t : ℝ) : ∫ y, ∑ k, d t y k * c y k ∂frameVolume e =
          ∫ y, ∑ k, (v t).2.1 y k * c y k ∂frameVolume e := by
        have h2 := FrameHodge.integral_sum_mul_frameCurl_comm he (hgrad t) hα
        simp only [frameCurl_frameDeriv he (hβs.contMDiff t), mul_zero, Finset.sum_const_zero,
          integral_zero] at h2
        have h3 := integral_sub (f := fun y => ∑ k, (v t).2.1 y k * c y k)
          (g := fun y => 2 * ∑ k, frameDeriv e k (β t) y * c y k) (μ := frameVolume e)
          (integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
            ((hbc k).contMDiff t).continuous.mul (hc k)))
          ((integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
            ((hβs.frameDeriv he k).contMDiff t).continuous.mul (hc k))).const_mul 2)
        rw [integral_const_mul, h2, mul_zero, sub_zero] at h3
        rw [← h3]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [d, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h2 : (fun p : ℝ × Y => ∑ k, (v p.1).2.1 p.2 k * c p.2 k) =O[⊤]
          fun p => Real.exp (min (-δ * p.1) (-(δ / 3) * p.1)) :=
        IsBigO.fun_sum fun k _ => ((isBigO_pi.1 (hb0 (δ / 3) (by linarith)
          (by linarith)).prod_left_snd.prod_left_fst k).mul (isBigO_snd (hc k))).congr_right
            fun p => mul_one _
      obtain ⟨C, hC⟩ := isBigO_top.1 h2
      rw [← cocompact_eq_atBot_atTop]
      refine squeeze_zero_norm (a := fun t => Real.exp (-(δ / 3) * ‖t‖) *
        (C * (frameVolume e).real univ)) (fun t => ?_) ?_
      · have h3 : ‖∫ y, ∑ k, (v t).2.1 y k * c y k ∂frameVolume e‖ ≤
            C * ‖Real.exp (min (-δ * t) (-(δ / 3) * t))‖ * (frameVolume e).real univ :=
          norm_integral_le_of_norm_le_const (.of_forall fun y => hC (t, y))
        have h4 : 2 * (δ / 3) * t + min (-δ * t) (-(δ / 3) * t) = -(δ / 3) * |t| := by
          rcases le_total 0 t with ht | ht
          · rw [min_eq_left (by nlinarith), abs_of_nonneg ht]
            ring
          · rw [min_eq_right (by nlinarith), abs_of_nonpos ht]
            ring
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs t, ← h4,
          Real.exp_add, show ∫ y, ∑ k, d t y k * frameCurl he (fun i z => α z i) k y
            ∂frameVolume e = _ from h1 t]
        refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans_eq ?_
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        ring
      · simpa using (Real.tendsto_exp_atBot.comp ((tendsto_norm_cocompact_atTop
          (E := ℝ)).const_mul_atTop_of_neg (by linarith : -(δ / 3) < 0))).mul_const
            (C * (frameVolume e).real univ)
  obtain ⟨f, hf, hf'⟩ := h.exists_eq_frameDeriv (hd.contMDiff 0) (h0 0)
  have hdf (t : ℝ) (y : Y) (k : Fin 3) : d t y k = -2 * frameDeriv e k f y := by
    refine Eq.trans ?_ (congrFun (congrFun hf' y) k)
    exact is_const_of_deriv_eq_zero (fun t => (hd' t y k).differentiableAt)
      (fun t => by rw [(hd' t y k).deriv, h0, neg_zero]) t 0
  have hB : IsSmoothFunctionFamily fun t y => f y - β t y :=
    IsSmoothFunctionFamily.sub (u := fun _ => f) (hf.comp contMDiff_snd) hβs
  refine ⟨fun t y => f y - β t y, hB, fun c hc => ?_,
    fun t y => (hβ' t y).const_sub _, fun t => funext fun y => funext fun k => ?_⟩
  · refine ((isBigO_snd hf.continuous).trans (isBigO_of_le _ fun p => ?_)).sub
      (isBigO_primitive hβ0 hβ' (fun c hc => (isBigO_of_mem_weightedPaths hv hc).prod_left_fst) hc)
    rw [norm_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.one_le_exp (by positivity)
  · have h1 := hdf t y k
    have h2 := frameDeriv_fun_add e k ((hB.contMDiff t).mdifferentiableAt (x := y) (by simp))
      ((hβs.contMDiff t).mdifferentiableAt (by simp))
    simp only [sub_add_cancel] at h2
    rw [h2] at h1
    linarith

/-- **Solutions with gauge fixing** along a path over a flat connection come from the eigenvectors
between the ends and from the gauge directions. -/
theorem HasOneZero.exists_eq_variation_add_gauge : ∃ x : ℤ →₀ ℂ,
    (∀ n ∈ x.support, z.support.min' hz ≤ n ∧ n ≤ z.support.max' hz) ∧
      ∃ B : ℝ → Y → ℝ, IsSmoothFunctionFamily B ∧
        (∀ c > 0, (fun p : ℝ × Y => B p.1 p.2) =O[⊤] fun p => Real.exp (c * |p.1|)) ∧
        (∀ t y, HasDerivAt (fun s => B s y) (-(v t).1 y) t) ∧
        ∀ t, (v t).2 = (fun y k => -2 * frameDeriv e k (B t) y, fun y => F.variation h z t x y +
          B t y • spinorSMul (direction he u y) Complex.I ((F.path z t).spinor y)) := by
  obtain ⟨B, hB, hBc, hB', hbB⟩ := exists_potential h F hz hv hv0
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  have hφ : IsSmoothFunctionFamily fun t => (F.path z t).spinor :=
    (F.isSmoothTangentPath_path h hz0).1.2
  have hΦ : IsSmoothFunctionFamily fun t => (v t).2.2 := hv.2.1.2
  have hI {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :=
    contMDiff_spinorSMul (contMDiff_direction he u h.contMDiff_field h.field_ne_zero)
      (g := fun _ => Complex.I) contMDiff_const hψ
  have hI' (y : Y) (ψ : ℍ[ℝ]) : spinorSMul (direction he u y) Complex.I ψ =
      ψ * spinorSMul (direction he u y) Complex.I 1 := by simp [spinorSMul]
  set ζ : ℝ → Y → ℍ[ℝ] := fun t y =>
    B t y • spinorSMul (direction he u y) Complex.I ((F.path z t).spinor y) with hζ'
  have hζ : IsSmoothFunctionFamily ζ := hB.smul ((contMDiff_bilin
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hφ ((hI (ψ := fun _ => 1) contMDiff_const).comp
      contMDiff_snd)).congr fun p => hI' _ _)
  have hΨ := hΦ.sub hζ
  have hD {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :=
    contMDiff_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hψ
  have hint {ψ ρ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
      (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ρ) : Integrable (fun y => ⟪ψ y, ρ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hψ.continuous.inner hρ.continuous)
  have hflow (t : ℝ) (y : Y) : HasDerivAt (fun s => (v s).2.2 y - ζ s y)
      (-(reducibleDirac he u q a (fun y => (v t).2.2 y - ζ t y) y -
        rate he u q (F.path z t) • ((v t).2.2 y - ζ t y) -
          (2 * ∫ y, ⟪reducibleDirac he u q a (F.path z t).spinor y, (v t).2.2 y - ζ t y⟫
            ∂frameVolume e) • (F.path z t).spinor y)) t := by
    have hφt := hφ.contMDiff t
    have hΦt := hΦ.contMDiff t
    have hζt := hζ.contMDiff t
    have h0 := integral_inner_spinor_eq_zero h F hz hv hv0 t
    have h1 (y : Y) : diracVariation he u q a (v t).2.1 (F.path z t).spinor y =
        B t y • spinorSMul (direction he u y) Complex.I
          (reducibleDirac he u q a (F.path z t).spinor y) - reducibleDirac he u q a (ζ t) y := by
      rw [hbB]
      exact eq_sub_of_add_eq (diracVariation_add_reducibleDirac h.contMDiff_field h.field_ne_zero
        h.isTame h.contMDiff hφt (hB.contMDiff t) y)
    have h2 := (hΦ.differentiableAt y t).hasDerivAt
    rw [(extendedTimeDeriv_eq h F hz hv hv0 t).2.2] at h2
    have h3 : HasDerivAt (fun s => spinorSMul (direction he u y) Complex.I ((F.path z s).spinor y))
        (spinorSMul (direction he u y) Complex.I _) t := (F.hasDerivAt_path h hz0 t y).mul_const _
    refine (h2.sub ((hB' t y).smul h3)).congr_deriv ?_
    clear h2 h3
    set φ := (F.path z t).spinor
    set Φ := (v t).2.2
    set W := diracVariation he u q a (v t).2.1 φ
    set D := reducibleDirac he u q a φ
    set Λ := rate he u q (F.path z t)
    have h2 : reducibleDirac he u q a (fun y => Φ y - ζ t y) y =
        reducibleDirac he u q a Φ y - reducibleDirac he u q a (ζ t) y := by
      have h3 := reducibleDirac_add h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
        (hΨ.contMDiff t) hζt
      rw [show (fun y => (v t).2.2 y - ζ t y) + ζ t = Φ from
        funext fun y => sub_add_cancel _ _] at h3
      exact eq_sub_of_add_eq (congrFun h3 y).symm
    have h3 : ∫ y, ⟪φ y, W y⟫ ∂frameVolume e = -2 * ∫ y, ⟪D y, ζ t y⟫ ∂frameVolume e := by
      have h4 (y : Y) : ⟪φ y, W y⟫ =
          -(⟪D y, ζ t y⟫ + ⟪φ y, reducibleDirac he u q a (ζ t) y⟫) := by
        rw [h1, inner_sub_right]
        simp [hζ', spinorSMul, Quaternion.inner_def, SeibergWitten.imQ_re, SeibergWitten.imQ_imI,
          SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
        ring
      simp only [h4]
      rw [integral_neg, integral_add (hint (hD hφt) hζt) (hint hφt (hD hζt)),
        ← integral_inner_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
          hφt hζt]
      ring
    have h4 : ∫ y, ⟪D y, Φ y - ζ t y⟫ ∂frameVolume e =
        ∫ y, ⟪D y, Φ y⟫ ∂frameVolume e - ∫ y, ⟪D y, ζ t y⟫ ∂frameVolume e := by
      simp only [inner_sub_right]
      exact integral_sub (hint (hD hφt) hΦt) (hint (hD hφt) hζt)
    rw [h0, h2, h3, h4, h1]
    simp only [hζ', spinorSMul, neg_mul, sub_mul _ _ (_ - _), smul_mul_assoc]
    module
  have hgrow {ξ : Y → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (c : ℝ) (hc : 0 < c) :
      (fun p : ℝ × Y => ⟪ξ p.2, (v p.1).2.2 p.2 - ζ p.1 p.2⟫) =O[⊤]
        fun p => Real.exp (c * |p.1|) := by
    have h1 : (fun p : ℝ × Y => spinorSMul (direction he u p.2) Complex.I
        ((F.path z p.1).spinor p.2)) =O[⊤] fun _ => (1 : ℝ) :=
      ((F.isBigO_path h hz).norm_left.congr_left fun p => (SeibergWitten.norm_spinorSMul
        (SeibergWitten.direction_sq_add_sq_add_sq he u (h.field_ne_zero p.2)) Complex.norm_I
          _).symm).of_norm_left
    exact isBigO_inner (isBigO_snd hξ.continuous)
      ((isBigO_of_mem_weightedPaths hv hc).prod_left_snd.prod_left_snd.sub
        (((hBc c hc).smul h1).congr_right fun p => mul_one _))
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨x, hx, hx'⟩ := F.exists_eq_variation h hz hΨ (fun t => by
    simpa [inner_sub_right, hζ', real_inner_smul_right, inner_spinorSMul_I] using
      integral_inner_spinor_eq_zero h F hz hv hv0 t) hflow
    (fun ξ hξ c hc => (tendsto_exp_mul_integral (hgrow hξ) hc).1)
    (fun ξ hξ c hc => (tendsto_exp_mul_integral (hgrow hξ) hc).2)
  refine ⟨x, hx, B, hB, hBc, hB', fun t => Prod.ext (hbB t) (funext fun y => ?_)⟩
  rw [← hx']
  exact (sub_add_cancel _ _).symm

/-- **Solutions with gauge fixing** which come from gauge directions alone vanish. -/
theorem HasOneZero.eq_zero_of_eq_gauge [ConnectedSpace Y] {B : ℝ → Y → ℝ}
    (hB : IsSmoothFunctionFamily B)
    (hBc : ∀ c > 0, (fun p : ℝ × Y => B p.1 p.2) =O[⊤] fun p => Real.exp (c * |p.1|))
    (hB' : ∀ t y, HasDerivAt (fun s => B s y) (-(v t).1 y) t)
    (hvB : ∀ t, (v t).2 = (fun y k => -2 * frameDeriv e k (B t) y, fun y =>
      B t y • spinorSMul (direction he u y) Complex.I ((F.path z t).spinor y))) : v = 0 := by
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  have hφ : IsSmoothFunctionFamily fun t => (F.path z t).spinor :=
    (F.isSmoothTangentPath_path h hz0).1.2
  obtain ⟨C, hC⟩ := isBigO_top.1 (F.isBigO_path h hz)
  simp only [norm_one, mul_one] at hC
  have h0 (t : ℝ) : B t = 0 := by
    refine eq_zero_of_codifferential he (ρ := fun t y => ‖(F.path z t).spinor y‖ ^ 2) hB
      (fun t => (hφ.contMDiff t).continuous.norm.pow 2) (C := C ^ 2) (fun t y => ⟨sq_nonneg _, ?_⟩)
      (fun t => (F.isConfiguration_path h hz0 t).2.2) (fun t y => ?_) hBc t
    · exact pow_le_pow_left₀ (norm_nonneg _) (hC (t, y)) 2
    · have h1 : (fun s => deriv (fun r => B r y) s) = fun s => -(v s).1 y :=
        funext fun s => (hB' s y).deriv
      have h2 (x : Y) : ⟪spinorSMul (direction he u x) Complex.I ((F.path z t).spinor x),
          B t x • spinorSMul (direction he u x) Complex.I ((F.path z t).spinor x)⟫ =
            ‖(F.path z t).spinor x‖ ^ 2 * B t x := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, SeibergWitten.norm_spinorSMul
          (SeibergWitten.direction_sq_add_sq_add_sq he u (h.field_ne_zero x)) Complex.norm_I,
          mul_comm]
      have h3 (i : Fin 3) : frameDeriv e i (fun z => -2 * frameDeriv e i (B t) z) y =
          -2 * frameDeriv e i (frameDeriv e i (B t)) y := frameDeriv_const_smul i (-2)
        (((hB.frameDeriv he i).contMDiff t).mdifferentiableAt (by simp))
      rw [h1, deriv.fun_neg, (extendedTimeDeriv_eq h F hz hv hv0 t).1 y, hvB t]
      simp only [h2, codifferential, h3, mul_left_comm (frameDivergence he _ y), ← mul_add,
        ← Finset.mul_sum]
      ring
  have h1 (t : ℝ) (y : Y) : (v t).1 y = 0 := by
    have h2 := (hB' t y).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s => congrFun (h0 s) y))
    exact neg_eq_zero.1 h2
  funext t
  refine Prod.ext (funext (h1 t)) ((hvB t).trans (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => by simp [h0])))
  rw [h0]
  exact mul_eq_zero_of_right _ (frameDeriv_fun_const e k (0 : ℝ) y)

end MonopoleFloer
