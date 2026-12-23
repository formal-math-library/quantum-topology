/-
Quadratic terms of the Seiberg-Witten equations from estimates on pieces of different size.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlyOnto
import Canon.Lemmas.SeibergWitten.VortexSurface.ScaledCover
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSum

/-!
# Estimates on pieces of different size

Near the zeros of a large perturbation solutions of the Seiberg-Witten equations change on lengths
that depend on the place. On each piece of a cover the quadratic terms at a small variation are
small if the square mean of the variation, divided by the length of the piece, is bounded. We bound
these square means and add up the estimates.

## Main results

* `SeibergWitten.VortexSurface.IsScaledCover.sqrt_sum_meanOn_le`: the square means of a variation
  that nearly solves the equations.
* `SeibergWitten.VortexSurface.exists_hasSmallSquares_of_local`: small quadratic terms.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The constants in the estimate. -/
private theorem le_of_sq_le {K δ R a : ℝ} (hK : 1 ≤ K) (hKδ : 36 * K ^ 7 * δ ≤ 1) (hR : 0 ≤ R)
    (ha : 0 < a) (h : a ^ 2 ≤ K ^ 3 * (2 * K * a * R + (2 * K * a * R + 2 * K * a * R +
      K * δ * (3 * K * (a + R) * (6 * K ^ 2 * a))))) : a ≤ 13 * K ^ 4 * R := by
  have h1 : a ≤ 6 * K ^ 4 * R + 18 * K ^ 7 * δ * (a + R) :=
    le_of_mul_le_mul_right (by linarith) ha
  have h2 := mul_le_mul_of_nonneg_right hKδ (by positivity : 0 ≤ a + R)
  have h3 := mul_le_mul_of_nonneg_right (one_le_pow₀ hK : 1 ≤ K ^ 4) hR
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ : ℝ → Y → ℍ[ℝ]} {b : ℝ → ℝ} {V : ℝ → Y → SpinorPair}

/-- The linearised equations at a product with a function of the time. -/
private theorem pathHessian_time_smul (hb : ContDiff ℝ ∞ b)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2) (s t : ℝ)
    (y : Y) : pathHessian he u s A φ (fun t y => b t • V t y) t y =
      b t • pathHessian he u s A φ V t y + (s * deriv b t) • V t y := by
  have h1 : pathGradient e (fun t _ => b t) t y = (deriv b t : ℝ) := by
    rw [pathGradient_eq]
    ext <;> simp [frameDeriv_fun_const, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [pathHessian_smul (f := fun t _ => b t)
    ((hb.contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp))
    (hV.mdifferentiableAt (by simp)), h1, pathSymbol]
  refine congrArg _ ((WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)) <;>
    simp [Quaternion.coe_mul_eq_smul, mul_smul]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  (hb : ContDiff ℝ ∞ b) (hb0 : HasCompactSupport b)
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)

include hu hu0 hA hφ hV in
/-- The equations at a smooth variation. -/
private theorem continuous_value : (Continuous fun p : ℝ × Y =>
      pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2)) ∧
    Continuous fun p : ℝ × Y => pathHessian he u 1 A φ V p.1 p.2 +
      pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2) := by
  have h1 := ((((contMDiff_quadraticBilin (contMDiff_direction he u hu hu0)).comp
    contMDiff_snd).clm_apply hV).clm_apply hV).continuous
  exact ⟨h1, (contMDiff_pathHessian (he := he) hu hu0 hA hφ hV 1).continuous.add h1⟩

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} [Fintype ι]
  {K B B' : ℝ} {ξ : ι → ℝ → Y → ℝ} {l : ι → ℝ} {v m : ℝ → Y → Fin 3 → ℝ} {χ Λ : ℝ → Y → ℝ}

namespace IsScaledCover

variable (h : IsScaledCover K ξ l)

include h

include hu hu0 hA hφ hb hb0 hV in
/-- The estimates on the pieces, with numbers `r i` whose squares have a small sum. -/
private theorem exists_local_bounds {δ R : ℝ}
    (hl : ∀ i, HasLocalSquares he u v m K B B' (l i) χ (ξ i) Λ A φ) (hδ : 0 ≤ δ) (hKδ : K * δ ≤ 1)
    (hVΛ : ∀ t y, ‖V t y‖ ≤ δ * Λ t y) (h2 : pathMean e (fun t y => deriv b t • V t y) ≤ R)
    (h3 : pathMean e (fun t y => b t • (pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R) :
    ∃ r : ι → ℝ, √(∑ i, r i ^ 2) ≤ 3 * K * (√(∑ i, (meanOn e
        (tsupport fun p : ℝ × Y => ξ i p.1 p.2) (fun t y => b t • V t y) / l i) ^ 2) + R) ∧
      ∀ i, pathFour e (fun t y => (ξ i t y * b t) • V t y) ≤ B * r i ∧
        pathFour e (fun t y => (ξ i t y * b t) • fastVariation he u v m χ V t y) ≤ B' * r i ∧
        ∀ U : ℝ → Y → SpinorPair, IsTestField univ U →
          |∫ p : ℝ × Y, ξ i p.1 p.2 ^ 2 * b p.1 *
            ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2), U p.1 p.2⟫
              ∂(volume.prod (frameVolume e))| ≤
            K * δ * r i * (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) U +
              l i * meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2)
                (pathHessian he u (-1) A φ U)) := by
  have hK := h.one_le
  have hR : 0 ≤ R := (Real.sqrt_nonneg _).trans h2
  have c2 := hb0.deriv.isCompactPath_smul (hb.continuous_deriv (by simp)) hV.continuous
  have c3 := hb0.isCompactPath_smul (f := fun t y => pathHessian he u 1 A φ V t y +
    pathQuadratic (direction he u y) (V t y) (V t y)) hb.continuous
      (continuous_value (he := he) hu hu0 hA hφ hV).2
  have h4 := h.sum_meanOn_sq_le he c2
  have h5 := h.sum_meanOn_sq_le he c3
  obtain ⟨x, hx⟩ : ∃ x : ι → ℝ, x = fun i => meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2)
    (fun t y => b t • V t y) / l i := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y₂ : ι → ℝ, y₂ = fun i =>
    meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) fun t y => deriv b t • V t y := ⟨_, rfl⟩
  obtain ⟨y₃, hy₃⟩ : ∃ y₃ : ι → ℝ, y₃ = fun i =>
    meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) fun t y => b t •
      (pathHessian he u 1 A φ V t y + pathQuadratic (direction he u y) (V t y) (V t y)) := ⟨_, rfl⟩
  have k1 (i : ι) : 0 ≤ x i := hx ▸ div_nonneg (meanOn_nonneg _) (h.length_mem i).1.le
  have k2 (i : ι) : 0 ≤ y₂ i := hy₂ ▸ meanOn_nonneg _
  have k3 (i : ι) : 0 ≤ y₃ i := hy₃ ▸ meanOn_nonneg _
  change ∑ i, (fun i => meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) _) i ^ 2 ≤ _ at h4 h5
  change ∃ r : ι → ℝ, √(∑ i, r i ^ 2) ≤ 3 * K * (√(∑ i, (fun i => meanOn e
    (tsupport fun p : ℝ × Y => ξ i p.1 p.2) (fun t y => b t • V t y) / l i) i ^ 2) + R) ∧ _
  rw [← hy₂] at h4
  rw [← hy₃] at h5
  rw [← hx]
  refine ⟨fun i => x i + y₂ i + y₃ i, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩, fun i =>
    hl i b V δ _ hb hb0 hV hδ hKδ hVΛ ?_ ?_ ?_⟩
  · have h6 : ∑ i, (x i + y₂ i + y₃ i) ^ 2 ≤
        3 * (∑ i, x i ^ 2 + ∑ i, y₂ i ^ 2 + ∑ i, y₃ i ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      linarith [sq_nonneg (x i - y₂ i), sq_nonneg (x i - y₃ i), sq_nonneg (y₂ i - y₃ i)]
    have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2)
      (by linarith : 0 ≤ K)
    have h8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2)
      (by linarith : 0 ≤ K)
    have h9 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (x i))
    have h10 := Real.sqrt_nonneg (∑ i, x i ^ 2)
    obtain ⟨a, ha⟩ : ∃ a, a = √(∑ i, x i ^ 2) := ⟨_, rfl⟩
    rw [← ha] at h9 h10 ⊢
    have h11 : 3 * (a ^ 2 + K * R ^ 2 + K * R ^ 2) ≤ (3 * K * (a + R)) ^ 2 := by
      have h12 : K ≤ K ^ 2 := by nlinarith
      have h13 : 0 ≤ K ^ 2 * (a * R) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h12 (sq_nonneg R),
        mul_le_mul_of_nonneg_right (hK.trans h12) (sq_nonneg a), sq_nonneg a, sq_nonneg R]
    refine h6.trans (le_trans ?_ h11)
    rw [h9]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (h4.trans h7)) (h5.trans h8))
      (by norm_num)
  · have h6 : l i * x i = meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2)
        fun t y => b t • V t y := by
      rw [hx]
      exact mul_div_cancel₀ _ (h.length_mem i).1.ne'
    rw [← h6]
    exact mul_le_mul_of_nonneg_left (by linarith [k2 i, k3 i]) (h.length_mem i).1.le
  · refine (congrFun hy₂ i).ge.trans ?_
    linarith [k1 i, k3 i]
  · refine (congrFun hy₃ i).ge.trans ?_
    linarith [k1 i, k2 i]

include hu hu0 hA hφ hb hb0 hV in
/-- Products with the quadratic part, from those on the pieces. -/
private theorem abs_integral_quadratic_le {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) {c : ℝ}
    (hc : 0 ≤ c) {r s : ι → ℝ} (hr : ∀ i, |∫ p : ℝ × Y, ξ i p.1 p.2 ^ 2 * b p.1 *
      ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2), U p.1 p.2⟫
        ∂(volume.prod (frameVolume e))| ≤ c * r i * s i) :
    |∫ p : ℝ × Y, b p.1 * ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2), U p.1 p.2⟫
      ∂(volume.prod (frameVolume e))| ≤ c * (√(∑ i, r i ^ 2) * √(∑ i, s i ^ 2)) := by
  have h1 := (continuous_value (he := he) hu hu0 hA hφ hV).1
  have h2 (i : ι) := ((hb0.isCompactPath_smul hb.continuous (f := fun t y => ξ i t y ^ 2 •
    pathQuadratic (direction he u y) (V t y) (V t y)) (((h.contMDiff i).continuous.pow 2).smul
      h1)).integrable_inner he hU.isCompactPath)
  have h3 (p : ℝ × Y) :
      b p.1 * ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2), U p.1 p.2⟫ =
        ∑ i, ξ i p.1 p.2 ^ 2 * b p.1 *
          ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2), U p.1 p.2⟫ := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, h.sum_sq, one_mul]
  simp only [h3]
  rw [integral_finsetSum _ fun i _ => (h2 i).congr (.of_forall fun p => ?_)]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hr i).trans ?_)
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hc
  · simp only [real_inner_smul_left]
    ring

include hu hu0 hA hφ in
/-- A test field that solves the adjoint equations with the right side `F`, up to a small error. -/
private theorem exists_isTestField_near {M a : ℝ} (hM : ∀ t y, ‖A t y‖ ≤ M ∧ ‖φ t y‖ ≤ M)
    (hZ : ∀ V : ℝ → Y → SpinorPair, IsTestField univ V →
      ∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) V / l i) ^ 2 ≤
        K * (pathMean e V ^ 2 + pathMean e (pathHessian he u 1 A φ V) ^ 2))
    {F : ℝ → Y → SpinorPair} (hF : IsTestField univ F)
    (ha : a = √(∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) F / l i) ^ 2))
    (ha0 : 0 < a) : ∃ U, IsTestField univ U ∧ pathMean e U ≤ 2 * K * a ∧
      pathMean e (fun t y => pathHessian he u (-1) A φ U t y - lengthWeight ξ l t y • F t y) ≤
        2 * K * a := by
  have hK := h.one_le
  have hKa := mul_le_mul_of_nonneg_right hK ha0.le
  obtain ⟨U, hU, hU1, hU2⟩ := exists_isTestField_of_forall_le_add (he := he) hu hu0 hA hφ hM
    (s := -1) (by norm_num) (h.isTestField_lengthWeight hF) (K := K * a) (L := K * a)
    (by positivity) (by positivity) (fun W hW => by
      rw [neg_neg]
      refine (h.abs_integral_lengthWeight_le he hF.isCompactPath hW.isCompactPath).trans ?_
      have i1 := pathMean_nonneg (e := e) W
      have i2 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ W)
      rw [← ha, ← mul_add, mul_right_comm, mul_comm _ a]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, (hZ W hW).trans ?_⟩)
        ha0.le
      rw [mul_pow]
      have i3 : K ≤ K ^ 2 := by nlinarith
      exact mul_le_mul i3 (by nlinarith) (by positivity) (by positivity)) ha0
  exact ⟨U, hU, by linarith, by linarith⟩

include hu hu0 hA hφ hb hb0 hV in
/-- The product of the weighted variation with itself. -/
private theorem integral_weight_le {R a c : ℝ} {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U)
    (hF : IsTestField univ fun t y => b t • V t y) (hU1 : pathMean e U ≤ a)
    (hU2 : pathMean e (fun t y =>
      pathHessian he u (-1) A φ U t y - lengthWeight ξ l t y • b t • V t y) ≤ a)
    (h1 : pathMean e (fun t y => b t • V t y) ≤ R)
    (h2 : pathMean e (fun t y => deriv b t • V t y) ≤ R)
    (h3 : pathMean e (fun t y => b t • (pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R)
    (h4 : |∫ p : ℝ × Y, b p.1 * ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2),
      U p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤ c) :
    ∫ p : ℝ × Y, ⟪lengthWeight ξ l p.1 p.2 • b p.1 • V p.1 p.2, b p.1 • V p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) ≤ a * R + (a * R + a * R + c) := by
  have hR : 0 ≤ R := (pathMean_nonneg _).trans h1
  have ha : 0 ≤ a := (pathMean_nonneg _).trans hU1
  have hW := h.isTestField_lengthWeight hF
  have hL := hU.pathHessian (he := he) hu hu0 hA hφ (-1)
  have c1 := hb0.deriv.isCompactPath_smul (hb.continuous_deriv (by simp)) hV.continuous
  have c2 := hb0.isCompactPath_smul (f := fun t y => pathHessian he u 1 A φ V t y +
    pathQuadratic (direction he u y) (V t y) (V t y)) hb.continuous
      (continuous_value (he := he) hu hu0 hA hφ hV).2
  have c3 := hb0.isCompactPath_smul (f := fun t y =>
    pathQuadratic (direction he u y) (V t y) (V t y)) hb.continuous
      (continuous_value (he := he) hu hu0 hA hφ hV).1
  have e1 := (hL.isCompactPath.sub hW.isCompactPath).abs_integral_inner_le he hF.isCompactPath
  have e2 := hU.isCompactPath.abs_integral_inner_le he c1
  have e3 := hU.isCompactPath.abs_integral_inner_le he c2
  have e4 := integral_inner_pathHessian (he := he) hu hu0 hA hφ hU hF (-1)
  have e5 := integral_sub (hL.isCompactPath.integrable_inner he hF.isCompactPath)
    (hW.isCompactPath.integrable_inner he hF.isCompactPath)
  simp only [← inner_sub_left] at e5
  have i1 := hU.isCompactPath.integrable_inner he c1
  have i2 := hU.isCompactPath.integrable_inner he c2
  have i3 : Integrable (fun p : ℝ × Y => b p.1 * ⟪pathQuadratic (direction he u p.2) (V p.1 p.2)
      (V p.1 p.2), U p.1 p.2⟫) (volume.prod (frameVolume e)) :=
    (c3.integrable_inner he hU.isCompactPath).congr (.of_forall fun p => real_inner_smul_left _ _ _)
  have e6 : ∫ p : ℝ × Y, ⟪U p.1 p.2, pathHessian he u (- -1) A φ (fun t y => b t • V t y) p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) =
        ∫ p : ℝ × Y, ⟪U p.1 p.2, deriv b p.1 • V p.1 p.2⟫ ∂(volume.prod (frameVolume e)) +
        ∫ p : ℝ × Y, ⟪U p.1 p.2, b p.1 • (pathHessian he u 1 A φ V p.1 p.2 +
          pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2))⟫
            ∂(volume.prod (frameVolume e)) -
        ∫ p : ℝ × Y, b p.1 * ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2),
          U p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
    refine (integral_congr_ae (.of_forall fun p => ?_)).trans ((integral_sub (i1.add i2) i3).trans
      (congrArg (· - _) (integral_add i1 i2)))
    simp only [pathHessian_time_smul hb hV, neg_neg, one_mul, smul_add, inner_add_right,
      real_inner_smul_right, Pi.add_apply]
    rw [real_inner_comm (U p.1 p.2)]
    ring
  have k1 := mul_le_mul hU2 h1 (pathMean_nonneg _) ha
  have k2 := mul_le_mul hU1 h2 (pathMean_nonneg _) ha
  have k3 := mul_le_mul hU1 h3 (pathMean_nonneg _) ha
  rw [abs_le] at e1 e2 e3 h4
  linarith [e1.1, e2.2, e3.2, h4.1]

include hu hu0 hA hφ hb hb0 hV in
/-- **The square means on the pieces**, divided by their lengths, of a small variation that nearly
solves the equations. -/
theorem sqrt_sum_meanOn_le {M δ R : ℝ} (hM : ∀ t y, ‖A t y‖ ≤ M ∧ ‖φ t y‖ ≤ M)
    (hl : ∀ i, HasLocalSquares he u v m K B B' (l i) χ (ξ i) Λ A φ)
    (hZ : ∀ V : ℝ → Y → SpinorPair, IsTestField univ V →
      ∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) V / l i) ^ 2 ≤
        K * (pathMean e V ^ 2 + pathMean e (pathHessian he u 1 A φ V) ^ 2))
    (hδ : 0 ≤ δ) (hKδ : 36 * K ^ 7 * δ ≤ 1) (hVΛ : ∀ t y, ‖V t y‖ ≤ δ * Λ t y)
    (h1 : pathMean e (fun t y => b t • V t y) ≤ R)
    (h2 : pathMean e (fun t y => deriv b t • V t y) ≤ R)
    (h3 : pathMean e (fun t y => b t • (pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R) :
    √(∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) (fun t y => b t • V t y) / l i) ^ 2) ≤
      13 * K ^ 4 * R := by
  have hK := h.one_le
  have hR : 0 ≤ R := (pathMean_nonneg _).trans h1
  have hKδ' : K * δ ≤ 1 := (mul_le_mul_of_nonneg_right (by
    have h4 := le_self_pow₀ hK (by norm_num : 7 ≠ 0)
    linarith) hδ).trans hKδ
  obtain ⟨r, hr, hr'⟩ := h.exists_local_bounds hu hu0 hA hφ hb hb0 hV hl hδ hKδ' hVΛ h2 h3
  have hF : IsTestField univ fun t y => b t • V t y := by
    have hb1 : IsTestField univ fun (t : ℝ) (_ : Y) => b t := ⟨hb.contMDiff.comp contMDiff_fst,
      HasCompactSupport.of_support_subset_isCompact (hb0.isCompact.prod isCompact_univ)
        fun _ hp => ⟨subset_tsupport _ hp, trivial⟩, subset_univ _⟩
    exact hb1.bilin (.lsmul ℝ ℝ) hV
  obtain ⟨a, ha⟩ : ∃ a, a = √(∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2)
    (fun t y => b t • V t y) / l i) ^ 2) := ⟨_, rfl⟩
  have h4 := h.sum_meanOn_div_le he hF.isCompactPath
  rw [← ha] at hr ⊢
  rcases (ha ▸ Real.sqrt_nonneg _ : 0 ≤ a).eq_or_lt with ha0 | ha0
  · rw [← ha0]
    positivity
  obtain ⟨U, hU, hU1, hU2⟩ := h.exists_isTestField_near hu hu0 hA hφ hM hZ hF ha ha0
  have hL := (hU.pathHessian (he := he) hu hu0 hA hφ (-1)).isCompactPath
  have h5 := h.abs_integral_quadratic_le hu hu0 hA hφ hb hb0 hV hU (c := K * δ) (by positivity)
    fun i => (hr' i).2.2 U hU
  have h6 := h.integral_weight_le hu hu0 hA hφ hb hb0 hV hU hF hU1 hU2 h1 h2 h3 h5
  have h7 : √(∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) U + l i * meanOn e
      (tsupport fun p : ℝ × Y => ξ i p.1 p.2) (pathHessian he u (-1) A φ U)) ^ 2) ≤
        6 * K ^ 2 * a :=
    h.sqrt_sum_add_le he hF.isCompactPath hU.isCompactPath hL ha hU1 hU2
  refine le_of_sq_le hK hKδ hR ha0 ?_
  have h8 := mul_le_mul hr h7 (Real.sqrt_nonneg _) (by positivity)
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ K * δ)
  have h10 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (meanOn e
    (tsupport fun p : ℝ × Y => ξ i p.1 p.2) (fun t y => b t • V t y) / l i))
  rw [← ha] at h10
  rw [h10]
  exact h4.trans (mul_le_mul_of_nonneg_left (h6.trans (by linarith)) (by positivity))

variable (he) in
include he in
/-- Norms with exponent four from those on the pieces. -/
private theorem pathFour_smul_le (hb : Continuous b) (hb0 : HasCompactSupport b)
    {W : ℝ → Y → SpinorPair} (hW : Continuous fun p : ℝ × Y => W p.1 p.2) {r : ι → ℝ} {c : ℝ}
    (hB : 0 ≤ B) (hr : √(∑ i, r i ^ 2) ≤ c)
    (hi : ∀ i, pathFour e (fun t y => (ξ i t y * b t) • W t y) ≤ B * r i) :
    pathFour e (fun t y => b t • W t y) ≤ B * c := by
  refine le_trans (Real.le_sqrt_of_sq_le (y := B ^ 2 * ∑ i, r i ^ 2) ?_) ?_
  · refine (h.pathFour_sq_le he (hb0.isCompactPath_smul hb hW)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    simp only [mul_smul] at hi
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hi i) 2
  · rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
    exact mul_le_mul_of_nonneg_left hr hB

end IsScaledCover

include hu hu0

/-- **Small quadratic terms** at variations that nearly solve the equations, from estimates on
pieces of different size. -/
theorem exists_hasSmallSquares_of_local (K : ℝ) : ∃ C : ℝ, ∀ (v m : ℝ → Y → Fin 3 → ℝ)
    (τ ρ M : ℝ) (χ Λ : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) {ι : Type*} [Fintype ι]
    (ξ : ι → ℝ → Y → ℝ) (l : ι → ℝ), 0 < ρ → C ≤ ρ ^ τ → IsScaledCover K ξ l →
    Continuous (fun p : ℝ × Y => v p.1 p.2) → Continuous (fun p : ℝ × Y => m p.1 p.2) →
    Continuous (fun p : ℝ × Y => χ p.1 p.2) →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
    (∀ t y, ‖A t y‖ ≤ M ∧ ‖φ t y‖ ≤ M) →
    (∀ i, HasLocalSquares he u v m K (ρ ^ (1 / 2 + τ)) (ρ ^ τ) (l i) χ (ξ i) Λ A φ) →
    (∀ V : ℝ → Y → SpinorPair, IsTestField univ V →
      ∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) V / l i) ^ 2 ≤
        K * (pathMean e V ^ 2 + pathMean e (pathHessian he u 1 A φ V) ^ 2)) →
    HasSmallSquares he u v m C (2 * τ) ρ χ Λ A φ := by
  refine ⟨169 * K ^ 8, ?_⟩
  intro v m τ ρ M χ Λ A φ ι _ ξ l hρ hτ h hv hm hχ hA hφ hM hl hZ b V δ R hb hb0 hV hδ hKδ hVΛ h1 h2
    h3
  have hK := h.one_le
  have hR : 0 ≤ R := (pathMean_nonneg _).trans h1
  have h7 := pow_le_pow_right₀ hK (by norm_num : 7 ≤ 8)
  have h8 : 0 ≤ K ^ 8 := by positivity
  have h4 : 36 * K ^ 7 * δ ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) hδ).trans hKδ
  have h5 : K * δ ≤ 1 := (mul_le_mul_of_nonneg_right (by
    have h6 := le_self_pow₀ hK (by norm_num : 8 ≠ 0)
    linarith) hδ).trans hKδ
  have h6 := h.sqrt_sum_meanOn_le hu hu0 hA hφ hb hb0 hV hM hl hZ hδ h4 hVΛ h1 h2 h3
  obtain ⟨r, hr, hr'⟩ := h.exists_local_bounds hu hu0 hA hφ hb hb0 hV hl hδ h5 hVΛ h2 h3
  replace hr : √(∑ i, r i ^ 2) ≤ 42 * K ^ 5 * R := by
    have k1 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ K)
    have k2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by norm_num : 5 ≠ 0)) hR
    linarith
  have hρτ : 0 ≤ ρ ^ τ := by positivity
  have k1 {p : ℝ} (hp : 0 ≤ p) : p * (42 * K ^ 5 * R) ≤ p * (ρ ^ τ * R) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_trans ?_ hτ) hR) hp
    have k2 := pow_le_pow_right₀ hK (by norm_num : 5 ≤ 8)
    linarith
  have hn := (contMDiff_direction he u hu hu0).continuous
  refine ⟨(h.pathFour_smul_le he hb.continuous hb0 hV.continuous (by positivity) hr
    fun i => (hr' i).1).trans ((k1 (by positivity)).trans_eq ?_),
    (h.pathFour_smul_le he hb.continuous hb0 (continuous_fastVariation hn hv hm hχ hV.continuous)
      hρτ hr fun i => (hr' i).2.1).trans ((k1 hρτ).trans_eq ?_), fun U hU => ?_⟩
  · rw [← mul_assoc, ← Real.rpow_add hρ]
    ring_nf
  · rw [← mul_assoc, ← Real.rpow_add hρ]
    ring_nf
  · have hL := (hU.pathHessian (he := he) hu hu0 hA hφ (-1)).isCompactPath
    refine (h.abs_integral_quadratic_le hu hu0 hA hφ hb hb0 hV hU (c := K * δ) (by positivity)
      fun i => (hr' i).2.2 U hU).trans ?_
    have i1 := pathMean_nonneg (e := e) U
    have i2 := pathMean_nonneg (e := e) (pathHessian he u (-1) A φ U)
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul hr
      (h.sqrt_sum_length_le he hU.isCompactPath hL) (Real.sqrt_nonneg _) (by positivity))
        (by positivity : 0 ≤ K * δ)
    refine k2.trans ?_
    have k3 : 0 ≤ δ * R * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by positivity
    have k4 := mul_le_mul_of_nonneg_right (by linarith : 84 * K ^ 7 ≤ 169 * K ^ 8) k3
    linarith

end SeibergWitten.VortexSurface
