/-
Solutions of the Seiberg-Witten equations near a given field are small variations of it.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSum
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowWeight

/-!
# Solutions near a given field

Let a variation of vortices be smaller than the field by a constant factor only. If it solves the
Seiberg-Witten equations up to a small error, then it is small in mean square on a given interval.
If it does not move the vortices in time, then it is small on all intervals.

## Main results

* `SeibergWitten.VortexSurface.pathHessian_smul_time`: the linearised equations for products with
  functions of the time.
* `SeibergWitten.VortexSurface.exists_windowFour_le_of_hasSmallSquares`: the estimate on all
  intervals.
* `SeibergWitten.VortexSurface.exists_sqrt_setIntegral_le_of_hasSmallMeans`: the mean square.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The arithmetic of the estimate: small terms are absorbed. -/
private theorem sum_le_of_bounds {k K δ κ X Z g q T η : ℝ} (hk : 1 ≤ k) (hK : K ≤ k)
    (hκ : κ = 1 / (64 * k ^ 2)) (hδ : δ = 1 / (64 * k ^ 4)) (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hg : 0 ≤ g)
    (hT : 0 ≤ T) (hη : 0 ≤ η) (hZ1 : Z ≤ 2 * κ * X + T) (hq0 : 0 ≤ q)
    (hq : q ≤ 3 * (δ + 2 * k * κ) * X + η)
    (h : X ≤ K * (k * (g + Z) + k * δ * (X + Z + g) * (k + 1) + q)) :
    X + Z + g ≤ 4 * k ^ 2 * (g + T + η) := by
  have hk0 : 0 < k := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hκ1 : k ^ 2 * κ = 1 / 64 := by rw [hκ]; field_simp
  have hδ1 : k ^ 4 * δ = 1 / 64 := by rw [hδ]; field_simp
  have h1 : X ≤ k * (k * (g + Z) + k * δ * (X + Z + g) * (k + 1) +
      (3 * (δ + 2 * k * κ) * X + η)) := h.trans (by gcongr)
  have h2 : k ^ 2 * δ * (k + 1) ≤ 1 / 32 := by
    have i1 : k ^ 2 * (k + 1) ≤ 2 * k ^ 4 := by nlinarith [pow_pos hk0 2, pow_pos hk0 3]
    nlinarith
  have h3 : k * δ ≤ 1 / 64 := by
    have i1 : k ≤ k ^ 4 := le_self_pow₀ hk (by norm_num)
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ X + Z + g)
  have h5 := mul_le_mul_of_nonneg_right h3 hX
  have h6 := mul_le_mul_of_nonneg_left hZ1 (by positivity : 0 ≤ k ^ 2)
  have h7 : X ≤ k ^ 2 * g + (X / 32 + k ^ 2 * T) + (X + Z + g) / 32 + (9 / 64 * X) + k * η := by
    have i1 : k ^ 2 * (2 * κ * X + T) = X / 32 + k ^ 2 * T := by linear_combination 2 * X * hκ1
    have i2 : k * (k * (g + Z) + k * δ * (X + Z + g) * (k + 1) + (3 * (δ + 2 * k * κ) * X + η)) =
        k ^ 2 * g + k ^ 2 * Z + k ^ 2 * δ * (k + 1) * (X + Z + g) + (3 * (k * δ * X) +
          6 * (k ^ 2 * κ) * X) + k * η := by ring
    rw [i2, hκ1] at h1
    linarith
  have h8 : Z ≤ X / 32 + T := by
    have i1 : κ ≤ 1 / 64 := by
      have : 1 * κ ≤ k ^ 2 * κ := mul_le_mul_of_nonneg_right (one_le_pow₀ hk) hκ0.le
      linarith
    have i2 := mul_le_mul_of_nonneg_right i1 hX
    linarith
  have h9 : 1 * (g + T) ≤ k ^ 2 * (g + T) :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ hk) (by positivity)
  have h10 : k * η ≤ k ^ 2 * η := mul_le_mul_of_nonneg_right hk2 hη
  have h11 : 0 ≤ k ^ 2 * η := by positivity
  linarith

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The rule of Leibniz for products with functions of the time. -/
theorem pathHessian_smul_time {A φ : ℝ → Y → ℍ[ℝ]} {b : ℝ → ℝ} {V : ℝ → Y → SpinorPair} {s t : ℝ}
    {y : Y} (hb : DifferentiableAt ℝ b t) (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2) (t, y)) :
    pathHessian he u s A φ (fun t y => b t • V t y) t y =
      b t • pathHessian he u s A φ V t y + pathSymbol s ((deriv b t : ℝ) : ℍ[ℝ]) (V t y) := by
  have h1 : pathGradient e (fun t _ => b t) t y = (deriv b t : ℝ) := by
    rw [pathGradient_eq]
    ext <;> simp [frameDeriv_fun_const, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [pathHessian_smul (f := fun t _ => b t)
    (hb.mdifferentiableAt.comp (t, y) mdifferentiableAt_fst) hV, h1]

omit [T2Space Y] in
include he in
/-- A bounded variation on an interval. -/
private theorem sqrt_setIntegral_le {K k r : ℝ} {V : ℝ → Y → SpinorPair} (hk : 0 ≤ k) (hK : K ≤ k)
    (hr : 0 ≤ r) (hV : ∀ t y, ‖V t y‖ ≤ r) :
    √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) ≤
      r * (1 + 2 * k * (frameVolume e).real Set.univ) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = (frameVolume e).real Set.univ := ⟨_, rfl⟩
  have hv0 : 0 ≤ v₀ := hv₀ ▸ measureReal_nonneg
  have i1 : (volume.prod (frameVolume e)) (Set.Icc (-K) K ×ˢ Set.univ) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  have i2 := norm_setIntegral_le_of_norm_le_const (f := fun p : ℝ × Y => ‖V p.1 p.2‖ ^ 2)
    (C := r ^ 2) i1 fun p _ => by
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hV p.1 p.2) 2
  have i3 : (volume.prod (frameVolume e)).real (Set.Icc (-K) K ×ˢ Set.univ) ≤ 2 * k * v₀ := by
    rw [measureReal_prod_prod, Real.volume_real_Icc, ← hv₀]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by positivity)) hv0
  rw [← hv₀]
  refine Real.sqrt_le_iff.2 ⟨by positivity, (Real.le_norm_self _).trans (i2.trans
    ((mul_le_mul_of_nonneg_left i3 (sq_nonneg r)).trans ?_))⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [(by positivity : 0 ≤ k * v₀)]) (sq_nonneg r)

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The linear and the quadratic part of the equations are continuous. -/
theorem continuous_add_pathQuadratic {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2) :
    Continuous fun p : ℝ × Y => pathHessian he u 1 A φ V p.1 p.2 +
      pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2) :=
  (contMDiff_pathHessian (he := he) hu hu0 hA hφ hV 1).continuous.add
    ((((contMDiff_quadraticBilin (contMDiff_direction he u hu hu0)).comp contMDiff_snd).clm_apply
      hV).clm_apply hV).continuous

/-- A variation, multiplied with a weight, is small if the value of the equations is small. -/
private theorem sum_pathMean_le {k K τ ρ δ κ ε l r s T η m : ℝ} {v n : ℝ → Y → Fin 3 → ℝ}
    {χ Λ : ℝ → Y → ℝ} {b : ℝ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {N : ℕ} {W : Fin N → ℝ → Y → SpinorPair}
    {V G : ℝ → Y → SpinorPair} (hk : 1 ≤ k)
    (hK : K ≤ k) (hκ : κ = 1 / (64 * k ^ 2)) (hδ : δ = 1 / (64 * k ^ 4)) (hε : 0 ≤ ε) (hl : 0 ≤ l)
    (hr : 0 ≤ r) (hη : 0 ≤ η)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hG : G = fun t y => pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y))
    (hs : HasSmallSquares he u v n K τ ρ χ Λ A φ) (hW : FixesTime he u K A φ W)
    (hVr : ∀ t y, ‖V t y‖ ≤ δ * Λ t y ∧ ‖V t y‖ ≤ r)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hb1 : ∀ t, b t ∈ Set.Icc 0 1)
    (hb0 : ∀ t, l ≤ |t - s| → b t = 0) (hbd : ∀ t, |deriv b t| ≤ κ * b t + ε)
    (hm : m = √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))))
    (h : ∀ i, |∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      pathMean e (W i) * (δ * m + η))
    (hT : 2 * ε * r * √(2 * l * (frameVolume e).real Set.univ) ≤ T) :
    pathMean e (fun t y => b t • V t y) + pathMean e (fun t y => deriv b t • V t y) +
      pathMean e (fun t y => b t • G t y) ≤
        4 * k ^ 2 * (pathMean e (fun t y => b t • G t y) + T + (η + 8 * k * ε * m)) := by
  have hk0 : 0 < k := by linarith
  have hK0 := hW.nonneg
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hm0 : 0 ≤ m := hm ▸ Real.sqrt_nonneg _
  have hkδ : k * δ ≤ 1 / 64 := by
    rw [hδ, mul_one_div, div_le_iff₀ (by positivity)]
    linarith [le_self_pow₀ hk four_ne_zero]
  have hkκ : k * κ ≤ 1 / 64 := by
    rw [hκ, mul_one_div, div_le_iff₀ (by positivity)]
    linarith [le_self_pow₀ hk two_ne_zero]
  have hKκ := (mul_le_mul_of_nonneg_right hK hκ0.le).trans hkκ
  have hδ1 := (le_mul_of_one_le_left hδ0.le hk).trans hkδ
  have hKδ := mul_le_mul_of_nonneg_right hK hδ0.le
  have hn := contMDiff_direction he u hu hu0
  have hGs : Continuous fun p : ℝ × Y => G p.1 p.2 :=
    hG ▸ continuous_add_pathQuadratic hu hu0 hA hφ hV
  obtain ⟨X, hX⟩ : ∃ X, X = pathMean e fun t y => b t • V t y := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = pathMean e fun t y => deriv b t • V t y := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = pathMean e fun t y => b t • G t y := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ pathMean_nonneg _
  have hZ0 : 0 ≤ Z := hZ ▸ pathMean_nonneg _
  have hg0 : 0 ≤ g := hg ▸ pathMean_nonneg _
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Y → SpinorPair, F = fun t y => b t • V t y := ⟨_, rfl⟩
  have hFt : IsTestField Set.univ F := by
    rw [hF]
    exact ⟨(hb.contMDiff.comp contMDiff_fst).smul hV,
      (hbc.isCompactPath_smul hb.continuous hV.continuous).2, Set.subset_univ _⟩
  -- the product with a test field
  have h1 (U : ℝ → Y → SpinorPair) (hU : IsTestField Set.univ U) :
      |∫ p : ℝ × Y, ⟪F p.1 p.2, pathHessian he u (-1) A φ U p.1 p.2⟫
        ∂(volume.prod (frameVolume e))| ≤ (k * (g + Z) + k * δ * (X + Z + g) * (k + 1)) *
          pathMean e (pathHessian he u (-1) A φ U) := by
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → Y → SpinorPair, Q = fun t y =>
      pathQuadratic (direction he u y) (V t y) (V t y) := ⟨_, rfl⟩
    have hQs : Continuous fun p : ℝ × Y => Q p.1 p.2 := by
      rw [hQ]
      exact ((((contMDiff_quadraticBilin hn).comp contMDiff_snd).clm_apply hV).clm_apply
        hV).continuous
    obtain ⟨H, hH⟩ : ∃ H : ℝ → Y → SpinorPair, H = fun t y =>
      pathHessian he u 1 A φ F t y - b t • pathHessian he u 1 A φ V t y := ⟨_, rfl⟩
    have hLV := (contMDiff_pathHessian (he := he) hu hu0 hA hφ hV 1).continuous
    have hHc : IsCompactPath H := by
      rw [hH]
      exact (hFt.pathHessian (he := he) hu hu0 hA hφ 1).isCompactPath.sub
        (hbc.isCompactPath_smul hb.continuous hLV)
    have hHn (t : ℝ) (y : Y) : ‖H t y‖ = ‖deriv b t • V t y‖ := by
      rw [hH, hF]
      simp only
      rw [pathHessian_smul_time (hb.differentiable (by simp) t) (hV.mdifferentiable (by simp) _),
        add_sub_cancel_left, norm_pathSymbol (.inl rfl), Quaternion.norm_coe, norm_smul,
        Real.norm_eq_abs]
    have hHZ : pathMean e H = Z := by
      rw [hZ]
      simp only [pathMean, hHn]
    have hbG := hbc.isCompactPath_smul hb.continuous hGs
    have hbQ := hbc.isCompactPath_smul hb.continuous hQs
    have hUc := hU.isCompactPath
    have i1 (p : ℝ × Y) : ⟪pathHessian he u 1 A φ F p.1 p.2, U p.1 p.2⟫ =
        ⟪b p.1 • G p.1 p.2, U p.1 p.2⟫ + ⟪H p.1 p.2, U p.1 p.2⟫ -
          ⟪b p.1 • Q p.1 p.2, U p.1 p.2⟫ := by
      rw [← inner_add_left, ← inner_sub_left, hH, hG, hQ]
      simp only [smul_add]
      congr 1
      abel
    have i2 := hbG.integrable_inner he hUc
    have i3 := hHc.integrable_inner he hUc
    have i4 := hbQ.integrable_inner he hUc
    have i5 := hbG.abs_integral_inner_le he hUc
    have i6 := hHc.abs_integral_inner_le he hUc
    have i7 := (hs b V δ (X + Z + g) hb hbc hV hδ0.le (by linarith) (fun t y => (hVr t y).1)
      (by linarith) (by linarith) (by rw [hG] at hg; linarith)).2.2 U hU
    have i8 : ∫ p : ℝ × Y, ⟪F p.1 p.2, pathHessian he u (-1) A φ U p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) =
          ((∫ p : ℝ × Y, ⟪b p.1 • G p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
            ∫ p : ℝ × Y, ⟪H p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
          ∫ p : ℝ × Y, b p.1 * ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2),
            U p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
      have i9 : Integrable (fun p : ℝ × Y => ⟪b p.1 • G p.1 p.2, U p.1 p.2⟫ +
        ⟪H p.1 p.2, U p.1 p.2⟫) (volume.prod (frameVolume e)) := i2.add i3
      rw [← integral_inner_pathHessian hu hu0 hA hφ hFt hU 1, integral_congr_ae (.of_forall i1),
        integral_sub i9 i4, integral_add i2 i3]
      simp only [real_inner_smul_left, hQ]
    obtain ⟨a, ha⟩ : ∃ a, a = pathMean e (pathHessian he u (-1) A φ U) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = pathMean e U := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := ha ▸ pathMean_nonneg _
    have hc0 : 0 ≤ c := hc ▸ pathMean_nonneg _
    have hca : c ≤ k * a := by
      rw [hc, ha]
      exact (hW.pathMean_le U hU).trans (mul_le_mul_of_nonneg_right hK (pathMean_nonneg _))
    rw [i8]
    rw [← hg, ← hc] at i5
    rw [hHZ, ← hc] at i6
    rw [← hc, ← ha] at i7
    rw [← ha]
    refine (abs_sub _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add i5 i6)) i7).trans ?_)
    have i9 := mul_le_mul_of_nonneg_left hca (add_nonneg hg0 hZ0)
    have i10 : K * δ * (X + Z + g) * (c + a) ≤ k * δ * (X + Z + g) * ((k + 1) * a) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hKδ (by positivity)) (by linarith) (by positivity)
        (by positivity)
    linarith
  have h2 := hW.pathMean_le_of_forall F (k * (g + Z) + k * δ * (X + Z + g) * (k + 1)) hFt
    (by positivity) h1
  have h3 (i : Fin N) := abs_integral_inner_smul_le he hK0 hκ0.le hε hδ0.le hη (b := b) (V := V)
    (W := W i) (by linarith) (by linarith) (hW.isTestField i).isCompactPath (hW.eq_zero i)
    hV.continuous hb hbc hb1 hbd hm (h i)
  have h4 := pathMean_deriv_smul_le he hκ0.le hε hl hr hV.continuous (fun t y => (hVr t y).2) hb hbc
    hb1 hb0 hbd
  rw [← hX, ← hZ] at h4
  rw [← hX] at h3
  rw [← hX, ← hZ, ← hg]
  rw [hF, ← hX] at h2
  refine sum_le_of_bounds hk hK hκ hδ hX0 hZ0 hg0 ((by positivity : 0 ≤ 2 * ε * r *
    √(2 * l * (frameVolume e).real Set.univ)).trans hT) (by positivity) (h4.trans (by linarith))
    (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) h2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hW.pathMean_pos i), div_le_iff₀' (hW.pathMean_pos i)]
  refine (h3 i).trans (mul_le_mul_of_nonneg_left ?_ (hW.pathMean_pos i).le)
  have h5 := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ κ * X)
  have h6 := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ ε * m)
  linarith

/-- **Solutions near a given field are slowly small**: if a variation is smaller than the field by a
constant factor and solves the equations up to a small error, then it is small on each interval. -/
theorem exists_windowFour_le_of_hasSmallSquares (K : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ τ τ' : ℝ, 0 < τ →
    3 * τ ≤ τ' → ∃ ρ₀ : ℝ, ∀ (v n : ℝ → Y → Fin 3 → ℝ) (ρ R : ℝ) (χ Λ : ℝ → Y → ℝ)
      (A φ : ℝ → Y → ℍ[ℝ]) {m : ℕ} (W : Fin m → ℝ → Y → SpinorPair) (V : ℝ → Y → SpinorPair),
      ρ₀ ≤ ρ → ρ ≤ R → Continuous (fun p : ℝ × Y => v p.1 p.2) →
      Continuous (fun p : ℝ × Y => n p.1 p.2) → Continuous (fun p : ℝ × Y => χ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
      HasSmallSquares he u v n K τ ρ χ Λ A φ → FixesTime he u K A φ W →
      (∀ t y, ‖V t y‖ ≤ δ * Λ t y ∧ ‖V t y‖ ≤ ρ ^ 2) →
      (∀ i, |∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
        pathMean e (W i) * (δ * √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2‖ ^ 2
          ∂(volume.prod (frameVolume e))) + ρ ^ (τ - 1))) →
      (∀ s, |s| ≤ R → windowMean e (fun t y => pathHessian he u 1 A φ V t y +
        pathQuadratic (direction he u y) (V t y) (V t y)) s ≤ ρ ^ (τ - 1)) →
      ∀ s, |s| ≤ R / 2 → windowFour e V s ≤ ρ ^ (τ' - 1 / 2) ∧
        windowFour e (fastVariation he u v n χ V) s ≤ ρ ^ (τ' - 1) := by
  have := isFiniteMeasure_frameVolume he
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨k, hk1, hKk⟩ : ∃ k, 1 ≤ k ∧ K ≤ k := ⟨max 1 K, le_max_left _ _, le_max_right _ _⟩
  have hk0 : 0 < k := by linarith
  have hk2 := one_le_pow₀ hk1 (n := 2)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = (frameVolume e).real Set.univ := ⟨_, rfl⟩
  have hv0 : 0 ≤ v₀ := hv₀ ▸ measureReal_nonneg
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + 8 * k * (1 + 2 * k * v₀) := ⟨_, rfl⟩
  refine ⟨1 / (64 * k ^ 4), by positivity, fun τ τ' hτ0 hτ => ?_⟩
  obtain ⟨ρ₀, hρ', hρ₀⟩ := exists_weight_of_lt he (k := 1) (κ := 1 / (64 * k ^ 2)) (τ := τ)
    (τ' := τ' - τ) (by positivity) (by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith) (by linarith) (8 * k ^ 2 * c)
  refine ⟨ρ₀, fun v n ρ R χ Λ A φ N W V hρ hR hv hm hχ hA hφ hV hs hW hVδ hWV hG s hsR => ?_⟩
  obtain ⟨G, hGd⟩ : ∃ G : ℝ → Y → SpinorPair, G = fun t y => pathHessian he u 1 A φ V t y +
    pathQuadratic (direction he u y) (V t y) (V t y) := ⟨_, rfl⟩
  have hGs : Continuous fun p : ℝ × Y => G p.1 p.2 :=
    hGd ▸ continuous_add_pathQuadratic hu hu0 hA hφ hV
  rw [← hGd] at hG
  obtain ⟨b, ε, l, hε, hl, hb, hbc, hb1, hb0, hb2, hbd, -, hB⟩ := hρ₀ ρ R s G hρ hR hsR hGs hG
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨m, hm'⟩ : ∃ m, m = √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2‖ ^ 2
    ∂(volume.prod (frameVolume e))) := ⟨_, rfl⟩
  rw [← hm'] at hWV
  have hm1 : m ≤ ρ ^ 2 * (1 + 2 * k * v₀) := by
    rw [hm', hv₀]
    exact sqrt_setIntegral_le (he := he) hk0.le hKk (sq_nonneg ρ) fun t y => (hVδ t y).2
  have h1 := sum_pathMean_le (he := he) hu hu0 hk1 hKk rfl rfl hε hl (sq_nonneg ρ) (by positivity)
    hA hφ hV hGd hs hW hVδ hb hbc hb1 hb0 hbd hm' hWV le_rfl
  obtain ⟨S, hS⟩ : ∃ S, S = pathMean e (fun t y => b t • V t y) +
    pathMean e (fun t y => deriv b t • V t y) + pathMean e (fun t y => b t • G t y) := ⟨_, rfl⟩
  have hS1 := pathMean_nonneg (e := e) fun t y => b t • V t y
  have hS2 := pathMean_nonneg (e := e) fun t y => deriv b t • V t y
  have hS3 := pathMean_nonneg (e := e) fun t y => b t • G t y
  rw [← hS] at h1
  have h2 : 2 * S ≤ ρ ^ (τ' - τ - 1) := by
    obtain ⟨T, hT⟩ : ∃ T, T = 2 * ε * ρ ^ 2 * √(2 * l * (frameVolume e).real Set.univ) := ⟨_, rfl⟩
    have hT0 : 0 ≤ T := by rw [hT]; positivity
    rw [← hT] at h1 hB
    have i1 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 8 * k * ε)
    have i2 : 0 ≤ ρ ^ (τ - 1) := by positivity
    have i3 : 0 ≤ 8 * k * (1 + 2 * k * v₀) * (pathMean e (fun t y => b t • G t y) + T +
      ρ ^ (τ - 1)) + ε * ρ ^ 2 := by positivity
    have i4 : pathMean e (fun t y => b t • G t y) + T + (ρ ^ (τ - 1) + 8 * k * ε * m) ≤
        c * (pathMean e (fun t y => b t • G t y) + T + ρ ^ (τ - 1) + ε * ρ ^ 2) := by
      rw [hc]
      linarith
    have i5 := mul_le_mul_of_nonneg_left i4 (by positivity : 0 ≤ 4 * k ^ 2)
    linarith
  obtain ⟨h3, h4, -⟩ := hs b V (1 / (64 * k ^ 4)) S hb hbc hV (by positivity) (by
        rw [mul_one_div, div_le_one (by positivity)]
        linarith [le_self_pow₀ hk1 four_ne_zero]) (fun t y => (hVδ t y).1) (by linarith)
    (by linarith) (by rw [hGd] at hS hS3; linarith)
  have h5 := windowFour_le_two_mul (he := he) hb.continuous hbc hb2 hV.continuous
  have h6 := windowFour_le_two_mul (he := he) hb.continuous hbc hb2
    (continuous_fastVariation hn.continuous hv hm hχ hV.continuous)
  refine ⟨h5.trans ?_, h6.trans ?_⟩
  · have i1 : ρ ^ (τ' - 1 / 2) = ρ ^ (1 / 2 + τ) * ρ ^ (τ' - τ - 1) := by
      rw [← Real.rpow_add hρ0]
      ring_nf
    rw [i1]
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ρ ^ (1 / 2 + τ))]
  · have i1 : ρ ^ (τ' - 1) = ρ ^ τ * ρ ^ (τ' - τ - 1) := by
      rw [← Real.rpow_add hρ0]
      ring_nf
    rw [i1]
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ρ ^ τ)]

/-- **Solutions near a given field are small in mean square**: if a variation is smaller than the
field by a constant factor and solves the equations up to a small error, then it is small on a given
interval. -/
theorem exists_sqrt_setIntegral_le_of_hasSmallMeans (K : ℝ) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) : ∃ δ : ℝ,
    0 < δ ∧ ∀ τ : ℝ, τ < 1 → ∃ ρ₀ : ℝ, ∀ (ρ R : ℝ) (Λ : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ])
      (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ → ρ ≤ R →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
      HasSmallMeans he u K Λ A φ → (∀ t y, ‖V t y‖ ≤ δ * Λ t y ∧ ‖V t y‖ ≤ ρ ^ 2) →
      (∀ s, |s| ≤ R → windowMean e (fun t y => pathHessian he u 1 A φ V t y +
        pathQuadratic (direction he u y) (V t y) (V t y)) s ≤ ρ ^ (τ - 1)) →
      √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) ≤
        δ₁ := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨k, hk1, hKk⟩ : ∃ k, 1 ≤ k ∧ K ≤ k := ⟨max 1 K, le_max_left _ _, le_max_right _ _⟩
  have hk0 : 0 < k := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 δ₁ / (64 * k ^ 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ2 : 64 * k ^ 2 * δ = min 1 δ₁ := by rw [hδ]; field_simp
  refine ⟨δ, hδ0, fun τ hτ => ?_⟩
  obtain ⟨ρ₀, hρ', hρ₀⟩ := exists_weight_of_lt he (k := k) (κ := 1 / (8 * k)) (τ := τ)
    (τ' := 1) (by positivity) (by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith) hτ (8 * k / δ₁)
  refine ⟨ρ₀, fun ρ R Λ A φ V hρ hR hA hφ hV hs hVδ hG => ?_⟩
  obtain ⟨G, hGd⟩ : ∃ G : ℝ → Y → SpinorPair, G = fun t y => pathHessian he u 1 A φ V t y +
    pathQuadratic (direction he u y) (V t y) (V t y) := ⟨_, rfl⟩
  have hGs : Continuous fun p : ℝ × Y => G p.1 p.2 :=
    hGd ▸ continuous_add_pathQuadratic hu hu0 hA hφ hV
  rw [← hGd] at hG
  obtain ⟨b, ε, l, hε, hl, hb, hbc, hb1, hb0, hb2, hbd, hbi, hB⟩ := hρ₀ ρ R 0 G hρ hR
    (by rw [abs_zero]; linarith) hGs hG
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = pathMean e fun t y => b t • V t y := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = pathMean e fun t y => b t • G t y := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * ε * ρ ^ 2 * √(2 * l * (frameVolume e).real Set.univ) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ pathMean_nonneg _
  have hg0 : 0 ≤ g := hg ▸ pathMean_nonneg _
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have h1 : √(∫ t, (b t ^ 2 + deriv b t ^ 2)) ≤ 8 * k := by
    have i1 : 1 / (8 * k) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have i2 := pow_le_pow_left₀ (by positivity) (add_le_add_left i1 1) 2
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at hbi
    have i3 := mul_le_mul_of_nonneg_right i2 (by positivity : 0 ≤ 8 * k)
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have h2 := pathMean_deriv_smul_le he (by positivity) hε hl (sq_nonneg ρ) hV.continuous
    (fun t y => (hVδ t y).2) hb hbc hb1 hb0 hbd
  rw [← hX, ← hT] at h2
  have h3 := hs b V δ (2 * (1 / (8 * k)) * X + T + g) hb hbc hV hδ0.le (by
      have i1 := mul_le_mul_of_nonneg_right hKk hδ0.le
      have i2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hk1 two_ne_zero) hδ0.le
      linarith [min_le_left 1 δ₁, (by positivity : 0 ≤ k ^ 2 * δ)]) (fun t y => (hVδ t y).1)
    (h2.trans (le_add_of_nonneg_right hg0)) (by
      rw [hGd] at hg
      exact hg.ge.trans (le_add_of_nonneg_left (by positivity)))
  rw [← hX] at h3
  rw [← hg, ← hT, sub_self, Real.rpow_zero, div_mul_eq_mul_div, div_le_one hδ₁] at hB
  have h4 : 2 * X ≤ δ₁ := by
    have i1 : X ≤ k * (δ * (8 * k) + (2 * (1 / (8 * k)) * X + T + g)) :=
      h3.trans (mul_le_mul hKk (by gcongr) (by positivity) hk0.le)
    have i2 : k * (δ * (8 * k) + (2 * (1 / (8 * k)) * X + T + g)) =
        8 * k ^ 2 * δ + X / 4 + k * (T + g) := by
      field_simp
      ring
    have i3 : 0 ≤ k * ρ ^ (τ - 1) + k * (ε * ρ ^ 2) := by positivity
    linarith [min_le_right 1 δ₁]
  refine le_trans ?_ h4
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Y → SpinorPair, F = fun t y => b t • V t y := ⟨_, rfl⟩
  have hc : IsCompactPath F := hF ▸ hbc.isCompactPath_smul hb.continuous hV.continuous
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hi {f : ℝ × Y → SpinorPair} (hf : Continuous f) : IntegrableOn (fun p => ‖f p‖ ^ 2)
      (Set.Icc (-K) K ×ˢ Set.univ) (volume.prod (frameVolume e)) :=
    (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  refine Real.sqrt_le_iff.2 ⟨by positivity, (setIntegral_mono_on (hi hV.continuous)
    ((hi hc.1).const_mul 4) (measurableSet_Icc.prod .univ) fun p hp => ?_).trans ?_⟩
  · have i1 := hb2 p.1 (by
      rw [sub_zero]
      exact (abs_le.2 hp.1).trans hKk)
    rw [hF, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
    have i2 : 1 ≤ 4 * b p.1 ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right i2 (sq_nonneg ‖V p.1 p.2‖)]
  · rw [integral_const_mul, hX, ← hF, mul_pow, pathMean,
      Real.sq_sqrt (integral_nonneg fun p => by positivity)]
    norm_num
    exact setIntegral_le_integral ((hc.memLp he 2).integrable_norm_pow two_ne_zero)
      (.of_forall fun p => by positivity)

end SeibergWitten.VortexSurface
