/-
Two solutions of the Seiberg-Witten equations near the same field.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FixesTime
import Canon.Lemmas.SeibergWitten.VortexSurface.PathProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSum
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformlyOnto

/-!
# Two solutions near the same field

On the product of the line with a closed three-manifold let the linearised Seiberg-Witten equations
satisfy uniform estimates at a connection and a spinor, and let a field fix the time of solutions.
Then two solutions near this connection and spinor that have the same time are close to each other,
since their difference solves the linearised equations up to a product of small variations.

## Main results

* `SeibergWitten.VortexSurface.IsUniformlyOnto.abs_integral_le_of_product`: solutions of the
  linearised equations up to a product.
* `SeibergWitten.VortexSurface.exists_windowMean_sub_le`: the difference of two solutions.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The arithmetic of the estimate of products. -/
private theorem product_bounds {z w X Z P P' q l s : ℝ} (hz : 8 ≤ z) (hw : z ^ 8 ≤ w) (hX : 0 ≤ X)
    (hZ : 0 ≤ Z) (hl0 : 0 ≤ l) (hq : q ≤ 2 * (z / w ^ 4) * P) (hl : l ≤ Z + q)
    (hP2 : P ^ 2 ≤ z * (w ^ 8 * X * (X + l) + l ^ 2)) (hP' : P' ≤ z * (X + l))
    (hs : s ≤ 2 * (z / w ^ 4 * P' + z / w ^ 8 * P)) :
    z * (s + q / w ^ 2) ≤ (X + Z) / w := by
  have hz1 : 1 ≤ z := by linarith
  have hw1 : 1 ≤ w := (one_le_pow₀ hz1).trans hw
  have hw0 : 0 < w := by linarith
  have h1 : P ≤ 4 * z ^ 2 * w ^ 4 * (X + Z) := by
    have h2 : l ≤ Z + 2 * (z / w ^ 4) * P := hl.trans (by linarith)
    have h3 : P ^ 2 ≤ z * (w ^ 8 * X * (X + (Z + 2 * (z / w ^ 4) * P)) +
        (Z + 2 * (z / w ^ 4) * P) ^ 2) := hP2.trans (by gcongr)
    have h4 : z * (w ^ 8 * X * (2 * (z / w ^ 4) * P)) ≤ 4 * z ^ 4 * w ^ 8 * X ^ 2 + P ^ 2 / 4 := by
      have h5 : z * (w ^ 8 * X * (2 * (z / w ^ 4) * P)) = 2 * z ^ 2 * w ^ 4 * X * P := by
        field_simp
      rw [h5]
      nlinarith [sq_nonneg (2 * z ^ 2 * w ^ 4 * X - P / 2)]
    have h6 : z * (2 * (z / w ^ 4) * P) ^ 2 ≤ P ^ 2 / 8 := by
      have h7 : z * (2 * (z / w ^ 4) * P) ^ 2 = 4 * z ^ 3 / w ^ 8 * P ^ 2 := by
        field_simp
        ring
      have h8 : 4 * z ^ 3 / w ^ 8 ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
        calc 4 * z ^ 3 * 8 ≤ 8 ^ 5 * z ^ 3 := by
              have := pow_pos (zero_lt_one.trans_le hz1) 3
              linarith
          _ ≤ z ^ 5 * z ^ 3 := by gcongr
          _ = z ^ 8 := by ring
          _ ≤ w ^ 8 := hw.trans (le_self_pow₀ hw1 (by norm_num))
      rw [h7]
      exact (mul_le_mul_of_nonneg_right h8 (sq_nonneg P)).trans_eq (by ring)
    have h12 : z * (Z + 2 * (z / w ^ 4) * P) ^ 2 ≤ 2 * z * Z ^ 2 + P ^ 2 / 4 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ z) (sq_nonneg (Z - 2 * (z / w ^ 4) * P))]
    have h13 : P ^ 2 ≤ 2 * (z * (w ^ 8 * X * (X + Z))) + 8 * z ^ 4 * w ^ 8 * X ^ 2 +
        4 * z * Z ^ 2 := by linarith
    refine (abs_le_of_sq_le_sq' (h13.trans ?_) (by positivity)).2
    have h14 : z ≤ z ^ 4 := le_self_pow₀ hz1 (by norm_num)
    have h15 : 1 ≤ w ^ 8 := one_le_pow₀ hw1
    have h16 : z * (w ^ 8 * X * (X + Z)) ≤ z ^ 4 * (w ^ 8 * X * (X + Z)) := by gcongr
    have h17 : z * Z ^ 2 ≤ z ^ 4 * (w ^ 8 * Z ^ 2) := by
      gcongr
      exact le_mul_of_one_le_left (sq_nonneg Z) h15
    calc _ ≤ z ^ 4 * w ^ 8 * (10 * X ^ 2 + 2 * X * Z + 4 * Z ^ 2) := by linarith
      _ ≤ z ^ 4 * w ^ 8 * (16 * (X + Z) ^ 2) := by
          gcongr
          nlinarith [mul_nonneg hX hZ]
      _ = _ := by ring
  have h2 : q ≤ 8 * z ^ 3 * (X + Z) := by
    calc q ≤ 2 * (z / w ^ 4) * (4 * z ^ 2 * w ^ 4 * (X + Z)) := hq.trans (by gcongr)
      _ = _ := by field_simp; ring
  have h3 : P' ≤ 9 * z ^ 4 * (X + Z) := by
    calc P' ≤ z * (X + (Z + 8 * z ^ 3 * (X + Z))) := hP'.trans (by gcongr; linarith)
      _ = (z + 8 * z ^ 4) * (X + Z) := by ring
      _ ≤ (z ^ 4 + 8 * z ^ 4) * (X + Z) := by
          gcongr
          exact le_self_pow₀ hz1 (by norm_num)
      _ = _ := by ring
  have h4 : s ≤ 26 * z ^ 5 / w ^ 4 * (X + Z) := by
    calc s ≤ 2 * (z / w ^ 4 * (9 * z ^ 4 * (X + Z)) +
          z / w ^ 8 * (4 * z ^ 2 * w ^ 4 * (X + Z))) := hs.trans (by gcongr)
      _ = (18 * z ^ 5 + 8 * z ^ 3) / w ^ 4 * (X + Z) := by field_simp; ring
      _ ≤ (18 * z ^ 5 + 8 * z ^ 5) / w ^ 4 * (X + Z) := by
          gcongr
          norm_num
      _ = _ := by ring
  have h5 : 34 * z ^ 6 ≤ w := by
    calc 34 * z ^ 6 ≤ 8 ^ 2 * z ^ 6 := by gcongr; norm_num
      _ ≤ z ^ 2 * z ^ 6 := by gcongr
      _ = z ^ 8 := by ring
      _ ≤ w := hw
  calc z * (s + q / w ^ 2) ≤ z * (26 * z ^ 5 / w ^ 4 * (X + Z) + 8 * z ^ 3 * (X + Z) / w ^ 2) := by
        gcongr
    _ = (26 * z ^ 6 / w ^ 2 + 8 * z ^ 4) * (X + Z) / w ^ 2 := by field_simp
    _ ≤ (26 * z ^ 6 / 1 + 8 * z ^ 6) * (X + Z) / w ^ 2 := by
        gcongr
        · exact one_le_pow₀ hw1
        · norm_num
    _ = 34 * z ^ 6 * ((X + Z) / w ^ 2) := by ring
    _ ≤ w * ((X + Z) / w ^ 2) := by gcongr
    _ = (X + Z) / w := by field_simp

/-- The arithmetic of the estimate of differences. -/
private theorem difference_bound {k K w X Z q m η : ℝ} (hk1 : 1 ≤ k) (hK : K ≤ k) (hw : 8 * k ≤ w)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hm : m ≤ X)
    (hq : q ≤ 1 / (8 * k) * m + η) (h : X ≤ K * (k * Z + (X + Z) / w + q)) :
    X ≤ 2 * k ^ 2 * Z + 2 * k * η := by
  have hk0 : 0 < k := by linarith
  have hw0 : 0 < w := by linarith
  have h1 : (X + Z) / w ≤ (X + Z) / (8 * k) := by gcongr
  have h2 : X ≤ k * (k * Z + (X + Z) / (8 * k) + (1 / (8 * k) * X + η)) := by
    refine h.trans ((mul_le_mul_of_nonneg_right hK (by positivity)).trans ?_)
    gcongr
    exact hq.trans (by gcongr)
  have h3 : k * (k * Z + (X + Z) / (8 * k) + (1 / (8 * k) * X + η)) =
      k ^ 2 * Z + X / 4 + Z / 8 + k * η := by
    field_simp
    ring
  have h4 : 1 * Z ≤ k ^ 2 * Z := by
    gcongr
    nlinarith
  linarith [mul_nonneg hk0.le hη]

/-- Cut-off functions on long intervals. -/
private theorem exists_cutoff : ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧
    (∀ t, c t ∈ Set.Icc 0 1) ∧ (∀ t, |t| ≤ R → c t = 1) ∧ (∀ t, 2 * R ≤ |t| → c t = 0) ∧
      ∀ t, |deriv c t| ≤ M / R := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, ‖deriv β t‖ ≤ M :=
    (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support β.hasCompactSupport.deriv
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun R hR => ⟨fun t => β (R⁻¹ * t),
    hβ.comp (contDiff_const.mul contDiff_id), fun t => ⟨β.nonneg, β.le_one⟩,
    fun t ht => β.one_of_mem_closedBall ?_, fun t ht => β.zero_of_le_dist ?_, fun t => ?_⟩⟩
  · rwa [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hR),
      inv_mul_le_one₀ hR]
  · rwa [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_eq_div,
      le_div_iff₀ hR]
  · rw [deriv_comp_mul_left R⁻¹ β t, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hR),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 hR.le)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ} {χ : ℝ → Y → ℝ}
  {A φ : ℝ → Y → ℍ[ℝ]} {S F G U : ℝ → Y → SpinorPair}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- Solutions of the linearised equations up to a product `Q` with a slowly small variation `S`. -/
theorem IsUniformlyOnto.abs_integral_le_of_product (h : IsUniformlyOnto he u v m τ ρ χ A φ)
    (hv : Continuous fun p : ℝ × Y => v p.1 p.2)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hρ : 8 ≤ ρ ^ τ) (hτ : 64 * τ ≤ 1) (hρ1 : 1 ≤ ρ) (hS : Continuous fun p : ℝ × Y => S p.1 p.2)
    (hSs : IsSlowlySmall he u v m τ ρ χ S) (hF : IsTestField Set.univ F)
    (hG : IsTestField Set.univ G) {Q : ℝ → Y → SpinorPair}
    (hFG : ∀ t y, pathHessian he u 1 A φ F t y = G t y - Q t y)
    (hQ : ∀ t y, ‖Q t y‖ ≤ 2 * (‖S t y‖ * ‖F t y‖))
    (hQs : ∀ t y, ‖χ t y • slowValue (v t y) (m t y) (direction he u y) (Q t y)‖ ≤
      2 * (‖S t y‖ * ‖fastVariation he u v m χ F t y‖ +
        ‖fastVariation he u v m χ S t y‖ * ‖F t y‖)) (hU : IsTestField Set.univ U) :
    |∫ p : ℝ × Y, ⟪F p.1 p.2, pathHessian he u (-1) A φ U p.1 p.2⟫
      ∂(volume.prod (frameVolume e))| ≤ pathMean e G * pathMean e U +
        (pathMean e F + pathMean e G) / ρ ^ (1 / 8 : ℝ) *
          pathMean e (pathHessian he u (-1) A φ U) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hn := (contMDiff_direction he u hu hu0).continuous
  have hf {W : ℝ → Y → SpinorPair} (hW : Continuous fun p : ℝ × Y => W p.1 p.2) :
      Continuous fun p : ℝ × Y => fastVariation he u v m χ W p.1 p.2 :=
    continuous_fastMap hv h.continuous_plane h.continuous_cutoff hn hW
  have hL := hF.pathHessian (he := he) hu hu0 hA hφ 1
  have hQt : IsTestField Set.univ Q := by
    rw [show Q = fun t y => G t y - pathHessian he u 1 A φ F t y from
      funext₂ fun t y => by rw [hFG, sub_sub_cancel]]
    exact hG.sub hL
  have hq : pathMean e Q ≤ 2 * ρ ^ (τ - 1 / 2) * pathFour e F :=
    hF.isCompactPath.pathMean_le_of_windowFour_le he hS (by norm_num) (fun s => (hSs s).1) hQ
  have hs : pathMean e (fun t y => χ t y • slowValue (v t y) (m t y) (direction he u y) (Q t y)) ≤
      2 * (ρ ^ (τ - 1 / 2) * pathFour e (fastVariation he u v m χ F) +
        ρ ^ (τ - 1) * pathFour e F) :=
    pathMean_slowValue_le_mul (he := he) hS (hf hS) hF.isCompactPath
      (hF.isCompactPath.of_eq_zero (hf hF.1.continuous) fun t y h0 =>
        (congrArg (fastMap he u v m χ t y) h0).trans (map_zero _)) (by norm_num : (0 : ℝ) ≤ 2)
      (fun s => (hSs s).1) (fun s => (hSs s).2) hQs
  have hl : pathMean e (pathHessian he u 1 A φ F) ≤ pathMean e G + pathMean e Q := by
    have h1 := (hG.isCompactPath.norm_le_add he hQt.isCompactPath zero_le_one zero_le_one
      (h := pathHessian he u 1 A φ F) fun t y => by
        rw [hFG, one_mul, one_mul]
        exact norm_sub_le _ _).1
    linarith
  have hw (k : ℕ) : (ρ ^ (1 / 8 : ℝ)) ^ k = ρ ^ (k / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    ring_nf
  have hw8 : (ρ ^ (1 / 8 : ℝ)) ^ 8 = ρ := by
    rw [hw]
    norm_num
  have hz4 : ρ ^ τ / (ρ ^ (1 / 8 : ℝ)) ^ 4 = ρ ^ (τ - 1 / 2) := by
    rw [hw, ← Real.rpow_sub hρ0]
    norm_num
  have hz8 : ρ ^ τ / (ρ ^ (1 / 8 : ℝ)) ^ 8 = ρ ^ (τ - 1) := by
    rw [hw, ← Real.rpow_sub hρ0]
    norm_num
  have hw2 : ρ ^ (-1 / 4 : ℝ) = ((ρ ^ (1 / 8 : ℝ)) ^ 2)⁻¹ := by
    rw [hw, ← Real.rpow_neg hρ0.le]
    norm_num
  have h1 := h.pathFour_sq_le F hF
  have h2 := product_bounds (z := ρ ^ τ) (w := ρ ^ (1 / 8 : ℝ)) hρ (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
      exact Real.rpow_le_rpow_of_exponent_le hρ1 (by push_cast; linarith))
    (pathMean_nonneg F) (pathMean_nonneg G) (pathMean_nonneg _)
    (by rwa [hz4]) hl (by rwa [hw8]) (h.pathFour_fastVariation_le F hF) (hs.trans_eq (by
      rw [hz4, hz8]))
  have h3 := h.abs_inner_le Q U hQt hU
  have h8 : ∫ p : ℝ × Y, ⟪F p.1 p.2, pathHessian he u (-1) A φ U p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) =
        (∫ p : ℝ × Y, ⟪G p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
          ∫ p : ℝ × Y, ⟪Q p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
    rw [← integral_inner_pathHessian hu hu0 hA hφ hF hU, ← integral_sub
      (hG.isCompactPath.integrable_inner he hU.isCompactPath)
      (hQt.isCompactPath.integrable_inner he hU.isCompactPath)]
    exact integral_congr_ae (.of_forall fun p => by simp only [hFG, inner_sub_left])
  rw [h8]
  refine (abs_sub _ _).trans (add_le_add (hG.isCompactPath.abs_integral_inner_le he
    hU.isCompactPath) (h3.trans (mul_le_mul_of_nonneg_right ?_ (pathMean_nonneg _))))
  rwa [hw2, ← div_eq_inv_mul]

/-- Solutions of the linearised equations up to the quadratic term with a slowly small variation. -/
theorem IsUniformlyOnto.abs_integral_le_of_quadratic (h : IsUniformlyOnto he u v m τ ρ χ A φ)
    (hv : Continuous fun p : ℝ × Y => v p.1 p.2) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hρ : 8 ≤ ρ ^ τ) (hτ : 64 * τ ≤ 1) (hρ1 : 1 ≤ ρ) (hS : Continuous fun p : ℝ × Y => S p.1 p.2)
    (hSs : IsSlowlySmall he u v m τ ρ χ S) (hF : IsTestField Set.univ F)
    (hG : IsTestField Set.univ G) (hFG : ∀ t y, pathHessian he u 1 A φ F t y =
      G t y - pathQuadratic (direction he u y) (S t y) (F t y)) (hU : IsTestField Set.univ U) :
    |∫ p : ℝ × Y, ⟪F p.1 p.2, pathHessian he u (-1) A φ U p.1 p.2⟫
      ∂(volume.prod (frameVolume e))| ≤ pathMean e G * pathMean e U +
        (pathMean e F + pathMean e G) / ρ ^ (1 / 8 : ℝ) *
          pathMean e (pathHessian he u (-1) A φ U) :=
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  h.abs_integral_le_of_product hu hu0 hv hA hφ hρ hτ hρ1 hS hSs hF hG hFG
    (fun _ y => norm_pathQuadratic_le_mul (hn1 y) _ _) (fun t y =>
      norm_smul_slowValue_pathQuadratic_le (hv1 t y) (h.dotProduct_plane_le t y) (hn1 y) (S t y)
        (F t y) (h.cutoff_mem t y)) hU

omit [T2Space Y] hu hu0 in
/-- Functions that are bounded and zero outside an interval. -/
private theorem pathMean_le_of_norm_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {b R : ℝ} (hb : 0 ≤ b)
    (hR : 0 ≤ R) (h : ∀ t y, ‖F t y‖ ≤ b) (h0 : ∀ t y, R < |t| → F t y = 0) :
    pathMean e F ≤ b * (√(2 * R) * √((frameVolume e).real Set.univ)) := by
  have := isFiniteMeasure_frameVolume he
  rw [pathMean, ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hb, ← Real.sqrt_mul (sq_nonneg b),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Icc (-R) R ×ˢ Set.univ) fun p hp => by
        rw [h0 p.1 p.2 (not_le.1 fun h => hp ⟨abs_le.1 h, trivial⟩)]
        simp]
  have h1 : (volume.prod (frameVolume e)) (Set.Icc (-R) R ×ˢ Set.univ) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  refine Real.sqrt_le_sqrt ((Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const
    (C := b ^ 2) h1 fun p _ => ?_).trans_eq ?_))
  · rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2
  · rw [measureReal_prod_prod, Real.volume_real_Icc, max_eq_left (by linarith)]
    ring

omit [T2Space Y] hu hu0 in
/-- A small variation that is cut off. -/
private theorem isSlowlySmall_smul {V : ℝ → Y → SpinorPair} {c : ℝ → ℝ} {R : ℝ}
    (hn : Continuous (direction he u)) (hv : Continuous fun p : ℝ × Y => v p.1 p.2)
    (hm : Continuous fun p : ℝ × Y => m p.1 p.2) (hχ : Continuous fun p : ℝ × Y => χ p.1 p.2)
    (hV : Continuous fun p : ℝ × Y => V p.1 p.2) (hc : Continuous c) (hc1 : ∀ t, |c t| ≤ 1)
    (hc0 : ∀ t, R ≤ |t| + 1 → c t = 0) (hρ : 0 ≤ ρ)
    (h : ∀ s, |s| ≤ R → windowFour e V s ≤ ρ ^ (τ - 1 / 2) ∧
      windowFour e (fastVariation he u v m χ V) s ≤ ρ ^ (τ - 1)) :
    IsSlowlySmall he u v m τ ρ χ fun t y => c t • V t y := by
  have h1 {f : ℝ → Y → SpinorPair} (hf : Continuous fun p : ℝ × Y => f p.1 p.2) {B s : ℝ}
      (hB : 0 ≤ B) (h : |s| ≤ R → windowFour e f s ≤ B) :
      windowFour e (fun t y => c t • f t y) s ≤ B := by
    rcases le_or_gt |s| R with hs | hs
    · have h2 := windowFour_le_add he hf hf (h := fun t y => c t • f t y)
        ((hc.comp continuous_fst).smul hf) zero_le_one le_rfl (fun t y => by
          rw [norm_smul, zero_mul, add_zero]
          exact mul_le_mul_of_nonneg_right (hc1 t) (norm_nonneg _)) s
      linarith [h hs]
    · rw [windowFour, setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_, Real.sqrt_zero,
        Real.sqrt_zero]
      · exact hB
      · rw [hc0 p.1, zero_smul, norm_zero, zero_pow four_ne_zero]
        rcases lt_abs.1 hs with h2 | h2
        · linarith [le_abs_self p.1, hp.1.1]
        · linarith [neg_abs_le p.1, hp.1.2]
  have h2 : fastVariation he u v m χ (fun t y => c t • V t y) =
      fun t y => c t • fastVariation he u v m χ V t y := funext₂ fun t y => by
    simp only [fastVariation, (isLinearMap_slowPart _ _ _).map_smul, smul_sub, smul_comm (c t)]
  refine fun s => ⟨h1 hV (by positivity) fun hs => (h s hs).1, ?_⟩
  rw [h2]
  exact h1 (continuous_fastVariation hn hv hm hχ hV) (by positivity) fun hs => (h s hs).2

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] hu hu0 in
/-- The difference of two variations, with a function of the time as a factor. -/
private theorem pathHessian_smul_sub {V V' : ℝ → Y → SpinorPair} {c : ℝ → ℝ} {t : ℝ} {y : Y}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hV' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V' p.1 p.2)
    (hc : ContDiff ℝ ∞ c) : pathHessian he u 1 A φ (fun t y => c t • (V t y - V' t y)) t y =
      c t • (pathHessian he u 1 A φ V t y + pathQuadratic (direction he u y) (V t y) (V t y) -
        (pathHessian he u 1 A φ V' t y + pathQuadratic (direction he u y) (V' t y) (V' t y))) +
      pathSymbol 1 ((deriv c t : ℝ) : ℍ[ℝ]) (V t y - V' t y) -
        pathQuadratic (direction he u y) (V t y + V' t y) (c t • (V t y - V' t y)) := by
  have h1 : pathGradient e (fun t _ => c t) t y = (deriv c t : ℝ) := by
    rw [pathGradient_eq]
    ext <;> simp [frameDeriv_fun_const, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 : pathQuadratic (direction he u y) (V t y) (V' t y) =
      pathQuadratic (direction he u y) (V' t y) (V t y) := by
    rw [pathQuadratic, pathQuadratic, add_comm ((V t y).snd * _ * _), add_comm ((V t y).fst * _)]
  rw [pathHessian_smul (f := fun t _ => c t)
    ((hc.contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp))
    ((hV.sub hV').mdifferentiableAt (by simp)), h1,
    pathHessian_sub (hV.mdifferentiableAt (by simp)) (hV'.mdifferentiableAt (by simp))]
  simp only [← quadraticBilin_apply, map_add, map_sub, map_smul, add_apply] at h2 ⊢
  rw [h2]
  module

/-- **The difference of two solutions.** Let the small variations `V` and `V'` solve the equations
between the times `-R` and `R`, with errors that differ by at most `η`. If `V` and `V'` have nearly
the same time, then they are close to each other after the time zero. -/
theorem exists_windowMean_sub_le (K : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ → 128 * τ ≤ 1 →
    ∃ C : ℝ, ∀ (v n : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) (ρ R η : ℝ) (A φ : ℝ → Y → ℍ[ℝ])
      {m : ℕ} (W : Fin m → ℝ → Y → SpinorPair) (V V' : ℝ → Y → SpinorPair), C ≤ ρ → ρ ≤ R → 0 ≤ η →
      Continuous (fun p : ℝ × Y => v p.1 p.2) → (∀ t y, v t y ⬝ᵥ v t y = 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V' p.1 p.2) →
      IsUniformlyOnto he u v n τ ρ χ A φ → FixesTime he u K A φ W →
      (∀ X ∈ ({V, V'} : Set (ℝ → Y → SpinorPair)), (∀ t y, ‖X t y‖ ≤ ρ) ∧
        ∀ s, |s| ≤ R → windowFour e X s ≤ ρ ^ (τ - 1 / 2) ∧
          windowFour e (fastVariation he u v n χ X) s ≤ ρ ^ (τ - 1)) →
      (∀ i, |∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2 - V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
        pathMean e (W i) * (δ * √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2 - V' p.1 p.2‖ ^ 2
          ∂(volume.prod (frameVolume e))) + η)) →
      (∀ t y, |t| ≤ R → ‖pathHessian he u 1 A φ V t y +
        pathQuadratic (direction he u y) (V t y) (V t y) - (pathHessian he u 1 A φ V' t y +
          pathQuadratic (direction he u y) (V' t y) (V' t y))‖ ≤ η) →
      windowMean e (fun t y => V t y - V' t y) 0 ≤ C * (√R * η + ρ / √R) := by
  have := isFiniteMeasure_frameVolume he
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨M, hM0, hM⟩ := exists_cutoff
  obtain ⟨k, hk1, hk⟩ : ∃ k, 1 ≤ k ∧ K ≤ k := ⟨max 1 K, le_max_left _ _, le_max_right _ _⟩
  refine ⟨1 / (8 * k), by positivity, fun τ hτ hτ1 => ?_⟩
  obtain ⟨ρ₀, hρ₀⟩ := Filter.eventually_atTop.1 (((tendsto_rpow_atTop hτ).eventually_ge_atTop 8).and
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually_ge_atTop (8 * k)))
  set v₀ := √((frameVolume e).real Set.univ) with hv₀
  refine ⟨max (max ρ₀ (8 * k)) (2 * k ^ 2 * v₀ * (16 * M + 1) + 2 * k), fun v n χ ρ R η A φ m W
    V V' hρ hR hη hv hv1 hA hφ hV hV' ho hW hs hWD hD => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, -⟩ := hρ
  obtain ⟨hρ3, hρ4⟩ := hρ₀ ρ hρ1
  have hρ0 : 1 ≤ ρ := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = R / 8 := ⟨_, rfl⟩
  have hkr : k ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨a, ha, ha1, ha2, ha3, ha4⟩ := hM r hr0
  obtain ⟨b, hb, hb1, hb2, hb3, -⟩ := hM (2 * r) (by linarith)
  -- the difference and the sum are cut off
  obtain ⟨F, hFd⟩ : ∃ F : ℝ → Y → SpinorPair, F = fun t y => a t • (V t y - V' t y) := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : ℝ → Y → SpinorPair, S = fun t y => b t • V t y + b t • V' t y := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G : ℝ → Y → SpinorPair, G = fun t y => pathHessian he u 1 A φ F t y +
    pathQuadratic (direction he u y) (S t y) (F t y) := ⟨_, rfl⟩
  have hF : IsTestField Set.univ F := by
    rw [hFd]
    refine ⟨(ha.contMDiff.comp contMDiff_fst).smul (hV.sub hV'), HasCompactSupport.intro
      ((isCompact_Icc (a := -(2 * r)) (b := 2 * r)).prod isCompact_univ) fun p hp => ?_,
      Set.subset_univ _⟩
    simp only
    rw [ha3 _ (not_lt.1 fun h => hp ⟨abs_le.1 h.le, trivial⟩), zero_smul]
  have hbV {X : ℝ → Y → SpinorPair} (hX : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × Y => X p.1 p.2) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
        fun p : ℝ × Y => b p.1 • X p.1 p.2 := (hb.contMDiff.comp contMDiff_fst).smul hX
  have hS : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => S p.1 p.2 :=
    hSd ▸ (hbV hV).add (hbV hV')
  have hG : IsTestField Set.univ G := by
    have h1 := hF.pathHessian (he := he) hu hu0 hA hφ 1
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y =>
        pathQuadratic (direction he u p.2) (S p.1 p.2) (F p.1 p.2) :=
      (((contMDiff_quadraticBilin hn).comp contMDiff_snd).clm_apply hS).clm_apply hF.1
    have h3 := hF.isCompactPath.of_eq_zero
      (g := fun t y => pathQuadratic (direction he u y) (S t y) (F t y)) h2.continuous
        fun t y h => by rw [h, ← quadraticBilin_apply, map_zero]
    rw [hGd]
    exact ⟨h1.1.add h2, h1.2.1.add h3.2, Set.subset_univ _⟩
  have h1 (t : ℝ) (y : Y) : G t y = a t • (pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y) - (pathHessian he u 1 A φ V' t y +
        pathQuadratic (direction he u y) (V' t y) (V' t y))) +
          pathSymbol 1 ((deriv a t : ℝ) : ℍ[ℝ]) (V t y - V' t y) := by
    simp only [hGd, hFd, hSd]
    rw [pathHessian_smul_sub hV hV' ha]
    rcases le_or_gt (2 * r) |t| with h2 | h2
    · simp only [ha3 t h2, zero_smul, ← quadraticBilin_apply, map_zero, sub_zero, add_zero]
    · simp only [hb2 t h2.le, one_smul, sub_add_cancel]
  have h2 : pathMean e G ≤ (η + M / r * (2 * ρ)) * (√(2 * (2 * r)) * v₀) := by
    refine pathMean_le_of_norm_le he (by positivity) (by positivity) (fun t y => ?_)
      fun t y ht => ?_
    · rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rcases le_or_gt (2 * r) |t| with h2 | h2
        · simpa [ha3 t h2] using hη
        · rw [norm_smul, Real.norm_of_nonneg (ha1 t).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (ha1 t).2).trans (hD t y (by linarith))
      · rw [norm_pathSymbol (.inl rfl), Quaternion.norm_coe]
        refine mul_le_mul (ha4 t) ?_ (norm_nonneg _) (by positivity)
        linarith [norm_sub_le (V t y) (V' t y), (hs V (by simp)).1 t y, (hs V' (by simp)).1 t y]
    · have h2 : a =ᶠ[nhds t] fun _ => 0 := ((continuous_abs.tendsto t).eventually
        (lt_mem_nhds ht)).mono fun s hs => ha3 s hs.le
      rw [h1, ha3 t ht.le, h2.deriv_eq, deriv_const, zero_smul, zero_add, ← norm_eq_zero,
        norm_pathSymbol (.inl rfl), Quaternion.norm_coe, norm_zero, zero_mul]
  -- the difference does not change at small times
  have h3 (t : ℝ) (y : Y) (ht : |t| ≤ r) : F t y = V t y - V' t y := by
    simp only [hFd, ha2 t ht, one_smul]
  have h4 : √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2 - V' p.1 p.2‖ ^ 2
      ∂(volume.prod (frameVolume e))) ≤ pathMean e F := by
    rw [setIntegral_congr_fun (measurableSet_Icc.prod .univ) fun p hp => by
      rw [← h3 p.1 p.2 ((abs_le.2 hp.1).trans (by linarith))]]
    exact Real.sqrt_le_sqrt (setIntegral_le_integral (hF.integrable_norm_sq he)
      (.of_forall fun p => sq_nonneg _))
  have h5 (i : Fin m) : ∫ p : ℝ × Y, ⟪W i p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2 - V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only
    rcases le_or_gt K |p.1| with h6 | h6
    · rw [hW.eq_zero _ _ _ h6, inner_zero_left, inner_zero_left]
    · rw [h3 _ _ (by linarith)]
  have h6 : windowMean e (fun t y => V t y - V' t y) 0 ≤ pathMean e F := by
    refine Eq.trans_le ?_ (windowMean_le_pathMean (hF.integrable_norm_sq he) 0)
    rw [windowMean, windowMean, setIntegral_congr_fun (measurableSet_Icc.prod .univ) fun p hp => by
      rw [← h3 p.1 p.2 (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)]]
  -- the estimate for the adjoint equations
  have h7 : IsSlowlySmall he u v n (2 * τ) ρ χ S := by
    have h8 {X : ℝ → Y → SpinorPair} (hX : X ∈ ({V, V'} : Set (ℝ → Y → SpinorPair)))
        (hXc : Continuous fun p : ℝ × Y => X p.1 p.2) :
        IsSlowlySmall he u v n τ ρ χ fun t y => b t • X t y :=
      isSlowlySmall_smul hn.continuous hv ho.continuous_plane ho.continuous_cutoff hXc hb.continuous
        (fun t => abs_le.2 ⟨by linarith [(hb1 t).1], (hb1 t).2⟩)
        (fun t ht => hb3 t (by linarith)) (by linarith) (hs X hX).2
    rw [hSd]
    exact (h8 (by simp) hV.continuous).add hn.continuous hv ho.continuous_plane
      ho.continuous_cutoff (by linarith) (by rw [two_mul, add_sub_cancel_right]; linarith)
      (hbV hV).continuous (hbV hV').continuous (h8 (by simp) hV'.continuous)
  have h8 := hW.pathMean_le_of_forall F
    (k * pathMean e G + (pathMean e F + pathMean e G) / ρ ^ (1 / 8 : ℝ)) hF
    (add_nonneg (mul_nonneg (by linarith) (pathMean_nonneg G)) (div_nonneg
      (add_nonneg (pathMean_nonneg F) (pathMean_nonneg G)) (by positivity))) fun U hU => by
    have h9 := (ho.mono (τ' := 2 * τ) (by linarith) hρ0).abs_integral_le_of_quadratic hu hu0 hv hv1
      hA hφ (hρ3.trans (Real.rpow_le_rpow_of_exponent_le hρ0 (by linarith))) (by linarith) hρ0
      hS.continuous h7 hF hG (fun t y => by rw [hGd]; simp) hU
    have h10 := (hW.pathMean_le U hU).trans (mul_le_mul_of_nonneg_right hk (pathMean_nonneg _))
    have h11 := mul_le_mul_of_nonneg_left h10 (pathMean_nonneg (e := e) G)
    linarith
  refine h6.trans ((difference_bound hk1 hk hρ4 (pathMean_nonneg F) (pathMean_nonneg G) hη
    (norm_nonneg _) h4 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) h8).trans ?_)
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (hW.pathMean_pos i), div_le_iff₀' (hW.pathMean_pos i),
      h5]
    exact hWD i
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ √R := Real.one_le_sqrt.2 (by linarith)
  have h9 : pathMean e G ≤ v₀ * (16 * M * (ρ / √R) + √R * η) := by
    refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by linarith : 2 * (2 * r) ≤ R)) (Real.sqrt_nonneg _))
        (by positivity)).trans_eq ?_)
    rw [hr]
    field_simp
    rw [Real.sq_sqrt hR0.le]
    ring
  have h10 : 0 ≤ M * (√R * η) := by positivity
  have h11 : η ≤ √R * η := le_mul_of_one_le_left hη hR1
  have h12 : 0 ≤ ρ / √R := by positivity
  have hv0 : 0 ≤ v₀ := Real.sqrt_nonneg _
  calc 2 * k ^ 2 * pathMean e G + 2 * k * η ≤
      2 * k ^ 2 * (v₀ * (16 * M * (ρ / √R) + √R * η)) + 2 * k * (√R * η) := by gcongr
    _ ≤ 2 * k ^ 2 * (v₀ * ((16 * M + 1) * (√R * η + ρ / √R))) + 2 * k * (√R * η + ρ / √R) := by
      gcongr <;> linarith
    _ = (2 * k ^ 2 * v₀ * (16 * M + 1) + 2 * k) * (√R * η + ρ / √R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SeibergWitten.VortexSurface
