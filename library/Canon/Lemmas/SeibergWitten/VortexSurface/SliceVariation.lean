/-
Variations in slices that nearly solve the linearised equations vanish.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.OffGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveProducts

/-!
# Variations in slices

On a closed framed three-manifold let the linearised Seiberg-Witten equations at a path of pairs
have an estimate, and let a bounded variation nearly solve all of them but the gauge component.  If
the variation lies in the slices of the gauge transformations, then it vanishes: gauge directions
with the same gauge component are transverse to it.

## Main result

* `SeibergWitten.VortexSurface.eq_zero_of_slices`
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- Norms in mean square can be compared on slices. -/
private theorem pathMean_le_of_slices {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℝ → Y → E} {g : ℝ → Y → F} (hf : IsCompactPath f) (hg : IsCompactPath g) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t, ∫ y, ‖f t y‖ ^ 2 ∂frameVolume e ≤
      c ^ 2 * ∫ y, ‖g t y‖ ^ 2 ∂frameVolume e) : pathMean e f ≤ c * pathMean e g := by
  have := isFiniteMeasure_frameVolume he
  have h1 := (hf.memLp he 2).integrable_norm_pow two_ne_zero
  have h2 := (hg.memLp he 2).integrable_norm_pow two_ne_zero
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (pathMean_nonneg _))
  rw [mul_pow, pathMean_sq, pathMean_sq, integral_prod _ h1, integral_prod _ h2,
    ← integral_const_mul]
  exact integral_mono h1.integral_prod_left (h2.integral_prod_left.const_mul _) h

/-- A cut-off function in the time. -/
private theorem exists_timeCutoff : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 < R → ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    ∀ t, χ t ∈ Icc 0 1 ∧ (|t| ≤ R → χ t = 1) ∧ (2 * R ≤ |t| → χ t = 0) ∧ |deriv χ t| ≤ B / R := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨B, hB⟩ := (hβ.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    β.hasCompactSupport.deriv.norm
  have hB' (t : ℝ) : |deriv β t| ≤ B := hB ⟨t, rfl⟩
  refine ⟨B, (abs_nonneg _).trans (hB' 0), fun R hR => ⟨fun t => β (R⁻¹ * t),
    hβ.comp (contDiff_const.mul contDiff_id), fun t => ⟨⟨β.nonneg, β.le_one⟩, fun ht => ?_,
      fun ht => ?_, ?_⟩⟩⟩
  · refine β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [norm_mul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
    exact ht.trans_eq (mul_one R).symm
  · refine β.zero_of_le_dist ?_
    rw [dist_zero_right, norm_mul, norm_inv, Real.norm_of_nonneg hR.le, le_inv_mul_iff₀ hR]
    exact (mul_comm R 2).trans_le ht
  · have h1 := (hβ.differentiable (by simp) (R⁻¹ * t)).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul R⁻¹)
    rw [mul_one] at h1
    rw [show deriv (fun t => β (R⁻¹ * t)) t = _ from h1.deriv, abs_mul, abs_of_pos (inv_pos.2 hR),
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hB' _) (inv_pos.2 hR).le

section Cutoff

variable [T2Space Y] {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {A φ : ℝ → Y → ℍ[ℝ]}
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  {V : ℝ → Y → SpinorPair} {m : ℕ} {W : Fin m → ℝ → Y → SpinorPair}
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
  (hW : ∀ i, Continuous fun p : ℝ × Y => W i p.1 p.2)
  {G : (ℝ → Y → ℝ) → ℝ → Y → SpinorPair} {K C η : ℝ} (hK0 : 0 ≤ K) (hC : 0 ≤ C) (hη : 0 ≤ η)
  (hη1 : K * η * (C ^ 2 + C + 1) ≤ 1 / 2)
  -- the linearised equations have an estimate
  (hK : ∀ U : ℝ → Y → SpinorPair, IsTestField univ U → pathMean e U ≤
    K * (pathMean e (pathHessian he u 1 A φ U) +
      ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖))
  -- the gauge directions have nearly any given gauge component
  (hG : ∀ f, IsTestField univ f → IsTestField univ (G f) ∧
    ∀ i, ∫ p : ℝ × Y, ⟪W i p.1 p.2, G f p.1 p.2⟫ ∂(volume.prod (frameVolume e)) = 0)
  (hG1 : ∀ h : ℝ → Y → ℝ, IsTestField univ h → ∀ τ > 0, ∃ f, IsTestField univ f ∧
    pathMean e (fun t y => h t y - (pathHessian he u 1 A φ (G f) t y).fst.re) ≤ τ)
  -- the variation and the gauge directions nearly solve the linearised equations
  (hV1 : ∀ t, ∫ y, ‖offGauge (pathHessian he u 1 A φ V t y)‖ ^ 2 ∂frameVolume e ≤
    η ^ 2 * ∫ y, ‖V t y‖ ^ 2 ∂frameVolume e)
  (hG2 : ∀ f, IsTestField univ f → ∀ t,
    ∫ y, ‖offGauge (pathHessian he u 1 A φ (G f) t y)‖ ^ 2 ∂frameVolume e ≤
      η ^ 2 * ∫ y, ‖offGauge (G f t y)‖ ^ 2 ∂frameVolume e)
  -- the variation lies in slices
  (hV2 : ∀ f, IsTestField univ f → ∀ r t : ℝ, ∫ y, ‖offGauge (r • V t y)‖ ^ 2 ∂frameVolume e ≤
    C ^ 2 * ∫ y, ‖offGauge (r • V t y - G f t y)‖ ^ 2 ∂frameVolume e)
  (hV3 : ∀ t, ∫ y, ‖V t y‖ ^ 2 ∂frameVolume e ≤
    C ^ 2 * ∫ y, ‖offGauge (V t y)‖ ^ 2 ∂frameVolume e)
include hu hu0 hA hφ hV hW hK0 hC hη hη1 hK hG hG1 hV1 hG2 hV2 hV3

/-- Cut-offs of the variation are bounded by their slopes. -/
private theorem pathMean_smul_le {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hWV : ∀ i, ∫ p : ℝ × Y, ⟪W i p.1 p.2, b p.1 • V p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) = 0) :
    pathMean e (fun t y => b t • V t y) ≤
      2 * K * C ^ 2 * pathMean e fun t y => deriv b t • V t y := by
  have hcut {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c) {Z : ℝ → Y → SpinorPair}
      (hZ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => Z p.1 p.2) :
      IsTestField univ fun t y => c t • Z t y := by
    refine ⟨(hc.contMDiff.comp contMDiff_fst).smul hZ, .intro (hcc.isCompact.prod isCompact_univ)
      fun p hp => ?_, subset_univ _⟩
    have h1 : c p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, mem_univ _⟩
    exact (congrArg (· • Z p.1 p.2) h1).trans (zero_smul ℝ _)
  have hX := hcut hb hbc hV
  have hX' := hcut (contDiff_infty_iff_deriv.1 hb).2 hbc.deriv hV
  set X : ℝ → Y → SpinorPair := fun t y => b t • V t y with hXdef
  set B := pathMean e fun t y => deriv b t • V t y
  have hB : 0 ≤ B := pathMean_nonneg _
  have hLV := contMDiff_pathHessian (he := he) hu hu0 hA hφ hV 1
  have hL {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) :=
    hU.pathHessian (he := he) hu hu0 hA hφ 1
  have hoff {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) :
      IsCompactPath fun t y => offGauge (U t y) :=
    hU.isCompactPath.of_eq_zero (offGauge.continuous.comp hU.1.continuous) fun t y h => by
      rw [h, map_zero]
  have key {τ : ℝ} (hτ : 0 < τ) : pathMean e X ≤ 2 * K * C ^ 2 * (τ + B) := by
    let ρ : SpinorPair →L[ℝ] ℝ := innerSL ℝ (1 : ℍ[ℝ]) ∘L WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]
    have hρ (S : SpinorPair) : ρ S = S.fst.re := by simp [ρ, Quaternion.inner_def]
    have hre {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) :
        IsTestField univ fun t y => (U t y).fst.re :=
      hU.of_eq_zero ((ρ.contMDiff.comp hU.1).congr fun p => (hρ _).symm) fun t y h => by rw [h]; rfl
    obtain ⟨f, hf, hfτ⟩ := hG1 _ (hre (hL hX)) τ hτ
    obtain ⟨hGf, hWf⟩ := hG f hf
    have hU := hX.sub hGf
    set U : ℝ → Y → SpinorPair := fun t y => X t y - G f t y with hUdef
    have h1 (i : Fin m) :
        ∫ p : ℝ × Y, ⟪W i p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e)) = 0 := by
      have hi {Z : ℝ → Y → SpinorPair} (hZ : IsTestField univ Z) :
          Integrable (fun p : ℝ × Y => ⟪W i p.1 p.2, Z p.1 p.2⟫)
            (volume.prod (frameVolume e)) := by
        have := isFiniteMeasure_frameVolume he
        refine ((hW i).inner hZ.1.continuous).integrable_of_hasCompactSupport (hZ.2.1.mono
          fun p hp h0 => hp ?_)
        exact (congrArg (fun v => ⟪W i p.1 p.2, v⟫) h0).trans (inner_zero_right _)
      simp only [hUdef, inner_sub_right]
      rw [integral_sub (hi hX) (hi hGf), hWf i, hWV i, sub_zero]
    have h2 := hK U hU
    simp only [h1] at h2
    rw [← Pi.zero_def, norm_zero, add_zero] at h2
    -- the components of the equations
    have h3 (t : ℝ) (y : Y) : pathHessian he u 1 A φ U t y =
        pathHessian he u 1 A φ X t y - pathHessian he u 1 A φ (G f) t y :=
      pathHessian_sub (hX.1.mdifferentiableAt (by simp)) (hGf.1.mdifferentiableAt (by simp))
    have h4 (t : ℝ) (y : Y) : pathHessian he u 1 A φ X t y =
        b t • pathHessian he u 1 A φ V t y + deriv b t • V t y := by
      rw [hXdef, pathHessian_smul_time (hb.differentiable (by simp) t)
        (hV.mdifferentiableAt (by simp))]
      refine congrArg _ ((WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)) <;>
        simp [pathSymbol, Quaternion.coe_mul_eq_smul]
    have hP := hcut hb hbc hLV
    have h5 : pathMean e (fun t y => offGauge (b t • pathHessian he u 1 A φ V t y)) ≤
        η * pathMean e X := by
      refine pathMean_le_of_slices he (hoff hP) hX.isCompactPath hη fun t => ?_
      simp only [hXdef, map_smul, norm_smul, mul_pow, integral_const_mul]
      linarith [mul_le_mul_of_nonneg_left (hV1 t) (sq_nonneg ‖b t‖)]
    have h6 : pathMean e (fun t y => offGauge (pathHessian he u 1 A φ (G f) t y)) ≤
        η * pathMean e (fun t y => offGauge (G f t y)) :=
      pathMean_le_of_slices he (hoff (hL hGf)) (hoff hGf) hη (hG2 f hf)
    have hoffU : pathMean e (fun t y => offGauge (U t y)) ≤ 1 * pathMean e U :=
      hU.isCompactPath.pathMean_le_mul he zero_le_one fun t y =>
        (norm_offGauge_le _).trans_eq (one_mul _).symm
    have h7 : pathMean e (fun t y => offGauge (X t y)) ≤ C * pathMean e U := by
      refine (pathMean_le_of_slices he (hoff hX) (hoff hU) hC fun t => hV2 f hf (b t) t).trans
        (mul_le_mul_of_nonneg_left (hoffU.trans_eq (one_mul _)) hC)
    have h8 : pathMean e X ≤ C * pathMean e (fun t y => offGauge (X t y)) := by
      refine pathMean_le_of_slices he hX.isCompactPath (hoff hX) hC fun t => ?_
      simp only [hXdef, map_smul, norm_smul, mul_pow, integral_const_mul]
      linarith [mul_le_mul_of_nonneg_left (hV3 t) (sq_nonneg ‖b t‖)]
    have h9 : pathMean e (fun t y => offGauge (G f t y)) ≤
        pathMean e (fun t y => offGauge (X t y)) + pathMean e U := by
      have h9 := ((hoff hX).norm_le_add he hU.isCompactPath zero_le_one zero_le_one
        (h := fun t y => offGauge (G f t y)) fun t y => ?_).1
      · rwa [one_mul, one_mul] at h9
      rw [one_mul, one_mul, ← sub_sub_cancel (X t y) (G f t y), map_sub]
      exact (norm_sub_le _ _).trans (add_le_add_right (norm_offGauge_le _) _)
    have h10 : pathMean e (pathHessian he u 1 A φ U) ≤ τ + (η * pathMean e X + (B +
        η * pathMean e (fun t y => offGauge (G f t y)))) := by
      have i1 := (((hre (hL hX)).sub (hre (hL hGf))).isCompactPath.norm_le_add he (hoff (hL hU))
        zero_le_one zero_le_one (h := pathHessian he u 1 A φ U) fun t y => ?_).1
      · have i2 := ((hoff hP).norm_le_add he ((hoff hX').sub (hoff (hL hGf))) zero_le_one
          zero_le_one (h := fun t y => offGauge (pathHessian he u 1 A φ U t y)) fun t y => ?_).1
        · have i3 := (hX'.isCompactPath.norm_le_add he (hoff (hL hGf)) zero_le_one
            zero_le_one (h := fun t y => offGauge (deriv b t • V t y) -
              offGauge (pathHessian he u 1 A φ (G f) t y)) fun t y => ?_).1
          · simp only [one_mul] at i1 i2 i3
            linarith
          rw [one_mul, one_mul]
          exact (norm_sub_le _ _).trans (add_le_add_left (norm_offGauge_le _) _)
        rw [one_mul, one_mul, h3, h4, map_sub, map_add, add_sub_assoc]
        exact norm_add_le _ _
      rw [one_mul, one_mul]
      refine (norm_le_add_norm_offGauge _).trans_eq ?_
      rw [h3]
      rfl
    set x := pathMean e X
    set y := pathMean e U
    have h11 : y ≤ K * (τ + B) + K * η * (C ^ 2 + C + 1) * y := by
      have h11 := mul_le_mul_of_nonneg_left h10 hK0
      have h12 := mul_le_mul_of_nonneg_left (h8.trans (mul_le_mul_of_nonneg_left h7 hC))
        (mul_nonneg hK0 hη)
      have h13 := mul_le_mul_of_nonneg_left (h9.trans (add_le_add_left h7 _)) (mul_nonneg hK0 hη)
      linarith
    have h12 := mul_le_mul_of_nonneg_right hη1 (pathMean_nonneg (e := e) U)
    have h13 := mul_le_mul_of_nonneg_left h7 hC
    have h14 : C * (C * y) ≤ C * (C * (2 * (K * (τ + B)))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC) hC
      linarith
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : 0 < ε / (2 * K * C ^ 2 + 1) := by positivity
  refine (key h1).trans ?_
  rw [mul_add, add_comm]
  refine add_le_add_right ?_ _
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

/-- **Variations in slices that nearly solve the linearised equations vanish**, if they are bounded
and orthogonal to the clocks. -/
theorem eq_zero_of_slices (hWc : ∀ i, HasCompactSupport fun p : ℝ × Y => W i p.1 p.2)
    (hWV : ∀ i, ∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e)) = 0) {M : ℝ}
    (hM : ∀ t, ∫ y, ‖V t y‖ ^ 2 ∂frameVolume e ≤ M) : V = 0 := by
  have := isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ i t y, R₀ < |t| → W i t y = 0 := by
    choose R h1 using fun i => ((hWc i).image continuous_fst).isBounded.exists_norm_le
    obtain ⟨R₀, h2⟩ := (finite_range R).bddAbove
    refine ⟨R₀, fun i t y ht => ?_⟩
    by_contra h3
    exact ((h1 i t ⟨(t, y), subset_tsupport _ h3, rfl⟩).trans (h2 (mem_range_self i))).not_gt ht
  obtain ⟨B, hB, hχ⟩ := exists_timeCutoff
  have hM0 : 0 ≤ M := (integral_nonneg fun y => sq_nonneg _).trans (hM 0)
  set L := 2 * K * C ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  set D := 4 * L * (L + 1) * B ^ 2 * (1 + 8 * M) with hD
  have hcut {R : ℝ} {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
      (hcR : ∀ t, c t ∈ Icc 0 1 ∧ (|t| ≤ R → c t = 1) ∧ (2 * R ≤ |t| → c t = 0) ∧
        |deriv c t| ≤ B / R) : IsCompactPath fun t y => c t • V t y := by
    refine ⟨(hc.continuous.comp continuous_fst).smul hV.continuous,
      .intro ((isCompact_Icc (a := -(2 * R)) (b := 2 * R)).prod isCompact_univ) fun p hp => ?_⟩
    have h1 : 2 * R ≤ |p.1| := by
      by_contra h2
      exact hp ⟨abs_le.1 (not_le.1 h2).le, mem_univ _⟩
    exact (congrArg (· • V p.1 p.2) ((hcR _).2.2.1 h1)).trans (zero_smul ℝ _)
  -- cut-offs are small
  have key {S R : ℝ} (hS : 0 < S) (hSR : 2 * S ≤ R) (hR1 : 1 ≤ R) (hR : R₀ ≤ R) {c : ℝ → ℝ}
      (hc : ∀ t, c t ∈ Icc 0 1 ∧ (2 * S ≤ |t| → c t = 0)) :
      pathMean e (fun t y => c t • V t y) ≤ D / R := by
    have hR0 : 0 < R := by linarith
    obtain ⟨χ, hχs, hχ1⟩ := hχ R hR0
    obtain ⟨ψ, hψs, hψ1⟩ := hχ (2 * R) (by linarith)
    have hb : ContDiff ℝ ∞ fun t => χ t ^ 2 := hχs.pow 2
    have hbc : HasCompactSupport fun t => χ t ^ 2 := by
      refine .intro (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun t ht => ?_
      have h1 : 2 * R ≤ |t| := by
        by_contra h2
        exact ht (abs_le.1 (not_le.1 h2).le)
      simp [(hχ1 t).2.2.1 h1]
    have hX : IsCompactPath fun t y => χ t ^ 2 • V t y :=
      (hcut hχs hχ1).of_eq_zero ((hb.continuous.comp continuous_fst).smul hV.continuous)
        fun t y h => by rw [sq, mul_smul, h, smul_zero]
    have h1 : pathMean e (fun t y => c t • V t y) ≤ 1 * pathMean e fun t y => χ t ^ 2 • V t y := by
      refine hX.pathMean_le_mul he zero_le_one fun t y => ?_
      rw [one_mul, norm_smul, norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rcases le_or_gt (2 * S) |t| with h2 | h2
      · rw [(hc t).2 h2, norm_zero]
        exact norm_nonneg _
      · rw [(hχ1 t).2.1 (h2.le.trans hSR), one_pow, norm_one, Real.norm_of_nonneg (hc t).1.1]
        exact (hc t).1.2
    have h2 := pathMean_smul_le he hu hu0 hA hφ hV hW hK0 hC hη hη1 hK hG hG1 hV1 hG2 hV2 hV3 hb hbc
      (by
        intro i
        rw [← hWV i]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        rcases le_or_gt |p.1| R with h3 | h3
        · simp [(hχ1 p.1).2.1 h3]
        · simp [hR₀ i _ p.2 (hR.trans_lt h3)])
    -- the slope
    have h3 : pathMean e (fun t y => ψ t • V t y) ≤ R * (1 + 8 * M) := by
      have i1 := ((hcut hψs hψ1).memLp he 2).integrable_norm_pow two_ne_zero
      have i2 : pathMean e (fun t y => ψ t • V t y) ^ 2 ≤ 8 * R * M := by
        have i3 : ∫ t, (Icc (-(4 * R)) (4 * R)).indicator (fun _ => M) t = 8 * R * M := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
            Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          ring
        rw [pathMean_sq, integral_prod _ i1, ← i3]
        refine integral_mono i1.integral_prod_left ((integrable_indicator_iff measurableSet_Icc).2
          continuousOn_const.integrableOn_Icc) fun t => ?_
        have i4 : 0 ≤ ∫ y, ‖V t y‖ ^ 2 ∂frameVolume e := integral_nonneg fun y => sq_nonneg _
        simp only [norm_smul, mul_pow, integral_const_mul]
        by_cases i5 : t ∈ Icc (-(4 * R)) (4 * R)
        · rw [indicator_of_mem i5]
          refine (mul_le_of_le_one_left i4 ?_).trans (hM t)
          rw [Real.norm_of_nonneg (hψ1 t).1.1]
          exact pow_le_one₀ (hψ1 t).1.1 (hψ1 t).1.2
        · have i6 : 2 * (2 * R) ≤ |t| := by
            by_contra h2
            exact i5 (abs_le.1 (by linarith))
          rw [indicator_of_notMem i5, (hψ1 t).2.2.1 i6]
          simp
      refine le_of_sq_le_sq (i2.trans ?_) (by positivity)
      have i4 : R ≤ R ^ 2 := by nlinarith
      have i5 : 8 * M ≤ (1 + 8 * M) ^ 2 := by nlinarith
      nlinarith [mul_le_mul i4 i5 (by positivity) (sq_nonneg R)]
    have h4 : pathMean e (fun t y => deriv (fun t => χ t ^ 2) t • V t y) ≤
        1 / (2 * (L + 1)) * pathMean e (fun t y => χ t ^ 2 • V t y) +
          2 * (L + 1) * (B / R) ^ 2 * pathMean e fun t y => ψ t • V t y := by
      refine (hX.norm_le_add he (hcut hψs hψ1) (by positivity) (by positivity) fun t y => ?_).1
      have i1 : deriv (fun t => χ t ^ 2) t = 2 * χ t * deriv χ t := by
        simpa using ((hχs.differentiable (by simp) t).hasDerivAt.fun_pow 2).deriv
      rw [i1, norm_smul, norm_smul, norm_smul, ← mul_assoc, ← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      obtain ⟨i2, -, i3, i4⟩ := hχ1 t
      rcases le_or_gt (2 * R) |t| with i5 | i5
      · rw [i3 i5, mul_zero, zero_mul, norm_zero]
        positivity
      rw [(hψ1 t).2.1 i5.le, norm_one, mul_one, norm_mul, norm_mul, Real.norm_of_nonneg i2.1,
        Real.norm_eq_abs (deriv χ t), Real.norm_of_nonneg (sq_nonneg (χ t)),
        Real.norm_of_nonneg zero_le_two]
      refine (mul_le_mul_of_nonneg_left i4 (mul_nonneg zero_le_two i2.1)).trans ?_
      rw [div_mul_eq_mul_div, one_mul, ← sub_nonneg]
      have i6 : χ t ^ 2 / (2 * (L + 1)) + 2 * (L + 1) * (B / R) ^ 2 - 2 * χ t * (B / R) =
          (χ t - 2 * (L + 1) * (B / R)) ^ 2 / (2 * (L + 1)) := by
        field_simp
        ring
      rw [i6]
      positivity
    set x := pathMean e fun t y => χ t ^ 2 • V t y with hx
    have hx0 : 0 ≤ x := pathMean_nonneg _
    rw [one_mul] at h1
    refine h1.trans ?_
    have h5 : L * (1 / (2 * (L + 1)) * x) ≤ x / 2 := by
      rw [← sub_nonneg]
      have i1 : x / 2 - L * (1 / (2 * (L + 1)) * x) = x / (2 * (L + 1)) := by
        field_simp
        ring
      rw [i1]
      positivity
    have h6 : L * (2 * (L + 1) * (B / R) ^ 2 * (R * (1 + 8 * M))) = D / R / 2 := by
      rw [hD]
      field_simp
      ring
    have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ L * (2 * (L + 1) * (B / R) ^ 2))
    have h8 := mul_le_mul_of_nonneg_left h4 hL0
    linarith
  funext t₀ y₀
  by_contra hne
  have hS : 0 < |t₀| + 1 := by positivity
  set S := |t₀| + 1 with hSdef
  obtain ⟨c, hcs, hc⟩ := hχ S hS
  have h1 : pathMean e (fun t y => c t • V t y) ≤ 0 := by
    refine ge_of_tendsto (a := 0) (f := fun R : ℝ => D / R)
      (tendsto_const_nhds.div_atTop tendsto_id) ?_
    filter_upwards [eventually_ge_atTop (2 * S), eventually_ge_atTop 1, eventually_ge_atTop R₀]
      with R h1 h2 h3
    exact key hS h1 h2 h3 fun t => ⟨(hc t).1, (hc t).2.2.1⟩
  have h2 := hcut hcs hc
  refine h1.not_gt (Real.sqrt_pos.2 ((h2.1.norm.pow 2)
    |>.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (t₀, y₀))
      (h2.2.mono fun p hp h4 => hp (by simp [h4])) (fun p => sq_nonneg _) ?_))
  simpa [(hc t₀).2.1 (by simp [S])] using hne

end Cutoff

end SeibergWitten.VortexSurface
