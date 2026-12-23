/-
The velocity of the solutions near an approximate solution.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.VelocitySign
import Canon.Lemmas.SeibergWitten.VortexSurface.Windows

/-!
# The velocity of nearby solutions

A solution of the Seiberg-Witten equations on the product of the line with a three-manifold, in the
gauge where its connection has no component along the line, is a path of pairs. We describe the
lengths of the spinors and the velocity of the connections of such a path. Near a vortex along a
holomorphic curve that moves with the time, the velocity has a sign.

## Main results

* `SeibergWitten.VortexSurface.IsNearbyLine.norm_snd`: the spinors.
* `SeibergWitten.VortexSurface.IsNearbyLine.deriv_fst`: the velocity of the connections.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_integral_deriv_lt_zero`: its sign.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m w : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ} {χ : ℝ → Y → ℝ}
  {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {z : ℝ → MonopoleFloer.Field Y}
  (h : IsNearbyLine he u v m τ ρ χ w A φ V z)

section Velocity

include h

/-- The lengths of the spinors. -/
theorem IsNearbyLine.norm_snd (hu0 : ∀ y, u y ≠ 0) (t : ℝ) (y : Y) :
    ‖(z t).2 y‖ = ‖φ t y + (V t y).snd‖ := by
  obtain ⟨θ, g, hg, -, -, hz⟩ := h.exists_gauge
  have h1 := direction_sq_add_sq_add_sq he u (hu0 y)
  rw [hz t]
  exact (norm_spinorSMul h1 (hg.2 y) _).trans (norm_spinorSMul h1 (norm_exp_ofReal_mul_I _) _)

/-- **The velocity of the connections** is the curvature on the time and the frame. -/
theorem IsNearbyLine.deriv_fst (hA : IsSmoothFunctionFamily A) (t : ℝ) (y : Y) :
    deriv (fun s => (z s).1 y) t =
      timeCurvature e (fun t y => A t y - 2 * star (V t y).fst) t y := by
  obtain ⟨θ, g, -, hθ, h1, hz⟩ := h.exists_gauge
  set A' : ℝ → Y → ℍ[ℝ] := fun t y => A t y - 2 * star (V t y).fst
  have hA' : IsSmoothFunctionFamily A' := contMDiff_sub_two_mul_star_fst hA h.contMDiff
  have hθ' : IsSmoothFunctionFamily θ := hθ
  have h2 (s : ℝ) (k : Fin 3) : (z s).1 y k =
      imPart (A' s y) k - 2 * frameDeriv e k (θ s) y - 2 * ((g y)⁻¹ * frameDeriv e k g y).im := by
    rw [hz s]
    change imPart (A' s y) k - 2 * ((exp (θ s y * I))⁻¹ *
      frameDeriv e k (fun y => exp (θ s y * I)) y).im - _ = _
    rw [frameDeriv_expI ((hθ'.contMDiff s).mdifferentiableAt (by simp)), mul_smul_comm,
      mul_left_comm, inv_mul_cancel₀ (exp_ne_zero _), mul_one, Complex.real_smul,
      Complex.im_ofReal_mul, I_im, mul_one]
  refine (hasDerivAt_pi.2 fun k => ?_).deriv
  simp only [h2]
  have h3 : DifferentiableAt ℝ (fun s => imPart (A' s y) k) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).differentiableAt.comp t
      ((hA'.clm_comp imVecCLM).differentiableAt y t)
  have h4 := ((hθ'.frameDeriv he k).differentiableAt y t).hasDerivAt
  rw [deriv_frameDeriv hθ', show (fun y => deriv (fun s => θ s y) t) =
    fun y => (A' t y).re / 2 from funext (h1 t)] at h4
  have h5 : frameDeriv e k (fun y => (A' t y).re) y =
      2 * frameDeriv e k (fun y => (A' t y).re / 2) y := by
    have h6 : IsSmoothFunctionFamily fun t y => (A' t y).re := by
      simpa [Quaternion.inner_def] using hA'.clm_comp (innerSL ℝ (1 : ℍ[ℝ]))
    have h7 : (fun y => (A' t y).re / 2) = (1 / 2 : ℝ) • fun y => (A' t y).re :=
      funext fun y => (one_div_mul_eq_div 2 _).symm
    rw [h7, frameDeriv_const_smul k (1 / 2) ((h6.contMDiff t).mdifferentiableAt (by simp)),
      smul_eq_mul]
    ring
  refine ((h3.hasDerivAt.sub (h4.const_mul 2)).sub_const _).congr_deriv ?_
  rw [timeCurvature, h5]

end Velocity

variable [T2Space Y] [CompactSpace Y]

include he in
/-- The square mean over a compact set. -/
private theorem exists_setIntegral_norm_sq_le {K : Set (ℝ × Y)} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ (V : ℝ → Y → SpinorPair) (B : ℝ), Continuous (fun p : ℝ × Y => V p.1 p.2) →
      (∀ s, windowFour e V s ≤ B) →
        ∫ p in K, ‖V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) ≤ C * B ^ 2 := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨f, hf, -, hfc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (Set.disjoint_empty K)
  refine ⟨pathFour e (fun t y => f (t, y)) ^ 2, sq_nonneg _, fun V B hV hB => ?_⟩
  have h1 := IsCompactPath.pathMean_le_of_windowFour_le he (g := fun t y => f (t, y))
    ⟨f.continuous, hfc⟩ hV zero_le_one hB (h := fun t y => f (t, y) • V t y) fun t y => by
      rw [norm_smul, one_mul, mul_comm]
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (integral_nonneg fun p => sq_nonneg _), one_mul, mul_pow, mul_comm] at h2
  refine le_trans ?_ h2
  have h3 : Integrable (fun p : ℝ × Y => ‖f (p.1, p.2) • V p.1 p.2‖ ^ 2)
      (volume.prod (frameVolume e)) := by
    refine ((f.continuous.smul hV).norm.pow 2).integrable_of_hasCompactSupport ?_
    exact hfc.mono fun p hp h0 => hp (by simp [h0])
  refine (setIntegral_congr_fun hK.measurableSet fun p hp => ?_).trans_le
    (setIntegral_le_integral h3 (.of_forall fun p => sq_nonneg _))
  simp only [Prod.mk.eta, hf hp, Pi.one_apply, one_smul]

/-- **The sign of the velocity** of the solutions near a vortex along a holomorphic curve that moves
with the time. -/
theorem IsNormalSection.exists_integral_deriv_lt_zero
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0) {v : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) {κ : ℝ} (hκ : 0 < κ)
    {g : ℂ → ℝ} (hg : IsProfile κ g) {χ : ℝ → Y → ℝ} (hχ : IsTestField Ω χ)
    (hχ0 : ∀ t y, 0 ≤ χ t y)
    (hχ1 : ∃ t y, σ t y = 0 ∧ 0 < χ t y ∧ deriv (fun s => σ s y) t ≠ 0) (b : Y → Fin 3 → ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ < 1 / 2) : ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (v' m : ℝ → Y → Fin 3 → ℝ)
      (χ' : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair)
      (z : ℝ → MonopoleFloer.Field Y), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - vortexForm he u (fun _ => v) g ρ P σ p.1 p.2‖ ≤ ρ ^ (τ - 1) ∧
        ‖φ p.1 p.2 - vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ ρ ^ (τ - 1)) →
      IsNearbyLine he u v' m τ ρ χ' (fun _ y => (2 * κ * ρ ^ 2) • v y - b y) A φ V z →
        ∫ p : ℝ × Y, χ p.1 p.2 * (2 * κ * ρ ^ 2 - ‖(z p.1).2 p.2‖ ^ 2) *
          (deriv (fun s => (z s).1 p.2) p.1 ⬝ᵥ v p.2) ∂(volume.prod (frameVolume e)) < 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  -- the curvature equation
  have h1 {ρ : ℝ} {v' m : ℝ → Y → Fin 3 → ℝ} {χ' : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
      {V : ℝ → Y → SpinorPair} {z : ℝ → MonopoleFloer.Field Y}
      (hz : IsNearbyLine he u v' m τ ρ χ' (fun _ y => (2 * κ * ρ ^ 2) • v y - b y) A φ V z) (t : ℝ)
      (y : Y) : pathCurvature he u (fun t y => A t y - 2 * star (V t y).fst) t y -
        (φ t y + (V t y).snd) * imQ (direction he u y) * star (φ t y + (V t y).snd) +
          (2 * κ * ρ ^ 2) • imQ (v y) = imQ (b y) := by
    have h2 := congrArg WithLp.fst (hz.pathError_eq_zero t y)
    have h3 := (smul_eq_zero.1 h2).resolve_left (by norm_num)
    have h4 : imQ ((2 * κ * ρ ^ 2) • v y - b y) = (2 * κ * ρ ^ 2) • imQ (v y) - imQ (b y) :=
      (map_sub imQCLM _ _).trans (congrArg (· - _) (map_smul imQCLM _ _))
    rw [h4] at h3
    rw [← sub_eq_zero, ← h3]
    abel
  by_cases hb : Continuous b
  · obtain ⟨t₀, y₀, k1, k2, k3⟩ := hχ1
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (imQCLM.continuous.comp hb).continuousOn
    obtain ⟨c, D, ρ₁, hc, h2⟩ := hσ.exists_integral_velocity_le hn hn1 hv hv1 hκ hg hχ hχ0
      (p₀ := (t₀, y₀)) k1 k2 k3 M
    set S := tsupport fun p : ℝ × Y => χ p.1 p.2
    obtain ⟨C, hC, h3⟩ := exists_setIntegral_norm_sq_le (he := he) hχ.2.1
    obtain ⟨N, hN⟩ : ∃ N, N = (volume.prod (frameVolume e)).real S := ⟨_, rfl⟩
    have hN0 : 0 ≤ N := hN ▸ measureReal_nonneg
    -- the distance from the vortex
    set Q := √(4 * N + 10 * C + 1)
    have hQ : Q ^ 2 = 4 * N + 10 * C + 1 := Real.sq_sqrt (by positivity)
    have hQ1 : 1 ≤ Q := Real.one_le_sqrt.2 (by linarith)
    have h4 : Filter.Tendsto (fun ρ : ℝ => Q * ρ ^ (-(1 / 2 - τ))) Filter.atTop (nhds (Q * 0)) :=
      (tendsto_rpow_neg_atTop (by linarith)).const_mul Q
    obtain ⟨ρ₂, h5⟩ := Filter.eventually_atTop.1 (h4.eventually_lt_const
      (show Q * 0 < min 1 (c / (|D| + 1)) by rw [mul_zero]; positivity))
    refine ⟨max 1 (max ρ₁ ρ₂), fun ρ v' m χ' A φ V z hρ hA hφ h6 hz => ?_⟩
    simp only [max_le_iff] at hρ
    obtain ⟨hρ1, hρ2, hρ3⟩ := hρ
    have hρ0 : 0 < ρ := one_pos.trans_le hρ1
    obtain ⟨ε, hε⟩ : ∃ ε, ε = Q * ρ ^ (-(1 / 2 - τ)) := ⟨_, rfl⟩
    have hε1 := h5 ρ hρ3
    rw [← hε, lt_min_iff, lt_div_iff₀ (by positivity)] at hε1
    have hε0 : 0 < ε := by rw [hε]; positivity
    have h7 := h2 ρ ε (fun t y => A t y - 2 * star (V t y).fst) (fun t y => φ t y + (V t y).snd) hρ2
      hε0 hε1.1.le ?_ ⟨contMDiff_sub_two_mul_star_fst hA hz.contMDiff,
        contMDiff_add_snd hφ hz.contMDiff, fun p _ => ?_, fun p hp => ?_, ?_⟩
    · simp only [hz.norm_snd hu0, hz.deriv_fst hA]
      refine h7.trans_lt (mul_neg_of_neg_of_pos ?_ (pow_pos hρ0 2))
      linarith [mul_le_mul_of_nonneg_right (le_abs_self D) hε0.le]
    · have h8 : 1 ≤ ρ ^ (1 + -(1 / 2 - τ)) := Real.one_le_rpow hρ1 (by linarith)
      rw [Real.rpow_add hρ0, Real.rpow_one] at h8
      rw [hε, mul_left_comm]
      exact one_le_mul_of_one_le_of_one_le hQ1 h8
    · rw [h1 hz]
      exact hM p.2 trivial
    · have h8 : ρ ^ (τ - 1) ≤ ρ := by
        simpa using Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith : τ - 1 ≤ 1)
      have h9 : ρ ^ (1 / 2 + τ) ≤ ρ := by
        simpa using Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith : 1 / 2 + τ ≤ 1)
      rw [add_sub_right_comm, two_mul]
      exact norm_add_le_of_le ((h6 p (hχ.2.2 hp)).2.trans h8)
        (((WithLp.norm_snd_le ℍ[ℝ] (V p.1 p.2)).trans (hz.norm_le p.1 p.2)).trans h9)
    · have hS : MeasurableSet S := (isClosed_tsupport _).measurableSet
      have := isFiniteMeasure_frameVolume he
      have hV := hz.contMDiff.continuous
      have h8 := h3 V _ hV fun s => (hz.isSlowlySmall s).1
      rw [show τ - 1 / 2 = -(1 / 2 - τ) by ring] at h8
      have h9 : ρ ^ (τ - 1) ≤ ρ ^ (-(1 / 2 - τ)) :=
        Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
      have h10 := pow_le_pow_left₀ (by positivity) h9 2
      have hi {k : ℝ × Y → ℝ} (hk : Continuous k) :
          IntegrableOn k S (volume.prod (frameVolume e)) :=
        hk.continuousOn.integrableOn_compact hχ.2.1
      have h11 (p : ℝ × Y) (hp : p ∈ S) : ‖A p.1 p.2 - 2 * star (V p.1 p.2).fst -
          vortexForm he u (fun _ => v) g ρ P σ p.1 p.2‖ ^ 2 +
            ‖φ p.1 p.2 + (V p.1 p.2).snd - vortexSpinor κ g ρ σ B p.1 p.2‖ ^ 2 ≤
              4 * (ρ ^ (τ - 1)) ^ 2 + 10 * ‖V p.1 p.2‖ ^ 2 := by
        obtain ⟨k4, k5⟩ := h6 p (hχ.2.2 hp)
        have k6 : ‖2 * star (V p.1 p.2).fst‖ ≤ 2 * ‖V p.1 p.2‖ := by
          rw [two_mul, two_mul]
          refine norm_add_le_of_le ?_ ?_ <;>
          · rw [norm_star]
            exact WithLp.norm_fst_le ℍ[ℝ] (V p.1 p.2)
        have k7 := norm_sub_le_of_le k4 k6
        have k8 := norm_add_le_of_le k5 (WithLp.norm_snd_le ℍ[ℝ] (V p.1 p.2))
        rw [sub_right_comm] at k7
        rw [← add_sub_right_comm] at k8
        have k9 := pow_le_pow_left₀ (norm_nonneg _) k7 2
        have k10 := pow_le_pow_left₀ (norm_nonneg _) k8 2
        nlinarith [sq_nonneg (ρ ^ (τ - 1) - 2 * ‖V p.1 p.2‖), sq_nonneg (ρ ^ (τ - 1) - ‖V p.1 p.2‖)]
      refine (integral_mono_of_nonneg (.of_forall fun p => by positivity)
        (hi (k := fun p => 4 * (ρ ^ (τ - 1)) ^ 2 + 10 * ‖V p.1 p.2‖ ^ 2) (by fun_prop))
          ((ae_restrict_iff' hS).2 (.of_forall h11))).trans ?_
      rw [integral_add (f := fun _ => 4 * (ρ ^ (τ - 1)) ^ 2) (g := fun p => 10 * ‖V p.1 p.2‖ ^ 2)
        (hi continuous_const) (hi (by fun_prop)), setIntegral_const, integral_const_mul,
        smul_eq_mul, ← hN, hε, mul_pow, hQ]
      linarith [mul_le_mul_of_nonneg_left h10 hN0, sq_nonneg (ρ ^ (-(1 / 2 - τ)))]
  · refine ⟨0, fun ρ v' m χ' A φ V z hρ hA hφ _ hz => absurd ?_ hb⟩
    have h2 : Continuous fun y => imQ (b y) := by
      simp only [← h1 hz 0]
      have hA' : IsSmoothFunctionFamily fun t y => A t y - 2 * star (V t y).fst :=
        contMDiff_sub_two_mul_star_fst hA hz.contMDiff
      have h3 := (contMDiff_pathCurvature (he := he) (P := fun t y => A t y - 2 * star (V t y).fst)
        hn hA').continuous.comp (.prodMk_right (0 : ℝ))
      have h4 := (contMDiff_add_snd hφ hz.contMDiff).continuous.comp (.prodMk_right (0 : ℝ))
      exact (h3.sub ((h4.mul (imQCLM.continuous.comp hn.continuous)).mul h4.star)).add
        ((imQCLM.continuous.comp hv.continuous).const_smul (2 * κ * ρ ^ 2))
    refine (imVecCLM.continuous.comp h2).congr fun y => ?_
    funext k
    fin_cases k <;> rfl

end SeibergWitten.VortexSurface
