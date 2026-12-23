/-
Pairs near the vacua are near one vacuum.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ComparableFrames
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Functional
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.VacuumDensity

/-!
# Pairs near one vacuum

If the spinor of a pair has a length near `√r` and is nearly parallel off a small set, there are
unit quaternions `h` on the whole manifold which are nearly parallel for the same one-form, and
`√r h` is the spinor off the small set.  The bounds are uniform for comparable frames.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_mem_gaugeGroup_of_isVacuumDensity`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The derivative of a spinor divided by its length and turned by a quarter. -/
theorem norm_twistedDeriv_smul_mul_le {n φ : Y → ℍ[ℝ]} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n)
    (hn1 : ∀ y, n y * n y = -1) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) {ρ : ℝ} (hρ : 0 < ρ)
    (a : Fin 3 → Y → ℝ) (k : Fin 3) (y : Y) :
    ‖twistedDeriv e n a k (fun z => ρ⁻¹ • (φ z * n z)) y‖ ≤
      ρ⁻¹ * (‖twistedDeriv e n a k φ y‖ + ‖φ y‖ * ‖frameDeriv e k n y‖) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : frameDeriv e k (fun z => ρ⁻¹ • (φ z * n z)) y =
      ρ⁻¹ • (φ y * frameDeriv e k n y + frameDeriv e k φ y * n y) := by
    rw [← frameDeriv_fun_mul e k ((hφ y).mdifferentiableAt h0) ((hn y).mdifferentiableAt h0)]
    exact frameDeriv_clm_apply e k (ρ⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ])
      ((contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hφ hn y).mdifferentiableAt h0)
  have h2 : twistedDeriv e n a k (fun z => ρ⁻¹ • (φ z * n z)) y =
      ρ⁻¹ • (twistedDeriv e n a k φ y * n y + φ y * frameDeriv e k n y) := by
    rw [twistedDeriv, twistedDeriv, h1, sub_mul]
    simp only [smul_mul_assoc]
    module
  rw [h2, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) (inv_nonneg.2 hρ.le)
  rw [norm_mul, norm_mul, norm_eq_one_of_mul_self (hn1 y), mul_one]

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- **A pair near the vacua is near one vacuum**, off the set where the density is large. -/
theorem exists_mem_gaugeGroup_of_isVacuumDensity {n : Y → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, imQ (n y) * imQ (n y) = -1) (K : ℝ) :
    ∃ C : ℝ, ∀ e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x,
      ∀ he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ, IsComparable he he' K →
      ∀ u, direction he' u = n → ∀ r ≥ 1, ∀ x, IsSmoothField x → ∀ f,
        IsVacuumDensity he' u K r x f → ∃ h ∈ InstantonFloer.Closed.gaugeGroup Y,
          (∀ k y, ‖twistedDeriv e' (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k h y‖ ≤
            C * √r) ∧ ∀ y, ∑ k, (|frameCurl he' (fun k y => x.1 y k) k y| +
              ‖twistedDeriv e' (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k h y‖ ^ 2) +
                ‖x.2 y * imQ (n y) - √r • h y‖ ^ 2 ≤ C * (r * f y + 1) := by
  set N : Y → ℍ[ℝ] := fun y => imQ (n y)
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ N := imQCLM.contMDiff.comp hn
  have hE (k : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he k
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_pi fun k =>
    (contMDiff_frameDeriv (hE k) hN).continuous).continuousOn
  set L := max K 1
  have hL : 1 ≤ L := le_max_right K 1
  have hKL : K ≤ L := le_max_left K 1
  have hL0 : 0 < L := one_pos.trans_le hL
  set D := 3 * (L * |B|)
  set E := 2 * L + 2 * ((1 + L) * D) ^ 2
  have hE1 : 1 ≤ E := by
    have := sq_nonneg ((1 + L) * D)
    simp only [E]
    linarith
  set G := E * (1 + L)
  set R := max (1 + L) (max G (L * (1 + L)))
  have hR1 : 1 + L ≤ R := le_max_left _ _
  have hKR : K ≤ R := by linarith
  obtain ⟨C, hC⟩ := exists_nearlyParallel_of_isComparable he hN hn1 R
  refine ⟨6 * L + 12 * E + 4 * |C| ^ 2 + |C|, fun e' he' hc u hu r hr x hx f hf => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  set ρ := √r
  have hρ : 1 ≤ ρ := Real.one_le_sqrt.2 hr
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hρ2 : ρ ^ 2 = r := Real.sq_sqrt hr0.le
  set a : Fin 3 → Y → ℝ := fun k y => x.1 y k / 2
  -- bounds of the density and the spinor
  have hf0 (y : Y) : 0 ≤ r * f y := mul_nonneg hr0.le (hf.nonneg y)
  have hf1 (y : Y) : r * f y + 1 ≤ (1 + L) * r := by
    have := mul_le_mul_of_nonneg_left ((hf.le y).trans hKL) hr0.le
    linarith
  have hKf (y : Y) : K * (r * f y + 1) ≤ L * (r * f y + 1) :=
    mul_le_mul_of_nonneg_right hKL (by linarith [hf0 y])
  set σ : Y → ℍ[ℝ] := fun y => ρ⁻¹ • (x.2 y * N y)
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ :=
    (ρ⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hx.2 hN)
  have hσx (y : Y) : x.2 y * N y = ρ • σ y := (smul_inv_smul₀ hρ0.ne' _).symm
  have hσφ (y : Y) : ‖x.2 y‖ = ρ * ‖σ y‖ := by
    have h1 := congrArg norm (hσx y)
    rwa [norm_mul, norm_eq_one_of_mul_self (hn1 y), mul_one, norm_smul,
      Real.norm_of_nonneg hρ0.le] at h1
  have hσf (y : Y) : |1 - ‖σ y‖ ^ 2| ≤ f y := by
    have h1 := hf.abs_sub_norm_sq_le y
    rw [hσφ, mul_pow, hρ2, ← mul_one_sub, abs_mul, abs_of_pos hr0] at h1
    exact le_of_mul_le_mul_left h1 hr0
  have hσL (y : Y) : ‖σ y‖ ≤ 1 + L := by
    have := abs_le.1 (hσf y)
    nlinarith [norm_nonneg (σ y), (hf.le y).trans hKL]
  have hNd (k : Fin 3) (y : Y) : ‖frameDeriv e' k N y‖ ≤ D := by
    rw [frameDeriv_eq_sum_frameMatrix_smul he e']
    calc _ ≤ ∑ _l : Fin 3, L * |B| := (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by
          rw [norm_smul]
          exact mul_le_mul ((hc.matrix_le y k l).trans hKL) ((norm_le_pi_norm _ l).trans
            ((hB y (mem_univ y)).trans (le_abs_self B))) (norm_nonneg _) hL0.le)
      _ = _ := by simp [D]
  have hσd (k : Fin 3) (y : Y) : ‖twistedDeriv e' N a k σ y‖ ^ 2 ≤ E * (r * f y + 1) := by
    have h1 := norm_twistedDeriv_smul_mul_le (e := e') hN hn1 hx.2 hρ0 a k y
    have h2 := hf.norm_twistedDeriv_sq_le k y
    rw [hu] at h2
    have h3 : ‖x.2 y‖ * ‖frameDeriv e' k N y‖ ≤ ρ * ((1 + L) * D) := by
      rw [hσφ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hσL y) (hNd k y) (norm_nonneg _)
        (by positivity)) hρ0.le
    have h4 : ‖twistedDeriv e' N a k σ y‖ ≤
        ρ⁻¹ * ‖twistedDeriv e' N a k x.2 y‖ + (1 + L) * D := by
      refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl h3)
        (inv_nonneg.2 hρ0.le)).trans_eq ?_)
      rw [mul_add, inv_mul_cancel_left₀ hρ0.ne']
    have h5 : (ρ⁻¹ * ‖twistedDeriv e' N a k x.2 y‖) ^ 2 ≤ L * (r * f y + 1) := by
      rw [mul_pow, inv_pow, hρ2, inv_mul_le_iff₀ hr0]
      refine h2.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hKf y) hr0.le))
      ring
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h7 := sq_nonneg (ρ⁻¹ * ‖twistedDeriv e' N a k x.2 y‖ - (1 + L) * D)
    have h8 : 0 ≤ 2 * ((1 + L) * D) ^ 2 * (r * f y) := mul_nonneg (by positivity) (hf0 y)
    simp only [E]
    linarith
  have hσd' (k : Fin 3) (y : Y) : ‖twistedDeriv e' N a k σ y‖ ≤ G * ρ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (hσd k y).trans ((mul_le_mul_of_nonneg_left (hf1 y) (by positivity)).trans ?_)
    rw [mul_pow, hρ2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_self_pow₀ ?_ two_ne_zero) hr0.le
    exact one_le_mul_of_one_le_of_one_le hE1 (by linarith)
  have hcurl (k : Fin 3) (y : Y) : |frameCurl he' a k y| ≤ R * ρ ^ 2 := by
    rw [frameCurl_div_two he' hx.1, abs_div, abs_two, hρ2]
    have h1 := (hf.abs_frameCurl_le k y).trans ((hKf y).trans
      (mul_le_mul_of_nonneg_left (hf1 y) hL0.le))
    have h2 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _) :
      L * (1 + L) ≤ R) hr0.le
    linarith [abs_nonneg (frameCurl he' (fun k y => x.1 y k) k y)]
  obtain ⟨h, hh, hh1, hh2⟩ := hC he' ⟨fun y i j => (hc.matrix_le y i j).trans hKR,
    fun y i j => (hc.matrix_symm_le y i j).trans hKR,
    fun y i j k => (hc.structureFunction_le y i j k).trans hKR⟩ ρ hρ a
    (fun k => (contMDiff_pi_space.1 hx.1 k).div_const 2) hcurl σ hσ (fun y => (hσL y).trans hR1)
    fun k y => (hσd' k y).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
      (le_max_right _ _)) hρ0.le)
  have hhd (k : Fin 3) (y : Y) : ‖twistedDeriv e' N a k h y‖ ≤ |C| * ρ :=
    (hh1 k y).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hρ0.le)
  have key (y : Y) : (∀ k, ‖twistedDeriv e' N a k h y‖ ^ 2 ≤
      (4 * E + 4 / 3 * |C| ^ 2) * (r * f y + 1)) ∧
        ‖x.2 y * N y - ρ • h y‖ ^ 2 ≤ 3 * (r * f y + 1) := by
    have hp : 0 ≤ r * f y + 1 := by linarith [hf0 y]
    have hd : ‖x.2 y * N y - ρ • h y‖ ^ 2 = r * ‖σ y - h y‖ ^ 2 := by
      rw [hσx, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hρ2]
    rw [hd]
    rcases lt_or_ge (1 / 2) ‖σ y‖ with hy | hy
    · have hy0 : 0 < ‖σ y‖ := by linarith
      refine ⟨fun k => ?_, ?_⟩
      · have h4 := norm_twistedDeriv_le_two_mul (e := e') hn1 hσ hh.1 hh.2 hh2 a k hy
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
        have h6 : 0 ≤ 4 / 3 * |C| ^ 2 * (r * f y + 1) := by positivity
        linarith [hσd k y]
      · have h2 : σ y - h y = (‖σ y‖ - 1) • h y := by
          rw [sub_smul, one_smul, hh2 y hy, smul_inv_smul₀ hy0.ne']
        rw [h2, norm_smul, hh.2 y, mul_one, Real.norm_eq_abs, sq_abs]
        have h3 : (‖σ y‖ - 1) ^ 2 ≤ f y := by
          have h4 := abs_le.1 (hσf y)
          rcases le_total ‖σ y‖ 1 with h5 | h5 <;> nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 hr0.le
        linarith [hf0 y]
    · have h1 : 3 / 4 ≤ f y := by
        have h2 := abs_le.1 (hσf y)
        nlinarith [norm_nonneg (σ y)]
      have h2 : 3 / 4 * r ≤ r * f y := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h1 hr0.le
      refine ⟨fun k => ?_, ?_⟩
      · have h3 := pow_le_pow_left₀ (norm_nonneg _) (hhd k y) 2
        rw [mul_pow _ ρ, hρ2] at h3
        have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg |C|)
        have h5 : 0 ≤ 4 * E * (r * f y + 1) := by positivity
        have h6 := sq_nonneg |C|
        linarith
      · have h3 : ‖σ y - h y‖ ≤ 3 / 2 := by linarith [norm_sub_le (σ y) (h y), hh.2 y]
        have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) hr0.le
        linarith
  refine ⟨h, hh, fun k y => (hhd k y).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) hρ0.le), fun y => ?_⟩
  obtain ⟨h1, h2⟩ := key y
  have hp : 0 ≤ r * f y + 1 := by linarith [hf0 y]
  have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    add_le_add ((hf.abs_frameCurl_le k y).trans (hKf y)) (h1 k)
  refine (add_le_add h3 h2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : 0 ≤ |C| * (r * f y + 1) := by positivity
  have h5 := mul_le_mul_of_nonneg_right hL hp
  push_cast
  linarith

end SeibergWitten.FlowAsymptotics
