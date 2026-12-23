/-
The energy of a solution on the discs across a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubeDegree
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSection

/-!
# The energy across an orbit

## Main result

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_abs_integral_disc_sub_le`: the integral of
  `r (1 - |α|²)` over a disc across the orbit is `4 π` times the number of turns of `α`.
-/

open Complex Manifold MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Pointwise

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ : ℝ} {T : LinearTube e}

/-- **The energy across an orbit**: the integral of `r (1 - |α|²)` over discs is `4 π` times the
number of turns of `α`. -/
theorem LinearTube.IsAdapted.exists_abs_integral_disc_sub_le [T2Space Y] [CompactSpace Y]
    (hT : T.IsAdapted he u v b) (hκ : 0 < κ)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → 4 * η ≤ T.radius → ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ x,
      IsPath he u v b (2 * κ * ρ ^ 2) (fun _ => x) →
      (∀ p : ℝ × ℂ, η ≤ ‖p.2‖ → ‖p.2‖ < T.radius →
        1 / 2 ≤ ‖alphaPath he u v (fun _ => x) 0 (T p)‖ ^ 2) →
      (∀ p : ℝ × ℂ, η ≤ ‖p.2‖ → ‖p.2‖ < 2 * η →
        1 - ‖alphaPath he u v (fun _ => x) 0 (T p)‖ ^ 2 ≤ K / (2 * κ * ρ ^ 2)) →
      ∀ (d : ℤ) (w : ℝ → ℂ), SmoothEulerStructure.HasTurns w d → (∀ t : ℝ,
        alphaPath he u v (fun _ => x) 0 (T (0, T.radius / 2 * exp (2 * Real.pi * t * I))) =
          orbitSpinor (w t)) → ∀ t, |(∫ z in ball (0 : ℂ) η, 2 * κ * ρ ^ 2 *
            (1 - ‖alphaPath he u v (fun _ => x) 0 (T (t, z))‖ ^ 2)) - 4 * Real.pi * d| ≤ C * η := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_isBoundedSolution (he := he) hu
    (fun y => dotProduct_direction_self he u (hu0 y)) hv hv1 hb
  obtain ⟨K₂, h2⟩ := hT.exists_isTubeSolution hκ hu K₁
  obtain ⟨C, hC, h3⟩ := exists_energy_le hκ (max 0 (max K₂ (K / (2 * κ))))
  refine ⟨2 * C, by positivity, fun η hη hη1 hηr => ?_⟩
  obtain ⟨ρ₁, h3⟩ := h3 η ⟨hη, hη1⟩
  refine ⟨max (max 1 ρ₁) (K₁ / (2 * κ)), fun ρ hρ x hx hx1 hx2 d w hw hxw t => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hr : K₁ ≤ 2 * κ * ρ ^ 2 := by
    have h4 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hρ)
    nlinarith [mul_pos hκ hρ0]
  have hb := h1 _ hr x hx
  have hs := h2 ρ _ hρ1 rfl x hx hb.norm_alpha_sq_le hb.norm_beta_sq_le hb.gradientNorm_alpha_sq_le
    hb.gradientNorm_beta_le
  set K₃ := max 0 (max K₂ (K / (2 * κ)))
  have hs' : IsTubeSolution κ K₃ ρ (2 * η * ρ) T.rotation T.shear (T.lineForm x ρ) (T.planeForm x ρ)
      (T.firstSection x ρ) (T.secondSection x ρ) :=
    hs.mono hρ0 ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
      (by gcongr; linarith)
  have hzρ {z : ℂ} : ‖z / ρ‖ = ‖z‖ / ρ := by rw [norm_div, norm_real, Real.norm_of_nonneg hρ0.le]
  have hηρ : 0 < η * ρ := by positivity
  -- the winding number
  have hc : ContinuousOn (fun p : ℝ × ℂ => T.firstSection x ρ p.1 p.2)
      {p | η * ρ ≤ ‖p.2‖ ∧ ‖p.2‖ < T.radius * ρ} :=
    hs.contDiffOn_first.continuousOn.mono fun p hp => hp.2
  have h0 (t : ℝ) (z : ℂ) (hz : η * ρ ≤ ‖z‖) (hz' : ‖z‖ < T.radius * ρ) :
      T.firstSection x ρ t z ≠ 0 := by
    have h4 := hx1 (t, z / ρ) (by rwa [hzρ, le_div_iff₀ hρ0]) (by rwa [hzρ, div_lt_iff₀ hρ0])
    rw [(hT.norm_letters (x := x) hρ0 hz').1] at h4
    intro h5
    rw [h5, norm_zero] at h4
    norm_num at h4
  obtain ⟨m, hm⟩ := exists_hasWinding hηρ hc h0
  have hmd : m = d := by
    have h4 := (hm 0).hasTurns hηρ (hc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z hz => hz) (h0 0) (s := T.radius / 2 * ρ) ⟨by gcongr; linarith, by
        gcongr
        linarith [T.radius_pos]⟩
    refine (h4.congr fun t => ?_).unique hw
    have h5 : ((T.radius / 2 * ρ : ℝ) * exp (2 * Real.pi * t * I) : ℂ) / ρ =
        T.radius / 2 * exp (2 * Real.pi * t * I) := by
      have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
      push_cast
      field_simp
    have h6 := congrArg firstValue (hxw t)
    have h7 : ‖(T.radius / 2 * exp (2 * Real.pi * t * I) : ℂ)‖ < T.radius := by
      have : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
        exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
      have h8 := T.radius_pos
      rw [norm_mul, this, mul_one, norm_div, norm_real, Real.norm_of_nonneg h8.le, norm_ofNat]
      linarith
    rw [alphaPath, hT.field_eq _ h7, hT.direction_eq _ h7, values_alphaPart.1] at h6
    rw [LinearTube.firstSection, h5]
    refine h6.trans ?_
    rw [firstValue_apply]
    exact Complex.ext rfl (neg_neg _)
  subst hmd
  have h4 := h3 ρ ((le_max_right _ _).trans ((le_max_left _ _).trans hρ)) _ _ _ _ _ _ hs' t m
    ((hm t).mono (by gcongr; linarith)) (fun z hz hz' => ?_) (ball 0 (η * ρ)) measurableSet_ball
    (ball_subset_ball (by nlinarith))
  · have h5 : ∫ z in ball (0 : ℂ) η, 2 * κ * ρ ^ 2 *
        (1 - ‖alphaPath he u v (fun _ => x) 0 (T (t, z))‖ ^ 2) =
          2 * ∫ z in ball (0 : ℂ) (η * ρ), κ * (1 - ‖T.firstSection x ρ t z‖ ^ 2) := by
      have h6 := Measure.setIntegral_comp_smul_of_pos volume
        (fun z => κ * (1 - ‖T.firstSection x ρ t z‖ ^ 2)) (ball (0 : ℂ) η) hρ0
      rw [_root_.smul_ball hρ0.ne', smul_zero, Real.norm_of_nonneg hρ0.le, finrank_real_complex,
        mul_comm ρ η] at h6
      have h7 : ∫ z in ball (0 : ℂ) η, κ * (1 - ‖T.firstSection x ρ t (ρ • z)‖ ^ 2) =
          ∫ z in ball (0 : ℂ) η, κ * (1 - ‖alphaPath he u v (fun _ => x) 0 (T (t, z))‖ ^ 2) := by
        refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
        have h8 : ρ • z / (ρ : ℂ) = z := by
          rw [real_smul, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hρ0.ne')]
        have h9 := (hT.norm_letters (x := x) (t := t) (z := ρ • z) hρ0 (by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le, mul_comm]
          gcongr
          linarith [mem_ball_zero_iff.1 hz])).1
        rw [h8] at h9
        simp only [h9]
      rw [h7, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (by positivity)] at h6
      rw [← h6, ← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun z => by ring)
    rw [h5, abs_le]
    have h6 := h4.2 subset_rfl
    constructor <;> linarith [h4.1]
  · have h5 := hx2 (t, z / ρ) (by rwa [hzρ, le_div_iff₀ hρ0]) (by rwa [hzρ, div_lt_iff₀ hρ0])
    rw [(hT.norm_letters (x := x) hρ0 (by nlinarith)).1] at h5
    refine h5.trans ?_
    rw [← div_div]
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)

end SeibergWitten.VortexLine
