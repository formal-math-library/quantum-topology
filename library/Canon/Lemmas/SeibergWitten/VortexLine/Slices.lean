/-
The slices of solutions of the Seiberg-Witten equations in tubes with linear flow.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearVortex
import Canon.Lemmas.SeibergWitten.VortexLine.ProfileUnique
import Canon.Lemmas.SeibergWitten.VortexLine.TubeSolution
import Mathlib.Analysis.Real.Pi.Bounds
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexLine.Slices.Basic

/-!
# The slices of solutions in tubes

In a tube whose radius is a small multiple `η ρ` of the scale, the slices of a solution are near
vortices. If the section winds `m` times about the boundary, then the energy of a slice is `2π m` up
to an error of the size `η`. So `m` is not negative, a solution without winding is nearly parallel,
and one of winding number one is near a translate of the radial vortex.

## Main results

* `SeibergWitten.VortexLine.exists_energy_le`: the energy of the slices.
* `SeibergWitten.VortexLine.exists_forall_slice`: the slices of winding number zero and one.
-/

open Complex Set Filter Metric MeasureTheory Topology ContinuousLog StableMappingClass.Moduli
  SeibergWitten.PlaneVortex
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ K ρ d : ℝ} {ν : ℝ → ℝ} {μ : ℝ → ℂ} {s : ℝ → ℂ → ℝ} {q α b : ℝ → ℂ → ℂ} {g : ℂ → ℝ}

/-- The slices of a solution in a tube are near vortices. -/
theorem IsTubeSolution.isNearVortex (hκ : 0 < κ) (hK : 0 ≤ K) (hρ : 1 ≤ ρ)
    (h : IsTubeSolution κ K ρ d ν μ s q α b) (t : ℝ) {c : ℂ} {R : ℝ} (hs : ball c R ⊆ ball 0 d) :
    IsNearVortex κ ((1 + κ) * (1 + K) ^ 2) ρ c R (q t) (α t) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hz (z : ℂ) (hz : z ∈ ball c R) : ‖z‖ < d := mem_ball_zero_iff.1 (hs hz)
  have ht : ContDiff ℝ ∞ fun z : ℂ => (t, z) := contDiff_const.prodMk contDiff_id
  have h1 : K / ρ ^ 2 ≤ K / ρ := div_le_div_of_nonneg_left hK hρ0 (le_self_pow₀ hρ two_ne_zero)
  have h2 : K / ρ ≤ K := div_le_self hK hρ
  have h3 : K ≤ (1 + κ) * (1 + K) ^ 2 := by nlinarith [mul_nonneg hκ.le (sq_nonneg (1 + K))]
  have h4 : K / ρ ≤ (1 + κ) * (1 + K) ^ 2 / ρ := div_le_div_of_nonneg_right h3 hρ0.le
  have h5 (z : ℂ) : K * (1 - ‖α t z‖ ^ 2 + K / ρ ^ 2) ≤ K * (1 + K) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖α t z‖]) hK
  exact {
    contDiffOn_connection := h.contDiffOn_connection.comp ht.contDiffOn hz
    contDiffOn_section := h.contDiffOn_first.comp ht.contDiffOn hz
    norm_dbar_le z hz' := (h.norm_dbar_first_le t z (hz z hz')).trans h4
    abs_curvature_sub_le z hz' := by
      have h6 := (h.norm_second_sq_le t z (hz z hz')).trans (h5 z)
      rw [h.curvature_plane t z (hz z hz'), mul_add, add_sub_cancel_left,
        abs_of_nonneg (by positivity)]
      calc κ * (‖b t z‖ ^ 2 / ρ ^ 2) ≤ κ * (K * (1 + K) / ρ) := by
            gcongr
            exact le_self_pow₀ hρ two_ne_zero
        _ = κ * (K * (1 + K)) / ρ := by ring
        _ ≤ _ := by
          gcongr <;> nlinarith
    norm_sq_le z hz' := (h.norm_first_sq_le t z (hz z hz')).trans (by linarith)
    norm_del_le z hz' := by
      have h6 := (h.norm_del_first_sq_le t z (hz z hz')).trans (h5 z)
      refine (abs_le_of_sq_le_sq' (h6.trans (by nlinarith : _ ≤ (1 + K) ^ 2))
        (by positivity)).2.trans ?_
      nlinarith [mul_nonneg hκ.le (sq_nonneg (1 + K))] }

/-- The energy of a solution in a tube. -/
theorem exists_energy_le (hκ : 0 < κ) (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ η ∈ Ioc (0 : ℝ) 1, ∃ ρ₀, ∀ ρ,
    ρ₀ ≤ ρ → ∀ ν μ s q α b, IsTubeSolution κ K ρ (2 * η * ρ) ν μ s q α b → ∀ t m,
      HasWinding m (η * ρ) (2 * η * ρ) (α t) →
      (∀ z, η * ρ ≤ ‖z‖ → ‖z‖ < 2 * η * ρ → 1 - ‖α t z‖ ^ 2 ≤ K / ρ ^ 2) →
      ∀ S, MeasurableSet S → S ⊆ ball 0 (2 * η * ρ) →
        ∫ z in S, κ * (1 - ‖α t z‖ ^ 2) ≤ 2 * Real.pi * m + C * η ∧
        (ball 0 (η * ρ) ⊆ S → 2 * Real.pi * m - C * η ≤ ∫ z in S, κ * (1 - ‖α t z‖ ^ 2)) := by
  obtain ⟨C, hC, hflux⟩ := exists_abs_flux_sub_le
  refine ⟨C * (1 + 2 * |K|) + 4 * Real.pi * κ * |K| * (3 + |K|), by positivity, fun η hη =>
    ⟨max 1 ((2 * |K| + 2) / η), fun ρ hρ ν μ s q α b h t m hm hα => ?_⟩⟩
  obtain ⟨hη0, hη1⟩ := hη
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hR : 0 < η * ρ := mul_pos hη0 hρ0
  rw [mul_assoc] at h hm hα ⊢
  have hB (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * (η * ρ))) : ‖z‖ < 2 * (η * ρ) :=
    mem_ball_zero_iff.1 hz
  have hK : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans (h.norm_dbar_first_le t 0 (by simpa using hR))
    exact nonneg_of_mul_nonneg_left h1 (inv_pos.2 hρ0)
  rw [abs_of_nonneg hK] at hρ ⊢
  set δ := K / ρ ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδη : δ ≤ η / 2 := by
    have h1 := (div_le_iff₀ hη0).1 ((le_max_right _ _).trans hρ)
    rw [hδ, div_le_iff₀ (by positivity)]
    nlinarith
  set B := ball (0 : ℂ) (2 * (η * ρ)) with hBdef
  have hnear := h.isNearVortex hκ hK hρ1 t subset_rfl
  have hvol : volume.real B = Real.pi * (2 * (η * ρ)) ^ 2 := by
    rw [measureReal_def, Complex.volume_ball]
    simp [hR.le, mul_comm]
  have hlow (z : ℂ) (hz : z ∈ B) (hz' : z ∉ ball (0 : ℂ) (η * ρ)) : |1 - ‖α t z‖ ^ 2| ≤ δ :=
    abs_le.2 ⟨by linarith [h.norm_first_sq_le t z (hB z hz)],
      hα z (not_lt.1 fun h => hz' (mem_ball_zero_iff.2 h)) (hB z hz)⟩
  -- the section on the annulus
  have hA (z : ℂ) (hz : z ∈ annulus (η * ρ) (2 * (η * ρ))) :
      1 / 2 ≤ ‖α t z‖ ∧ |Real.log ‖α t z‖| ≤ δ ∧ ‖dbar (q t) (α t) z / α t z‖ ≤ 2 * K / ρ := by
    have h1 := abs_le.1 (hlow z (mem_ball_zero_iff.2 hz.2)
      fun h => (mem_ball_zero_iff.1 h).not_gt hz.1)
    have h2 : 1 / 2 ≤ ‖α t z‖ := by
      by_contra! h2
      nlinarith [norm_nonneg (α t z)]
    have h3 : 0 < ‖α t z‖ := by linarith
    refine ⟨h2, ?_, ?_⟩
    · have h4 := Real.log_le_sub_one_of_pos (x := ‖α t z‖ ^ 2) (by positivity)
      have h5 := Real.one_sub_inv_le_log_of_pos (x := ‖α t z‖ ^ 2) (by positivity)
      have h6 : (‖α t z‖ ^ 2)⁻¹ ≤ 1 + 2 * δ := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith
      rw [Real.log_pow] at h4 h5
      push_cast at h4 h5
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [norm_div, div_le_iff₀ h3]
      have h4 := h.norm_dbar_first_le t z hz.2
      have h5 : 0 ≤ K / ρ := by positivity
      calc _ ≤ K / ρ := h4
        _ ≤ 2 * (K / ρ) * ‖α t z‖ := by nlinarith
        _ = _ := by ring
  have hχ := contDiff_discCutoff (η * ρ)
  have hcα := hnear.contDiffOn_section.continuousOn
  have hcq := (contDiffOn_wirtinger isOpen_ball hnear.contDiffOn_connection).1.continuousOn
  have h1 := hflux (η * ρ) m δ (2 * K / ρ) (q t) (α t) hR hnear.contDiffOn_connection
    hnear.contDiffOn_section (hm.hasLogOn hR (hcα.mono fun z hz => mem_ball_zero_iff.2 hz.2)
      fun z hz => norm_pos_iff.1 (one_half_pos.trans_le (hA z hz).1)) fun z hz => (hA z hz).2
  set D : ℂ → ℝ := fun z => 2 * (wirtinger (q t) z).im * discCutoff (η * ρ) z -
    κ * (1 - ‖α t z‖ ^ 2) with hD
  have hDle (z : ℂ) (hz : z ∈ B) : ‖D z‖ ≤ κ * δ * (2 + K) := by
    have h2 := discCutoff_mem (η * ρ) z
    have h3 : ‖b t z‖ ^ 2 / ρ ^ 2 ≤ δ * (1 + K) := by
      have h4 := h.norm_second_sq_le t z (hB z hz)
      have h5 : K / ρ ^ 2 ≤ K := div_le_self hK (one_le_pow₀ hρ1)
      rw [hδ, div_mul_eq_mul_div]
      gcongr
      exact h4.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖α t z‖]) hK)
    have h4 : D z = κ * (‖b t z‖ ^ 2 / ρ ^ 2 * discCutoff (η * ρ) z) -
        κ * ((1 - ‖α t z‖ ^ 2) * (1 - discCutoff (η * ρ) z)) := by
      rw [hD]
      beta_reduce
      rw [h.curvature_plane t z (hB z hz)]
      ring
    have h5 : |(1 - ‖α t z‖ ^ 2) * (1 - discCutoff (η * ρ) z)| ≤ δ := by
      by_cases h6 : z ∈ ball (0 : ℂ) (η * ρ)
      · rw [discCutoff_eq_one hR (by linarith [mem_ball_zero_iff.1 h6]), sub_self, mul_zero,
          abs_zero]
        exact hδ0
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h2.2)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [h2.1])).trans (hlow z hz h6)
    have h6 : ‖b t z‖ ^ 2 / ρ ^ 2 * discCutoff (η * ρ) z ≤ δ * (1 + K) :=
      (mul_le_of_le_one_right (by positivity) h2.2).trans h3
    have h7 : 0 ≤ ‖b t z‖ ^ 2 / ρ ^ 2 * discCutoff (η * ρ) z := mul_nonneg (by positivity) h2.1
    rw [h4, ← mul_sub, norm_mul, Real.norm_of_nonneg hκ.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) hκ.le
    have h8 := abs_le.1 h5
    constructor <;> nlinarith
  have hDi : IntegrableOn D B := IntegrableOn.of_bound measure_ball_lt_top
    (ContinuousOn.aestronglyMeasurable (((continuousOn_const.mul
      (continuous_im.comp_continuousOn hcq)).mul hχ.continuous.continuousOn).sub
        (continuousOn_const.mul (continuousOn_const.sub (hcα.norm.pow 2)))) measurableSet_ball) _
    (ae_restrict_of_forall_mem measurableSet_ball hDle)
  have h2 : ∫ z, 2 * (wirtinger (q t) z).im * discCutoff (η * ρ) z =
      (∫ z in B, κ * (1 - ‖α t z‖ ^ 2)) + ∫ z in B, D z := by
    rw [← integral_add hnear.integrableOn hDi, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := B) fun z hz => ?_]
    · exact integral_congr_ae (.of_forall fun z => by rw [hD]; ring)
    · rw [discCutoff_eq_zero hR (by linarith [not_lt.1 fun h => hz (mem_ball_zero_iff.2 h)]),
        mul_zero]
  have h3 : ‖∫ z in B, D z‖ ≤ κ * δ * (2 + K) * (Real.pi * (2 * (η * ρ)) ^ 2) :=
    hvol ▸ norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hDle
  have h4 : κ * δ * (Real.pi * (2 * (η * ρ)) ^ 2) ≤ 4 * Real.pi * κ * K * η := by
    rw [hδ, show κ * (K / ρ ^ 2) * (Real.pi * (2 * (η * ρ)) ^ 2) = 4 * Real.pi * κ * K * η * η by
      field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) hη1
  have h5 : C * (δ + η * ρ * (2 * K / ρ)) ≤ C * (1 + 2 * K) * η := by
    rw [show η * ρ * (2 * K / ρ) = 2 * K * η by field_simp, mul_assoc C]
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  have h6 : κ * δ * (2 + K) * (Real.pi * (2 * (η * ρ)) ^ 2) ≤
      4 * Real.pi * κ * K * η * (2 + K) := by
    linarith [mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 2 + K)]
  rw [h2] at h1
  have h7 := abs_le.1 (h1.trans h5)
  have h8 := abs_le.1 (h3.trans h6)
  refine fun S hS hSB => ⟨?_, fun hbS => ?_⟩
  · have h9 := setIntegral_energy_le hκ.le hδ0 (by positivity) hS measurableSet_ball hSB subset_rfl
      (fun z hz => h.norm_first_sq_le t z (hB z hz)) hnear.integrableOn
    linarith
  · have h9 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := B \ S)
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top) (C := κ * δ)
      (f := fun z => κ * (1 - ‖α t z‖ ^ 2)) fun z hz => by
        rw [norm_mul, Real.norm_of_nonneg hκ.le]
        exact mul_le_mul_of_nonneg_left (hlow z hz.1 fun h => hz.2 (hbS h)) hκ.le
    have h10 := mul_le_mul_of_nonneg_left (measureReal_mono (μ := volume) (s₁ := B \ S) sdiff_subset
      measure_ball_lt_top.ne) (mul_nonneg hκ.le hδ0)
    rw [hvol] at h10
    have h11 := abs_le.1 (h9.trans (h10.trans h4))
    rw [setIntegral_sdiff hS hnear.integrableOn hSB] at h11
    linarith

/-- A section with a winding number has a zero in the disc. -/
theorem exists_zero_of_hasLogOn {α : ℂ → ℂ} {m : ℤ} (hm : m ≠ 0) {r r' r'' : ℝ} (hr'' : 0 < r'')
    (h1 : r < r'') (h2 : r'' < r') (hα : ContinuousOn α (ball 0 r'))
    (h : HasLogOn (fun z => α z * z ^ (-m)) (annulus r r')) : ∃ c, ‖c‖ ≤ r'' ∧ α c = 0 := by
  by_contra! H
  have h3 := hasLogOn_of_isCompact_convex (isCompact_closedBall (0 : ℂ) r'')
    (convex_closedBall 0 r'') (hα.mono (closedBall_subset_ball h2))
    fun z hz => H z (mem_closedBall_zero_iff.1 hz)
  have h4 : sphere (0 : ℂ) r'' ⊆ annulus r r' := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ h1, hz ▸ h2⟩
  refine hm (eq_zero_of_hasLogOn_zpow_sphere (c := 0) hr'' (((h3.mono
    sphere_subset_closedBall).div (h.mono h4)).congr fun z hz => ?_))
  have h5 : z ≠ 0 := norm_pos_iff.1 (hr''.trans_eq (mem_sphere_zero_iff_norm.1 hz).symm)
  have h6 := H z (mem_sphere_zero_iff_norm.1 hz).le
  rw [sub_zero, zpow_neg]
  field_simp

/-- **The profile**: a near vortex of small energy with a zero at the centre is near the radial
vortex. -/
theorem exists_forall_sub_profile_le (hκ : 0 < κ) (hg : IsProfile κ g) (K r : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ R ρ₀ : ℝ, 0 < R ∧ 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ c q α, IsNearVortex κ K ρ c R q α →
      ∫ z in ball c R, κ * (1 - ‖α z‖ ^ 2) ≤ 3 * Real.pi → α c = 0 → ∀ z ∈ closedBall c r,
        |‖α z‖ - ‖profileSection g (z - c)‖| ≤ ε := by
  obtain ⟨R, ρ₀, hR, hρ₀, h⟩ := exists_forall_isNearVortex hκ K (3 * Real.pi)
    (P := fun _ N => N 0 = 0 → ∀ z ∈ closedBall (0 : ℂ) r, |N z - ‖profileSection g z‖| ≤ ε)
    fun R N q' α' hR h1 h2 h3 h4 => by
      by_cases h0 : α' 0 = 0
      · obtain ⟨-, θ, h5⟩ := hg.exists_eq hκ h1 h2 h0 (by linarith [Real.pi_pos])
        obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 (h4 r) ε hε).exists
        refine ⟨n, fun _ z hz => ?_⟩
        have h6 := hn z hz
        rw [h5, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul, dist_comm,
          Real.dist_eq] at h6
        exact h6.le
      · obtain ⟨n, hn⟩ := (((h4 0).tendsto_at (mem_closedBall_self le_rfl)).eventually_ne
          (norm_ne_zero_iff.2 h0)).exists
        exact ⟨n, fun h5 => absurd h5 hn⟩
  refine ⟨R, ρ₀, hR, hρ₀, fun ρ hρ c q α h1 h2 h3 z hz => ?_⟩
  have h4 := h ρ hρ c q α h1 h2 (by simp [h3]) (z - c) (by simpa [dist_eq_norm] using hz)
  simpa using h4

/-- **The slices of a solution in a tube** are near vortices of the winding number, for winding
number zero and one. -/
theorem exists_forall_slice (hκ : 0 < κ) (hg : IsProfile κ g) (K : ℝ) :
    ∃ η₀, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ ε, 0 < ε → ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ ν μ s q α b,
      IsTubeSolution κ K ρ (2 * η * ρ) ν μ s q α b → ∀ t m,
        HasWinding m (η * ρ) (2 * η * ρ) (α t) →
        (∀ z, η * ρ ≤ ‖z‖ → ‖z‖ < 2 * η * ρ → 1 - ‖α t z‖ ^ 2 ≤ K / ρ ^ 2) → 0 ≤ m ∧
          (m = 0 → ∀ z, ‖z‖ < 2 * η * ρ → 1 - ε ≤ ‖α t z‖) ∧
          (m = 1 → ∃ c, ‖c‖ ≤ η * ρ ∧ ∀ z, ‖z‖ < 2 * η * ρ →
            |‖α t z‖ - ‖profileSection g (z - c)‖| ≤ ε) := by
  obtain ⟨C, hC, hE⟩ := exists_energy_le hκ K
  refine ⟨min 1 (C + 1)⁻¹, by positivity, fun η hη ε hε => ?_⟩
  have hη0 := hη.1
  have hCη : C * η ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (hη.2.trans (min_le_right _ _)) (by linarith : 0 ≤ C + 1)
    rw [mul_inv_cancel₀ (by linarith)] at h1
    linarith
  obtain ⟨ρ₀, hE⟩ := hE η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  have hε' : 0 < min (ε / 2) 1 := by positivity
  obtain ⟨R₁, ρ₁, hR₁, hρ₁, hQ⟩ := exists_forall_le_energy hκ ((1 + κ) * (1 + K) ^ 2) hε'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ w, r < ‖w‖ → 1 - ε / 2 < ‖profileSection g w‖ := by
    have h2 := (hg.isVortex.tendsto_norm hκ).eventually_const_lt
      (by linarith : 1 - ε / 2 < 1)
    rw [← cobounded_eq_cocompact] at h2
    obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h2
    exact ⟨R, fun z hz => hR (by simpa using hz)⟩
  obtain ⟨R₂, ρ₂, hR₂, hρ₂, hP⟩ := exists_forall_sub_profile_le hκ hg ((1 + κ) * (1 + K) ^ 2)
    (max r (2 * R₁)) hε
  refine ⟨max ρ₀ (max (max 1 (2 * K / ε + 2 * K)) (max (max ρ₁ ρ₂) ((R₁ + R₂) / η))),
    fun ρ hρ ν μ s q α b h t m hm hα => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨h0, ⟨hρ1, hρε⟩, ⟨h1, h2⟩, h3⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hR : 0 < η * ρ := mul_pos hη.1 hρ0
  rw [div_le_iff₀' hη0] at h3
  specialize hE ρ h0 ν μ s q α b h t m hm hα
  have h2ηρ : 2 * η * ρ = 2 * (η * ρ) := mul_assoc _ _ _
  have hK : 0 ≤ K := by
    have h4 := (norm_nonneg _).trans (h.norm_dbar_first_le t 0 (by rw [h2ηρ]; simpa using hR))
    exact nonneg_of_mul_nonneg_left h4 (inv_pos.2 hρ0)
  have hδ : K / ρ ^ 2 ≤ ε / 2 ∧ K / ρ ^ 2 ≤ 1 / 2 := by
    have h4 : K / ρ ^ 2 ≤ K / ρ := div_le_div_of_nonneg_left hK hρ0 (le_self_pow₀ hρ1 two_ne_zero)
    have h5 : 2 * K / ε ≤ ρ := by linarith
    have h6 : 0 ≤ 2 * K / ε := by positivity
    rw [div_le_iff₀ hε] at h5
    refine ⟨h4.trans ?_, h4.trans ?_⟩ <;> rw [div_le_iff₀ hρ0] <;> linarith
  have hfar (z : ℂ) (hz : η * ρ ≤ ‖z‖) (hz' : ‖z‖ < 2 * η * ρ) :
      1 - ε / 2 ≤ ‖α t z‖ ∧ 1 / 2 ≤ ‖α t z‖ := by
    have h4 := hα z hz hz'
    constructor <;> by_contra! h5 <;> nlinarith [norm_nonneg (α t z)]
  have hle (z : ℂ) (hz' : ‖z‖ < 2 * η * ρ) : ‖α t z‖ ≤ 1 + ε / 2 := by
    have h4 := h.norm_first_sq_le t z hz'
    by_contra! h5
    nlinarith
  -- the discs
  have hball {z : ℂ} (hz : ‖z‖ < η * ρ) {R : ℝ} (hR' : R ≤ η * ρ) :
      ball z R ⊆ ball 0 (2 * η * ρ) := fun w hw => by
    have h4 := norm_add_le (w - z) z
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball_zero_iff, h2ηρ]
    rw [sub_add_cancel] at h4
    linarith
  have hnear {z : ℂ} (hz : ‖z‖ < η * ρ) {R : ℝ} (hR' : R ≤ η * ρ) :=
    h.isNearVortex hκ hK hρ1 t (hball hz hR')
  have hQ' {z : ℂ} (hz : ‖z‖ < η * ρ) (hz' : ‖α t z‖ ≤ 1 - min (ε / 2) 1) :
      2 * Real.pi - 1 ≤ ∫ w in ball z R₁, κ * (1 - ‖α t w‖ ^ 2) := by
    have h4 := hQ ρ h1 z (q t) (α t) (hnear hz (by linarith)) hz'
    linarith [min_le_right (ε / 2) 1]
  have hpi := Real.pi_gt_three
  have hm0 : 0 ≤ m := by
    have h4 := (hE ∅ MeasurableSet.empty (empty_subset _)).1
    rw [setIntegral_empty] at h4
    by_contra! h5
    have h6 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    nlinarith
  refine ⟨hm0, fun hm0 z hz => ?_, fun hm1 => ?_⟩
  · by_contra! h4
    have h5 : ‖z‖ < η * ρ := by
      by_contra! h5
      linarith [(hfar z h5 hz).1]
    have h6 := hQ' h5 (h4.le.trans (by linarith [min_le_left (ε / 2) 1]))
    have h7 := (hE (ball z R₁) measurableSet_ball (hball h5 (by linarith))).1
    rw [hm0] at h7
    push_cast at h7
    linarith
  · have hcont := (h.isNearVortex hκ hK hρ1 t subset_rfl).contDiffOn_section.continuousOn
    obtain ⟨c, hc, hc0⟩ := exists_zero_of_hasLogOn (r'' := 3 / 2 * (η * ρ))
      (hm1.trans_ne one_ne_zero) (by positivity) (by linarith) (by rw [h2ηρ]; linarith) hcont
      (hm.hasLogOn hR (hcont.mono fun z hz => mem_ball_zero_iff.2 hz.2)
        fun z hz => norm_pos_iff.1 (one_half_pos.trans_le (hfar z hz.1.le hz.2).2))
    have hc' : ‖c‖ < η * ρ := by
      by_contra! h5
      have h6 := (hfar c h5 (by rw [h2ηρ]; linarith)).2
      rw [hc0, norm_zero] at h6
      linarith
    rw [hm1] at hE
    push_cast at hE
    refine ⟨c, hc'.le, fun z hz => ?_⟩
    by_cases h4 : z ∈ closedBall c (max r (2 * R₁))
    · refine hP ρ h2 c (q t) (α t) (hnear hc' (by linarith)) ?_ hc0 z h4
      have h5 := (hE (ball c R₂) measurableSet_ball (hball hc' (by linarith))).1
      linarith
    rw [mem_closedBall, not_le, max_lt_iff, dist_eq_norm] at h4
    have h5 := hr _ h4.1
    have h6 : ‖profileSection g (z - c)‖ ≤ 1 := hg.isVortex.norm_le_one _
    have h7 := hle z hz
    refine abs_le.2 ⟨?_, by linarith⟩
    by_contra! h8
    have h9 : ‖z‖ < η * ρ := by
      by_contra! h5
      linarith [(hfar z h5 hz).1]
    have h10 := hQ' h9 (by linarith [min_le_left (ε / 2) 1])
    have h11 := hQ' hc' (by rw [hc0, norm_zero]; linarith [min_le_right (ε / 2) 1])
    have h12 : Disjoint (ball z R₁) (ball c R₁) :=
      ball_disjoint_ball (by rw [dist_eq_norm]; linarith)
    have h13 := (hE (ball z R₁ ∪ ball c R₁) (measurableSet_ball.union measurableSet_ball)
      (union_subset (hball h9 (by linarith)) (hball hc' (by linarith)))).1
    rw [setIntegral_union h12 measurableSet_ball (hnear h9 (by linarith)).integrableOn
      (hnear hc' (by linarith)).integrableOn] at h13
    linarith

end SeibergWitten.VortexLine
