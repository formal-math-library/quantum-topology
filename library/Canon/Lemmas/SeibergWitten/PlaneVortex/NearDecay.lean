/-
Where near vortices of bounded energy are nearly parallel.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.DiscIntegral
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearVortex
import Canon.Lemmas.SeibergWitten.PlaneVortex.UniformDecay
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Near vortices away from their zeros

## Main results

* `SeibergWitten.PlaneVortex.exists_forall_exists_norm_le`: near a point where a near vortex is not
  nearly parallel there is one where it is small.
* `SeibergWitten.PlaneVortex.eventually_exists_forall_one_sub_le`: **decay** away from the points
  where it is small.
* `SeibergWitten.PlaneVortex.exists_forall_le_integral`: the energy in a disc is bounded below by
  the winding number near its boundary.
* `SeibergWitten.PlaneVortex.eventually_le_degree`: so is the degree of a limit.
-/

open Complex Set Filter Metric MeasureTheory Topology ContinuousLog StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ}

/-- A vortex that is somewhere small has a zero. -/
theorem exists_eq_zero_of_norm_lt {q α : ℂ → ℂ} (hκ : 0 < κ) (h : IsVortex κ q α) {z : ℂ}
    (hz : ‖α z‖ < 1) : ∃ a, α a = 0 := by
  obtain ⟨P, u, hP, hu, hα, hI⟩ := h.exists_eq_mul_exp hκ
  have h1 : P.degree ≠ 0 := fun h1 => hz.ne (norm_eq_one_of_energy_lt hκ h
    (by rw [hI, Polynomial.natDegree_eq_of_degree_eq_some h1]; simp [Real.pi_pos]) z)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P h1
  exact ⟨a, by rw [hα, ha.eq_zero, zero_mul]⟩

/-- Near a point where a near vortex is not nearly parallel there is one where it is small. -/
theorem exists_forall_exists_norm_le (hκ : 0 < κ) (K E : ℝ) {a : ℝ} (ha : a < 1) :
    ∃ R ρ₀ : ℝ, 0 < R ∧ 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ c q α, IsNearVortex κ K ρ c R q α →
      ∫ z in ball c R, κ * (1 - ‖α z‖ ^ 2) ≤ E → ‖α c‖ ≤ a → ∃ z ∈ ball c R, ‖α z‖ ≤ 1 / 2 := by
  obtain ⟨R, ρ₀, hR, hρ₀, h⟩ := exists_forall_isNearVortex hκ K E
    (P := fun R N => N 0 ≤ a → ∃ z, ‖z‖ < R ∧ N z ≤ 1 / 2) fun R N q' α' hR h1 h2 h3 h4 => by
      by_cases h0 : ‖α' 0‖ < 1
      · obtain ⟨z, hz⟩ := exists_eq_zero_of_norm_lt hκ h1 h0
        obtain ⟨n, hn, hn'⟩ := ((hR.eventually_gt_atTop ‖z‖).and
          (((h4 ‖z‖).tendsto_at (mem_closedBall_zero_iff.2 le_rfl)).eventually_lt_const
            (by rw [hz, norm_zero]; norm_num : ‖α' z‖ < 1 / 2))).exists
        exact ⟨n, fun _ => ⟨z, hn, hn'.le⟩⟩
      · obtain ⟨n, hn⟩ := (((h4 0).tendsto_at (mem_closedBall_self le_rfl)).eventually_const_lt
          (by linarith : a < ‖α' 0‖)).exists
        exact ⟨n, fun h5 => absurd h5 hn.not_ge⟩
  refine ⟨R, ρ₀, hR, hρ₀, fun ρ hρ c q α h1 h2 h3 => ?_⟩
  obtain ⟨z, hz, hz'⟩ := h ρ hρ c q α h1 h2 (by simpa using h3)
  exact ⟨c + z, by simpa using hz, hz'⟩

/-- Vortices are nearly parallel far from their zeros. -/
theorem eventually_forall_one_sub_le (hκ : 0 < κ) (E : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ q α, IsVortex κ q α → ∫ z, κ * (1 - ‖α z‖ ^ 2) ≤ E →
      (∀ z ∈ ball (0 : ℂ) R, α z ≠ 0) → R ^ n * (1 - ‖α 0‖ ^ 2) ≤ ε := by
  choose c A hc hA hdec using fun m : ℕ => exists_one_sub_norm_sq_le hκ m
  obtain ⟨M, hM⟩ := exists_nat_gt E
  have h1 (m : ℕ) : ∀ᶠ R : ℝ in atTop, R ^ n * (m * (A m * Real.exp (-c m * R))) ≤ ε := by
    have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n (c m) (hc m)).const_mul (m * A m)
    rw [mul_zero] at h2
    filter_upwards [h2.eventually_le_const hε] with R hR
    refine le_of_eq_of_le ?_ hR
    rw [Real.rpow_natCast]
    ring
  filter_upwards [(Finset.eventually_all (Finset.range (M + 1))).2 fun m _ => h1 m,
    eventually_ge_atTop 0] with R hR hR0 q α h hE h0
  obtain ⟨P, u, hP, hu, hα, hI⟩ := h.exists_eq_mul_exp hκ
  have h2 : P.natDegree ∈ Finset.range (M + 1) := by
    rw [Finset.mem_range, ← Nat.cast_lt (α := ℝ)]
    push_cast
    rw [hI] at hE
    nlinarith [Real.pi_gt_three, P.natDegree.cast_nonneg (α := ℝ)]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (hR _ h2)
  refine (hdec P.natDegree h hP rfl hu hα 0).trans ((Multiset.sum_le_card_nsmul _
    (A P.natDegree * Real.exp (-c P.natDegree * R)) fun x hx => ?_).trans ?_)
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    have h3 : R ≤ ‖0 - a‖ := by
      rw [zero_sub, norm_neg]
      by_contra! h3
      exact h0 a (mem_ball_zero_iff.2 h3)
        (by rw [hα, (Polynomial.isRoot_of_mem_roots ha).eq_zero, zero_mul])
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hA _)
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left h3 (hc _).le
  · rw [nsmul_eq_mul, Multiset.card_map]
    have := hA P.natDegree
    gcongr
    exact P.card_roots'

/-- **Decay**: near vortices are nearly parallel far from the points where they are small. -/
theorem eventually_exists_forall_one_sub_le (hκ : 0 < κ) (K E : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ R' ρ₀ : ℝ, 0 < R' ∧ 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ c q α,
      IsNearVortex κ K ρ c R' q α → ∫ z in ball c R', κ * (1 - ‖α z‖ ^ 2) ≤ E →
        (∀ z ∈ ball c R, 1 / 2 ≤ ‖α z‖) → R ^ n * (1 - ‖α c‖ ^ 2) ≤ ε := by
  filter_upwards [eventually_forall_one_sub_le hκ E n (half_pos hε), eventually_gt_atTop 0]
    with R hR hR0
  obtain ⟨R', ρ₀, hR', hρ₀, h⟩ := exists_forall_isNearVortex hκ K E
    (P := fun _ N => (∀ z ∈ ball (0 : ℂ) R, 1 / 2 ≤ N z) → R ^ n * (1 - N 0 ^ 2) ≤ ε)
    fun R' N q' α' hR' h1 h2 h3 h4 => by
      by_contra! H
      have hlim (z : ℂ) := (h4 ‖z‖).tendsto_at (mem_closedBall_zero_iff.2 le_rfl)
      have h5 := hR q' α' h1 h3 fun z hz => by
        have h6 : 1 / 2 ≤ ‖α' z‖ := ge_of_tendsto (hlim z) (.of_forall fun n => (H n).1 z hz)
        exact norm_pos_iff.1 (by linarith)
      have h6 := ge_of_tendsto ((((hlim 0).pow 2).const_sub 1).const_mul (R ^ n))
        (.of_forall fun n => (H n).2.le)
      linarith
  refine ⟨R', ρ₀, hR', hρ₀, fun ρ hρ c q α h1 h2 h3 => ?_⟩
  have h4 := h ρ hρ c q α h1 h2 fun z hz => h3 (c + z) (by simpa using hz)
  simpa using h4

/-- The energy in a disc with a winding section near its boundary. -/
theorem exists_forall_le_integral (κ K : ℝ) : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ r, 0 < r → ∃ ρ₀, 0 < ρ₀ ∧
    ∀ ρ, ρ₀ ≤ ρ → ∀ q α, IsNearVortex κ K ρ 0 (2 * r) q α → ∀ m : ℤ,
      HasLogOn (fun z => α z * z ^ (-m)) (annulus r (2 * r)) →
      (∀ z ∈ annulus r (2 * r), a ≤ ‖α z‖) →
        2 * Real.pi * m - 1 ≤ ∫ z, discCutoff r z * (κ * (1 - ‖α z‖ ^ 2)) := by
  obtain ⟨C, hC, hflux⟩ := exists_abs_flux_sub_le
  set δ := 1 / (4 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨Real.exp (-δ), Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 hδ0), fun r hr => ?_⟩
  set a := Real.exp (-δ)
  have ha : 0 < a := Real.exp_pos _
  set η := min (min δ (a * δ / r)) (1 / (8 * Real.pi * r ^ 2))
  have hη : 0 < η := by positivity
  refine ⟨|K| / η + 1, by positivity, fun ρ hρ q α h m hm hα => ?_⟩
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have h1 : K / ρ ≤ η := by
    rw [div_le_iff₀ hρ0]
    have h2 : |K| / η ≤ ρ := by linarith
    rw [div_le_iff₀ hη] at h2
    linarith [le_abs_self K]
  obtain ⟨⟨h2, h3⟩, h4⟩ : (K / ρ ≤ δ ∧ K / ρ ≤ a * δ / r) ∧ K / ρ ≤ 1 / (8 * Real.pi * r ^ 2) := by
    rwa [← le_min_iff, ← le_min_iff]
  have hb : annulus r (2 * r) ⊆ ball 0 (2 * r) := fun z hz => mem_ball_zero_iff.2 hz.2
  have h5 := hflux r m δ (δ / r) q α hr h.contDiffOn_connection h.contDiffOn_section hm
    fun z hz => by
      have h6 := ha.trans_le (hα z hz)
      have h7 := Real.log_le_log ha (hα z hz)
      have h8 := Real.log_le_sub_one_of_pos (x := ‖α z‖ ^ 2) (by positivity)
      have h9 := h.norm_sq_le z (hb hz)
      rw [Real.log_exp] at h7
      rw [Real.log_pow] at h8
      push_cast at h8
      refine ⟨abs_le.2 ⟨h7, by linarith⟩, ?_⟩
      rw [norm_div, div_le_iff₀ h6]
      refine ((h.norm_dbar_le z (hb hz)).trans h3).trans ?_
      rw [mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_left (hα z hz) (by positivity)
  have h6 := abs_integral_discCutoff_sub_le (δ := 1 / (8 * Real.pi * r ^ 2)) hr
    (f := fun z => 2 * (wirtinger q z).im) (f' := fun z => κ * (1 - ‖α z‖ ^ 2))
    (continuousOn_const.mul (continuous_im.comp_continuousOn
      (contDiffOn_wirtinger isOpen_ball h.contDiffOn_connection).1.continuousOn))
    (continuousOn_const.mul (continuousOn_const.sub (h.contDiffOn_section.continuousOn.norm.pow 2)))
    fun z hz => (h.abs_curvature_sub_le z hz).trans h4
  have h7 : 1 / (8 * Real.pi * r ^ 2) * (Real.pi * (2 * r) ^ 2) = 1 / 2 := by
    field_simp
    norm_num
  have h8 : C * (δ + r * (δ / r)) ≤ 1 / 2 := by
    rw [mul_div_cancel₀ _ hr.ne', hδ]
    field_simp
    linarith
  simp only [mul_comm (discCutoff r _) (2 * _)] at h6
  rw [h7] at h6
  have h9 := abs_le.1 h6
  have h10 := abs_le.1 (h5.trans h8)
  linarith

/-- The degree of a limit of functions with energy in a disc. -/
theorem eventually_le_degree (hκ : 0 < κ) {q α : ℂ → ℂ} (h : IsVortex κ q α) {d : ℕ}
    (hd : ∫ z, κ * (1 - ‖α z‖ ^ 2) = 2 * Real.pi * d) {r : ℝ} (hr : 0 < r) {N : ℕ → ℂ → ℝ}
    (hN : TendstoUniformlyOn N (fun z => ‖α z‖) atTop (closedBall 0 (2 * r))) :
    ∀ᶠ n in atTop, ContinuousOn (N n) (ball 0 (2 * r)) → ∀ m : ℤ,
      2 * Real.pi * m - 1 ≤ ∫ z, discCutoff r z * (κ * (1 - N n z ^ 2)) → m ≤ d := by
  have hα := h.contDiff_section.continuous
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hN (min 1 (1 / (12 * κ * Real.pi * r ^ 2)))
    (by positivity)] with n hn hN m hm
  have h1 := abs_integral_discCutoff_sub_le (δ := 1 / (4 * Real.pi * r ^ 2)) hr
    (f := fun z => κ * (1 - N n z ^ 2)) (f' := fun z => κ * (1 - ‖α z‖ ^ 2))
    (continuousOn_const.mul (continuousOn_const.sub (hN.pow 2)))
    (continuousOn_const.mul (continuousOn_const.sub (hα.norm.continuousOn.pow 2)))
    fun z hz => by
      have h2 := hn z (ball_subset_closedBall hz)
      rw [lt_min_iff, Real.dist_eq] at h2
      have h3 : |‖α z‖ + N n z| ≤ 3 := by
        have := abs_lt.1 h2.1
        have := h.norm_le_one z
        exact abs_le.2 ⟨by linarith [norm_nonneg (α z)], by linarith⟩
      rw [← mul_sub κ, sub_sub_sub_cancel_left, sq_sub_sq, abs_mul, abs_mul, abs_of_pos hκ]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul h3 h2.2.le (abs_nonneg _)
        zero_le_three) hκ.le).trans_eq ?_
      field_simp
      norm_num
  have h2 : 1 / (4 * Real.pi * r ^ 2) * (Real.pi * (2 * r) ^ 2) = 1 := by
    field_simp
    norm_num
  have h3 : ∫ z, discCutoff r z * (κ * (1 - ‖α z‖ ^ 2)) ≤ ∫ z, κ * (1 - ‖α z‖ ^ 2) := by
    have h4 (z : ℂ) : 0 ≤ κ * (1 - ‖α z‖ ^ 2) :=
      mul_nonneg hκ.le (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (h.norm_le_one z)))
    exact integral_mono_of_nonneg
      (.of_forall fun z => mul_nonneg (discCutoff_mem r z).1 (h4 z)) (h.integrable.const_mul κ)
      (.of_forall fun z => mul_le_of_le_one_left (h4 z) (discCutoff_mem r z).2)
  rw [h2, abs_le] at h1
  rw [hd] at h3
  by_contra! h4
  have h5 : (d : ℝ) + 1 ≤ m := by exact_mod_cast h4
  nlinarith [Real.pi_gt_three]

/-- The winding number on a smaller annulus. -/
theorem hasLogOn_annulus {α : ℂ → ℂ} {m : ℤ} {r r₁ r₂ : ℝ} (hr : 0 < r) (hr₁ : 2 * r ≤ r₁)
    (hr₂ : r₁ < r₂) (hα : ContinuousOn α (ball 0 r₂)) (h0 : ∀ z, r ≤ ‖z‖ → ‖z‖ < r₂ → α z ≠ 0)
    (h : HasLogOn (fun z => α z * z ^ (-m)) (annulus r₁ r₂)) :
    HasLogOn (fun z => α z * z ^ (-m)) (annulus r (2 * r)) := by
  obtain ⟨R, hR, hR'⟩ := exists_between hr₂
  obtain ⟨n, hn⟩ := exists_zpow_hasLogOn_annulus (isCompact_closedBall (0 : ℂ) R)
    (convex_closedBall 0 R) hr (closedBall_subset_closedBall (by linarith))
    (hα.mono (sdiff_subset.trans (closedBall_subset_ball hR'))) fun z hz =>
      h0 z (by simpa using hz.2) ((mem_closedBall_zero_iff.1 hz.1).trans_lt hR')
  simp only [sub_zero] at hn
  have h1 : sphere (0 : ℂ) R ⊆ annulus r₁ r₂ := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ hR, hz ▸ hR'⟩
  have h2 : sphere (0 : ℂ) R ⊆ closedBall 0 R \ ball 0 r := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_closedBall_zero_iff.2 hz.le, fun h => by linarith [mem_ball_zero_iff.1 h]⟩
  have h3 : m - n = 0 := eq_zero_of_hasLogOn_zpow_sphere (c := 0) (by linarith : 0 < R)
    (((hn.mono h2).div (h.mono h1)).congr fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      have h4 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have h5 := h0 z (by linarith) (by linarith)
      rw [sub_zero, zpow_sub₀ h4, zpow_neg, zpow_neg]
      field_simp)
  rw [sub_eq_zero.1 h3]
  exact hn.mono fun z hz => ⟨mem_closedBall_zero_iff.2 (by linarith [hz.2]),
    fun h => hz.1.not_gt (mem_ball_zero_iff.1 h)⟩

end SeibergWitten.PlaneVortex
