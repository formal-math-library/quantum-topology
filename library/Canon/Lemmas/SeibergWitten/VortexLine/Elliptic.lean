/-
Vortices in a tube about an elliptic orbit.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Potential
import Canon.Lemmas.SeibergWitten.PlaneVortex.Rotation
import Canon.Lemmas.SeibergWitten.VortexLine.Elliptic.Localisation
import Canon.Lemmas.SeibergWitten.VortexLine.Elliptic.Variation
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Parallel
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Rotation

/-!
# Vortices about an elliptic orbit

In a frame turning with the linear flow there is no flow about an elliptic orbit, and solutions
return after a rotation. As their norm hardly changes in time, this rotation nearly keeps it.

## Main result

* `SeibergWitten.VortexLine.exists_forall_elliptic`: **periodic solutions about an elliptic orbit**
  are near the vortex with all zeros at the orbit.
-/

open Complex Set Filter Metric MeasureTheory Topology ContinuousLog SeibergWitten.PlaneVortex
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ}

/-- The vortex with all zeros at the centre is radial. -/
theorem exponent_eq_of_norm_eq (hκ : 0 < κ) {m : ℕ} {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hm : IsVortex κ (realConnection g) fun z => z ^ m * Real.exp (g z)) {z w : ℂ}
    (hzw : ‖z‖ = ‖w‖) : g z = g w := by
  obtain ⟨g', hg', hr, hm'⟩ := exists_isVortex_radial hκ m
  have h1 {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
      (hm : IsVortex κ (realConnection g) fun z => z ^ m * Real.exp (g z)) :=
    potential_eq hκ (Polynomial.monic_X_pow m) hg (by simpa using hm)
  rw [← h1 hg hm, h1 hg' hm', hr z w hzw]

/-- **Solutions that return after a rotation** are near the vortex with all zeros at the centre. -/
theorem exists_forall_isShearSolution_of_rotation (hκ : 0 < κ) {m : ℕ} {g : ℂ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hm : IsVortex κ (realConnection g) fun z => z ^ m * Real.exp (g z))
    {a : ℂ} (ha : ‖a‖ = 1) (ham : ∀ j, 0 < j → j ≤ m → a ^ j ≠ 1) (K : ℝ) {l ε : ℝ} (hl : 0 ≤ l)
    (hε : 0 < ε) :
    ∃ r₀ ρ₀ : ℝ, ∀ r ρ, r₀ ≤ r → ρ₀ ≤ ρ → ∀ s q α b,
      IsShearSolution κ K (2 * Real.pi * m + 1) 0 ρ r s q α b →
      (∀ t z, ‖z‖ < 2 * r → ‖α (t + l) z‖ = ‖α t (a * z)‖) →
      (∀ t, HasWinding m r (2 * r) (α t)) →
        ∀ t z, ‖z‖ < 2 * r → |‖α t z‖ - ‖z‖ ^ m * Real.exp (g z)| ≤ ε := by
  set K' := (1 + κ) * (1 + K) ^ 2
  obtain ⟨a₀, -, ha₀, hflux⟩ := exists_forall_le_integral κ K'
  obtain ⟨C₁, r₁, ρ₁, h₁⟩ := exists_forall_norm_le_of_rotation hκ K l ha ham
    (max_lt ha₀ one_half_lt_one : max a₀ (1 / 2) < 1)
  have hr₂ : 0 < |C₁| + 1 := by positivity
  obtain ⟨ρ₂, hρ₂, hflux⟩ := hflux (|C₁| + 1) hr₂
  obtain ⟨C₂, r₂, ρ₃, h₂⟩ :=
    exists_forall_norm_le_of_rotation hκ K l ha ham (by linarith : 1 - ε / 2 < 1)
  have hn (z : ℂ) : ‖z ^ m * (Real.exp (g z) : ℂ)‖ = ‖z‖ ^ m * Real.exp (g z) := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, Real.abs_exp]
  obtain ⟨C₃, h₃⟩ : ∃ r : ℝ, ∀ w : ℂ, r < ‖w‖ → 1 - ε / 2 < ‖w‖ ^ m * Real.exp (g w) := by
    have h1 := (hm.tendsto_norm hκ).eventually_const_lt (by linarith : 1 - ε / 2 < 1)
    rw [← cobounded_eq_cocompact] at h1
    obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h1
    exact ⟨R, fun z hz => by
      have h2 := hR (x := z) (by simpa using hz)
      rwa [hn] at h2⟩
  obtain ⟨R₁, ρ₄, hR₁, hρ₄, hrig⟩ := exists_forall_sub_le_of_rotation hκ hg hm
    (norm_pos_iff.1 (ha ▸ one_pos)) ham K' (max C₂ C₃) hr₂ hε
  obtain ⟨C, hC, hJ⟩ := exists_integral_sq_sub_sq_le hκ K hl
  obtain ⟨R, θ, r₃, ρ₅, ⟨hR1, hRR₁⟩, hθ, hRθ, hr₃, hρ₅, hfar'⟩ :=
    exists_forall_isParallelNear hκ K (2 * Real.pi * m + 1) C₁ (R₁ + R₁⁻¹)
      (by positivity : 0 < Real.pi * R₁⁻¹ ^ 2 * R₁⁻¹ ^ 2 / (C + 1))
  refine ⟨max (max r₁ (2 * (|C₁| + 1))) (max (max r₂ R₁) r₃),
    max (max (max ρ₁ ρ₂) (max ρ₃ ρ₄)) (max ρ₅ (|K| / (ε / 2))),
    fun r ρ hr hρ s q α b h hper hw t z hz => ?_⟩
  simp only [max_le_iff] at hr hρ
  obtain ⟨⟨hr1, hr2⟩, ⟨hr3, hr4⟩, hr5⟩ := hr
  obtain ⟨⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩, hρ5, hρ6⟩ := hρ
  have hr0 : 0 < r := by linarith
  have hρ1' : 1 ≤ ρ := hρ₅.trans hρ5
  have hK := h.nonneg hr0 hρ1'
  rw [abs_of_nonneg hK] at hρ6
  have hKρ := div_sq_le (half_pos hε) hρ1' hρ6
  have hfar (t : ℝ) (z : ℂ) (hz : C₁ < ‖z‖) (hz' : ‖z‖ < 2 * r) :
      a₀ ≤ ‖α t z‖ ∧ 1 / 2 ≤ ‖α t z‖ := by
    rw [← max_le_iff]
    by_contra! h3
    exact (h₁ r ρ hr1 hρ1 s q α b h hper t z hz' h3.le).not_gt hz
  by_cases hz' : ‖z‖ ≤ max C₂ C₃
  · have hnear {R : ℝ} (hR : R ≤ r) :=
      h.isNearVortex hκ hr0 hρ1' t (z := 0) (by simpa using hr0) hR
    have hcont (t : ℝ) : ContinuousOn (α t) (ball 0 (2 * r)) :=
      (h.isTubeSolution.isNearVortex hκ hK hρ1' t subset_rfl).contDiffOn_section.continuousOn
    have h0 (z : ℂ) (hz : C₁ < ‖z‖) (hz' : ‖z‖ < 2 * r) : α t z ≠ 0 :=
      norm_pos_iff.1 (one_half_pos.trans_le (hfar t z hz hz').2)
    obtain ⟨hρθ, hfar'⟩ := hfar' r ρ hr5 hρ5
    have hI := (hJ ρ R θ s q α b hρ1' hR1 hθ hρθ (h.isTubeSolution.congr (by linarith)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl)
      (fun t => hfar' 0 s q α b h t fun z hz hz' => (hfar t z hz hz').2) t).trans
        (by
          refine (mul_le_mul_of_nonneg_left hRθ hC).trans ?_
          rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
            _ ≤ Real.pi * R₁⁻¹ ^ 2 * R₁⁻¹ ^ 2)
    refine hrig ρ hρ4 (q t) (α t) (hnear hr4).1 (hnear hr4).2
      ((hnear le_rfl).1.contDiffOn_section.continuousOn.mono (ball_subset_ball hr2))
      (fun z₀ hz₀ => ?_) ?_ z (mem_closedBall_zero_iff.2 hz')
    · have h3 := mem_ball_zero_iff.1 hz₀
      obtain ⟨w, hw, h4⟩ := exists_mem_ball_norm_le (inv_pos.2 hR₁) (inv_pos.2 hR₁).le
        ((((hcont (t + l)).norm.pow 2).sub ((hcont t).norm.pow 2)).mono
          (ball_subset_ball (by linarith))) (by linarith : ‖z₀‖ + R₁⁻¹ ≤ R) hI
      have h5 := norm_add_le (w - z₀) z₀
      rw [← dist_eq_norm, sub_add_cancel] at h5
      exact ⟨w, hw, by rwa [← hper t w (by linarith [mem_ball.1 hw])]⟩
    · exact hflux ρ hρ2 (q t) (α t) (hnear hr2).1 m (hasLogOn_annulus hr₂ hr2 (by linarith)
        (hcont t) (fun z hz hz' => h0 z (by linarith [le_abs_self C₁]) hz')
        ((hw t).hasLogOn hr0 ((hcont t).mono fun z hz => mem_ball_zero_iff.2 hz.2)
          fun z hz => h0 z (by linarith [le_abs_self C₁, hz.1]) hz.2))
        fun z hz => (hfar t z (by linarith [le_abs_self C₁, hz.1]) (by linarith [hz.2])).1
  · obtain ⟨h3, h4⟩ := max_lt_iff.1 (not_le.1 hz')
    have h5 : 1 - ε / 2 < ‖α t z‖ := by
      by_contra! h5
      exact (h₂ r ρ hr3 hρ3 s q α b h hper t z hz h5).not_gt h3
    have h6 : ‖α t z‖ ≤ 1 + ε / 2 := le_of_sq_le_sq
      ((h.isTubeSolution.norm_first_sq_le t z hz).trans (by linarith [sq_nonneg ε])) (by positivity)
    have h7 := hm.norm_le_one z
    rw [hn] at h7
    exact abs_le.2 ⟨by linarith, by linarith [h₃ z h4]⟩

/-- **Elliptic orbits.** A periodic solution in a tube about an elliptic orbit is near the vortex
with all zeros at the orbit. -/
theorem exists_forall_elliptic (hκ : 0 < κ) {g : ℕ → ℂ → ℝ} (hg : ∀ d, ContDiff ℝ ∞ (g d))
    (h : ∀ d, IsVortex κ (realConnection (g d)) fun z => z ^ d * Real.exp (g d z)) (K k : ℝ) (M : ℕ)
    {l : ℝ} (hl : 0 < l) (hkl : ∀ m : ℕ, 0 < m → m ≤ M → exp (I * k * l * m) ≠ 1) :
    ∃ η₀, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ ε, 0 < ε → ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ s q α b,
      IsTubeSolution κ K ρ (2 * η * ρ) (fun _ => k) (fun _ => 0) s q α b →
        (∀ t z, ‖z‖ < 2 * η * ρ → α (t + l) z = α t z ∧ b (t + l) z = b t z) → ∀ m : ℕ, m ≤ M →
        (∀ t, HasWinding m (η * ρ) (2 * η * ρ) (α t)) →
        (∀ t z, η * ρ ≤ ‖z‖ → ‖z‖ < 2 * η * ρ → 1 - ‖α t z‖ ^ 2 ≤ K / ρ ^ 2) →
          ∀ t z, ‖z‖ < 2 * η * ρ → |‖α t z‖ - ‖z‖ ^ m * Real.exp (g m z)| ≤ ε := by
  obtain ⟨C, hC, hE⟩ := exists_energy_le hκ K
  refine ⟨min 1 (C + 1)⁻¹, by positivity, fun η hη ε hε => ?_⟩
  have hη0 := hη.1
  have hCη : C * η ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (hη.2.trans (min_le_right _ _)) (by linarith : 0 ≤ C + 1)
    rw [mul_inv_cancel₀ (by linarith)] at h1
    linarith
  obtain ⟨ρ₁, hE⟩ := hE η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  have H (m : ℕ) (hm : m ≤ M) := exists_forall_isShearSolution_of_rotation hκ (hg m) (h m)
    (a := exp (I * k * l)) (by simpa using norm_exp_mul k l 1) (fun j hj hjm => by
      rw [← exp_nat_mul, mul_comm]
      exact hkl j hj (hjm.trans hm)) K hl.le hε
  choose! r₀ ρ₀ H using H
  obtain ⟨B, hB⟩ := ((Set.finite_Iic M).image r₀).bddAbove
  obtain ⟨B', hB'⟩ := ((Set.finite_Iic M).image ρ₀).bddAbove
  refine ⟨max (max ρ₁ B') (B / η), fun ρ hρ s q α b hs hper m hm hw hα t z hz => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3⟩ := hρ
  have h0 : IsTubeSolution κ K ρ (2 * η * ρ) (fun _ => k) (fun t => (0 : ℝ) * exp (2 * I * k * t))
      s q α b := by simpa using hs
  have h' := h0.rotate
  have hw' (t : ℝ) := (hw t).rotate k t
  have hα' (t : ℝ) (z : ℂ) (hz : η * ρ ≤ ‖z‖) (hz' : ‖z‖ < 2 * η * ρ) :=
    hα t (exp (I * k * t) * z) (by rwa [norm_exp_mul]) (by rwa [norm_exp_mul])
  have hE' (t : ℝ) := hE ρ hρ1 _ _ _ _ _ _ h' t m (hw' t) (hα' t)
  rw [mul_assoc] at h'
  simp only [mul_assoc 2 η ρ] at hw' hα' hE'
  have h1 := H m hm (η * ρ) ρ ((hB (mem_image_of_mem r₀ hm)).trans ((div_le_iff₀' hη0).1 hρ3))
    ((hB' (mem_image_of_mem ρ₀ hm)).trans hρ2) _ _ _ _ {
      isTubeSolution := h'
      energy_le t S hS hr := ((hE' t S hS hr).1).trans (by push_cast; linarith)
      one_sub_le := hα' } (fun t z hz => by
        rw [(hper t _ (by rwa [norm_exp_mul, mul_assoc])).1, ← mul_assoc, ← exp_add]
        push_cast
        ring_nf) hw' t (exp (-(I * k * t)) * z)
  have h2 : ‖exp (-(I * k * t)) * z‖ = ‖z‖ := by
    rw [norm_mul, norm_exp]
    simp
  have h3 : exp (I * k * t) * (exp (-(I * k * t)) * z) = z := by
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  rw [h2, h3, exponent_eq_of_norm_eq hκ (hg m) (h m) h2] at h1
  exact h1 (by rwa [← mul_assoc])

end SeibergWitten.VortexLine
