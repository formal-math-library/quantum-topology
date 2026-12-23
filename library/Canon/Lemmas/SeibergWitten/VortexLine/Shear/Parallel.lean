/-
Solutions in a tube with a shear are nearly parallel away from their vortices.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Localisation
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Time

/-!
# Solutions are nearly parallel away from their vortices

## Main result

* `SeibergWitten.VortexLine.exists_forall_isParallelNear`: if the vortices are near the orbit, the
  section is nearly parallel on some annulus, to any precision that the energy estimate needs.
-/

open Complex Set Filter Metric SeibergWitten.PlaneVortex

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ}

/-- **Away from the vortices the section is nearly parallel.** -/
theorem exists_forall_isParallelNear (hκ : 0 < κ) (K E C R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R θ r₀ ρ₀ : ℝ, (1 ≤ R ∧ R₀ ≤ R) ∧ θ ≤ 1 ∧ R ^ 4 * θ ≤ δ ∧ 2 * R ≤ r₀ ∧ 1 ≤ ρ₀ ∧
      ∀ r ρ, r₀ ≤ r → ρ₀ ≤ ρ → (K + 1) * (2 + 6 * κ) ≤ θ * ρ ∧ ∀ c s q α b,
        IsShearSolution κ K E c ρ r s q α b → ∀ t,
          (∀ z, C < ‖z‖ → ‖z‖ < 2 * r → 1 / 2 ≤ ‖α t z‖) → IsParallelNear κ K ρ R θ (α t) := by
  obtain ⟨R, ⟨R₁, ρ₁, hR₁, hρ₁, hdec⟩, hR⟩ := ((eventually_exists_forall_one_sub_le hκ
    ((1 + κ) * (1 + K) ^ 2) E 8 (by positivity : 0 < δ ^ 2 / (512 * (1 + |K| + 2 * κ)))).and
      (eventually_ge_atTop (max (max 1 δ) (max R₀ |C|)))).exists
  simp only [max_le_iff] at hR
  obtain ⟨⟨hR1, hRδ⟩, hRR₀, hRC⟩ := hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  set θ := δ / (2 * R) ^ 4 with hθ
  have hθ0 : 0 < θ := by positivity
  set η := θ ^ 2 / (2 * (1 + |K| + 2 * κ))
  have hη : 0 < η := by positivity
  refine ⟨2 * R, θ, max R₁ (4 * R), max ρ₁ (max (max 1 (|K| / η)) ((K + 1) * (2 + 6 * κ) / θ)),
    ⟨by linarith, by linarith⟩, (div_le_one (by positivity)).2 (hRδ.trans
      ((by linarith : R ≤ 2 * R).trans (le_self_pow₀ (by linarith) four_ne_zero))),
    (mul_div_cancel₀ _ (by positivity)).le, le_max_of_le_right (by linarith),
    le_max_of_le_right (le_max_of_le_left (le_max_left _ _)), fun r ρ hr hρ => ?_⟩
  simp only [max_le_iff] at hr hρ
  refine ⟨(div_le_iff₀' hθ0).1 hρ.2.2, fun c s q α b h t hfar z hz hz' => ?_⟩
  have hρ1 := hρ.2.1.1
  have hK := h.nonneg (by linarith) hρ1
  have h1 := div_sq_le hη hρ1 hρ.2.1.2
  obtain ⟨h3, h4⟩ := h.isNearVortex hκ (by linarith) hρ1 t (by linarith : ‖z‖ < r) hr.1
  have h5 := hdec ρ hρ.1 z (q t) (α t) h3 h4 fun w hw => by
    have h6 := norm_add_le (w - z) z
    have h7 := norm_sub_norm_le z w
    rw [mem_ball, dist_eq_norm] at hw
    rw [sub_add_cancel] at h6
    rw [norm_sub_rev] at h7
    exact hfar w (by linarith [le_abs_self C]) (by linarith)
  rw [le_div_iff₀ (by positivity), abs_of_nonneg hK] at h1 h5
  have h6 : θ ^ 2 = δ ^ 2 / (256 * R ^ 8) := by
    rw [hθ, div_pow, ← pow_mul, mul_pow]
    norm_num
  have h7 : 2 * (1 + K + 2 * κ) * (1 - ‖α t z‖ ^ 2) ≤ θ ^ 2 := by
    rw [h6, le_div_iff₀ (by positivity)]
    linarith
  linarith

end SeibergWitten.VortexLine
