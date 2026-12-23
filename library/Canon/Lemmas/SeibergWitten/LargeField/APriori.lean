/-
Solutions with a large perturbation and their bounds.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Slice

/-!
# Solutions with their a priori bounds

The bounds of a solution of the Seiberg-Witten equations on a closed three-manifold, for a large
perturbation `r v - b` along a unit field `v`, with one constant.

## Main definitions

* `SeibergWitten.LargeField.IsBoundedSolution`: solutions with these bounds.

## Main results

* `SeibergWitten.LargeField.exists_isBoundedSolution`: all solutions have them.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- A solution on the manifold with the a priori bounds for large perturbations. -/
structure IsBoundedSolution (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (v b : Y → Fin 3 → ℝ) (K r : ℝ)
    (x : MonopoleFloer.Field Y) : Prop where
  isPath : IsPath he u v b r fun _ => x
  norm_alpha_sq_le (y : Y) : ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 ≤ 1 + K / r
  norm_beta_sq_le (y : Y) : r * ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 ≤
    K * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + K / r)
  gradientNorm_alpha_sq_le (y : Y) :
    gradientNorm he u (fun _ => x.1) (alphaPath he u v fun _ => x) 0 y ^ 2 ≤
      K * r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + K / r)
  gradientNorm_beta_le (y : Y) :
    gradientNorm he u (fun _ => x.1) (betaPath he u v fun _ => x) 0 y ≤ K

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

/-- The bounds with a larger constant. -/
theorem IsBoundedSolution.mono {K K' r : ℝ} {x : MonopoleFloer.Field Y} (hr : 0 < r) (hK : K ≤ K')
    (hK0 : 0 ≤ K') (h : IsBoundedSolution he u v b K r x) : IsBoundedSolution he u v b K' r x := by
  have h1 : K / r ≤ K' / r := div_le_div_of_nonneg_right hK hr.le
  have h2 (y : Y) : K * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + K / r) ≤
      K' * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + K' / r) := by
    have h3 := h.norm_alpha_sq_le y
    exact (mul_le_mul_of_nonneg_right hK (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hK0)
  exact ⟨h.isPath, fun y => (h.norm_alpha_sq_le y).trans (by linarith),
    fun y => (h.norm_beta_sq_le y).trans (h2 y),
    fun y => (h.gradientNorm_alpha_sq_le y).trans (by
      linarith [mul_le_mul_of_nonneg_left (h2 y) hr.le]),
    fun y => (h.gradientNorm_beta_le y).trans hK⟩

variable [T2Space Y] [CompactSpace Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb

/-- **The a priori bounds** of solutions for large perturbations. -/
theorem exists_isBoundedSolution : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ x,
    IsPath he u v b r (fun _ => x) → IsBoundedSolution he u v b K r x := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_norm_sq_spinor_le hdir hn hv hv1 hb
  obtain ⟨K₂, hK₂, h₂⟩ := exists_norm_sq_betaPath_le hdir hn hv hv1 hb
  obtain ⟨K₃, hK₃, h₃⟩ := exists_gradientNorm_slice_le (he := he) hdir hn hv hv1 hb
  refine ⟨K₁ + K₂ + K₃, by positivity, fun r hr x hx => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((isPath_const_iff.1 hx).1.2.continuous.continuousOn)
  have hB' (t : ℝ) (y : Y) : ‖x.2 y‖ ≤ B := hB y (mem_univ y)
  have h4 (y : Y) : ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 ≤ 1 + K₁ / r := by
    have h5 := h₁ r hr0 _ B hx hB' 0 y
    rw [norm_sq_spinor_eq (z := fun _ => x) hn hv1 0 y] at h5
    linarith [sq_nonneg ‖betaPath he u v (fun _ => x) 0 y‖]
  set L := K₁ + K₂ + K₃
  have h5 (y : Y) : 0 ≤ 1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + L / r := by
    have : K₁ / r ≤ L / r := div_le_div_of_nonneg_right (by simp only [L]; linarith) hr0.le
    linarith [h4 y]
  have h6 {K : ℝ} (hK : 0 < K) (hL : K ≤ L) (y : Y) :
      K * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + K / r) ≤
        L * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + L / r) :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right hL hr0.le))
      hK.le).trans (mul_le_mul_of_nonneg_right hL (h5 y))
  have h7 : K₂ ≤ L := by simp only [L]; linarith
  have h8 : K₃ ≤ L := by simp only [L]; linarith
  refine ⟨hx, fun y => by linarith [h5 y], fun y => ?_, fun y => ?_, fun y => ?_⟩
  · exact (h₂ r (h7.trans hr) _ B hx hB' 0 y).trans (h6 hK₂ h7 y)
  · have h9 := (h₃ r (h8.trans hr) x hx 0 y).1
    have h10 := mul_le_mul_of_nonneg_left (h6 hK₃ h8 y) hr0.le
    linarith
  · exact (h₃ r (h8.trans hr) x hx 0 y).2.trans h8

end SeibergWitten.LargeField
