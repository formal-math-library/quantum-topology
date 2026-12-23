/-
The spinor of a solution compared with the length of the field of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Zeros

/-!
# The spinor and the length of the field

Let `φ` be the spinor of a solution with the perturbation `r v - b`, where the field `v` may vanish.
The maximum principle for `|φ|² - (|v|² / δ + δ) / 2`, with a free constant `δ`, bounds `|φ|²` by
`|v|` up to `κ / (r |v|²)`.  For a smooth family of structures the constants are the same for all
parameters in a compact set.

## Main results

* `SeibergWitten.LargeField.exists_norm_sq_spinor_le_add`: the comparison.
* `SeibergWitten.LargeField.exists_norm_sq_spinor_le_of_ne_zero`,
  `SeibergWitten.LargeField.exists_norm_sq_spinor_le_of_ne_zero_family`: the bound off the zeros.
-/

open scoped ContDiff Manifold
open FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]

section Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Ω : Set Λ}
  {e : Λ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ p, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e p) univ}
  {u : Λ → (x : Y) → TangentSpace (𝓡 3) x} {v b : Λ → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he p) (u p)))
  (hn : ∀ p y, direction (he p) (u p) y ⬝ᵥ direction (he p) (u p) y = 1) (hΩ : IsCompact Ω)
  (hv : IsSmoothFunctionFamily v) (hb : IsSmoothFunctionFamily b)
include hE hdir hn hΩ hv hb

/-- **The comparison**, with one constant for a smooth family. -/
theorem exists_norm_sq_spinor_le_add : ∃ κ, 0 < κ ∧ ∀ p ∈ Ω, ∀ r, 0 < r → ∀ z B,
    IsPath (he p) (u p) (v p) (b p) r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ δ, 0 < δ → ∀ t y,
      ‖(z t).2 y‖ ^ 2 ≤ ((v p y ⬝ᵥ v p y) / δ + δ) / 2 + κ * (1 + 1 / δ ^ 2) / r := by
  obtain ⟨K, hK, h⟩ := exists_le_pathLaplacian_norm_sq (v := v) hE hdir hn hΩ hb
  obtain ⟨C, hC, hSC⟩ := exists_abs_pathLaplacian_dotProduct_self_le hE hΩ hv
  refine ⟨K + C + 2, by positivity, fun p hp r hr z B hz hB δ hδ t y => ?_⟩
  have hS0 (y : Y) : 0 ≤ v p y ⬝ᵥ v p y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  set c := (K + C + 2) * (1 + 1 / δ ^ 2) / r with hc
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hN := isSmoothFunctionFamily_norm_sq hφ
  have hS' : IsSmoothFunctionFamily fun (_ : ℝ) y => v p y ⬝ᵥ v p y :=
    isSmoothFunctionFamily_const ((isSmoothFunctionFamily_dotProduct_self hv).contMDiff p)
  have hc0 : 0 ≤ c := by positivity
  have hcs : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => δ / 2 + c := contMDiff_const
  have hg := (hN.sub (hS'.const_smul (1 / (2 * δ)))).sub hcs
  have key := nonpos_of_le_pathLaplacian (he p) hg (B := B ^ 2) (fun t y => ?_) (c := 1 / δ)
    (by positivity) (fun t y h0 => ?_) t y
  · have h1 : 1 / (2 * δ) * (v p y ⬝ᵥ v p y) = (v p y ⬝ᵥ v p y) / δ / 2 := by
      field_simp
    rw [smul_eq_mul, h1] at key
    linarith
  · have h1 := hS0 y
    have h2 : 0 ≤ (1 / (2 * δ)) • (v p y ⬝ᵥ v p y) := by positivity
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hB t y) 2
    linarith
  · have h1 := h p hp r z hr.le hz t y
    have h2 := abs_le.1 (hSC p hp t y)
    rw [pathLaplacian_sub (he p) (hN.sub (hS'.const_smul (1 / (2 * δ)))) hcs,
      pathLaplacian_sub (he p) hN (hS'.const_smul (1 / (2 * δ))),
      pathLaplacian_time (fun _ => δ / 2 + c), deriv_const', deriv_const, sub_zero]
    have h3 := pathLaplacian_const_mul (he p) hS' (1 / (2 * δ)) t y
    simp only [smul_eq_mul] at h0 h3 ⊢
    rw [h3]
    set N := ‖(z t).2 y‖ ^ 2
    set w := √(v p y ⬝ᵥ v p y)
    have hw : w ^ 2 = v p y ⬝ᵥ v p y := Real.sq_sqrt (hS0 y)
    rw [← hw] at h0
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have h4 : w ≤ 1 / (2 * δ) * w ^ 2 + δ / 2 := by
      have : 1 / (2 * δ) * w ^ 2 + δ / 2 - w = (w - δ) ^ 2 / (2 * δ) := by
        field_simp
        ring
      have : 0 ≤ (w - δ) ^ 2 / (2 * δ) := by positivity
      linarith
    have h5 : δ / 2 ≤ N := by
      have : 0 ≤ 1 / (2 * δ) * w ^ 2 := by positivity
      linarith
    have h6 : r * c = (K + C + 2) * (1 + 1 / δ ^ 2) := mul_div_cancel₀ _ hr.ne'
    have h7 : 0 ≤ r * c - K := by
      have : 0 ≤ (K + C + 2) * (1 / δ ^ 2) := by positivity
      linarith
    have h8 : r * c - K ≤ r * (N - w) - K := by gcongr; linarith
    have h9 : δ / 2 * (r * c - K) ≤ N * (r * (N - w) - K) := by gcongr
    have h10 : δ / 2 * (r * c - K) = δ / 2 * (C + 2) + (K + C + 2) * (1 / (2 * δ)) := by
      rw [h6]
      field_simp
      ring
    have h11 : 1 / (2 * δ) * pathLaplacian (e p) (fun _ y => v p y ⬝ᵥ v p y) t y ≤
        1 / (2 * δ) * C := by
      gcongr
      exact h2.2
    have h12 : 1 / δ = 2 * (1 / (2 * δ)) := by field_simp
    have h13 : 0 ≤ K * (1 / (2 * δ)) := by positivity
    have h14 : 0 ≤ δ / 2 * (C + 2) := by positivity
    linarith

/-- **The bound off the zeros**, with one constant for a smooth family. -/
theorem exists_norm_sq_spinor_le_of_ne_zero_family : ∃ κ, 0 < κ ∧ ∀ p ∈ Ω, ∀ r, 0 < r → ∀ z B,
    IsPath (he p) (u p) (v p) (b p) r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y w,
      w = √(v p y ⬝ᵥ v p y) → 0 < w → ‖(z t).2 y‖ ^ 2 ≤ w + κ / (r * w ^ 2) := by
  obtain ⟨κ, hκ, h⟩ := exists_norm_sq_spinor_le_add hE hdir hn hΩ hv hb
  obtain ⟨D, hD, hSD⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ
    fun _ => isSmoothFunctionFamily_dotProduct_self hv
  refine ⟨κ * (D + 1), by positivity, fun p hp r hr z B hz hB t y w hw hw0 => ?_⟩
  have hw2 : w ^ 2 = v p y ⬝ᵥ v p y :=
    hw ▸ Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have h1 := h p hp r hr z B hz hB w hw0 t y
  have h2 : w ^ 2 ≤ D := hw2 ▸ (le_abs_self _).trans (hSD () p hp y)
  have h3 : κ * (1 + 1 / w ^ 2) / r = κ * (w ^ 2 + 1) / (r * w ^ 2) := by field_simp
  have h4 : κ * (w ^ 2 + 1) / (r * w ^ 2) ≤ κ * (D + 1) / (r * w ^ 2) := by gcongr
  have h5 : (w ^ 2 / w + w) / 2 = w := by field_simp; ring
  rw [← hw2, h5, h3] at h1
  linarith

end Family

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

/-- **The bound off the zeros.** -/
theorem exists_norm_sq_spinor_le_of_ne_zero
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ∃ κ, 0 < κ ∧ ∀ r, 0 < r → ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y w,
      w = √(v y ⬝ᵥ v y) → 0 < w → ‖(z t).2 y‖ ^ 2 ≤ w + κ / (r * w ^ 2) := by
  obtain ⟨κ, hκ, h⟩ := exists_norm_sq_spinor_le_of_ne_zero_family (Λ := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (isSmoothFunctionFamily_const hb)
  exact ⟨κ, hκ, h 0 rfl⟩

end SeibergWitten.LargeField
