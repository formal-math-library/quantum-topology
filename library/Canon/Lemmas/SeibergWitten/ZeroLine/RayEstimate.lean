/-
The linearised Seiberg-Witten equations along the first part of a line of vortices.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.BetaBounds
import Canon.Lemmas.SeibergWitten.ZeroLine.RegionEstimate

/-!
# The linearised equations along a ray

A zero of the perturbation of the Seiberg-Witten equations is the end of a line of vortices. As long
as the perturbation along this line is not large, in comparison with its growth across the line, the
linearised equations bound variations.

## Main results

* `SeibergWitten.ZeroLine.exists_one_le_norm_betaSection`: there the part `β` is not small.
* `SeibergWitten.ZeroLine.IsNearSlices.exists_pathMean_le_of_lt`: the estimate.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

/-- Where the component of the perturbation along the line is not large, the part `β` of the
solutions is not small. -/
theorem exists_one_le_norm_betaSection {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {c Λ : ℝ} {m : ℂ}
    {g : ℂ → ℝ}, 0 < Λ → 1 ≤ Λ ^ 3 * ‖m‖ → c ≤ Λ * ‖m‖ → IsPotential κ c m g → ∀ z,
      1 ≤ C * Λ * ‖betaSection m g z‖ := by
  obtain ⟨B, hB, h⟩ := exists_norm_betaSection_bounds hκ
  refine ⟨4 * B, by positivity, fun {c Λ m g} hΛ hm hc hg z => ?_⟩
  have hm0 : 0 < ‖m‖ := by
    by_contra h1
    have h2 : ‖m‖ = 0 := le_antisymm (not_lt.1 h1) (norm_nonneg _)
    rw [h2, mul_zero] at hm
    linarith
  -- the third root
  obtain ⟨q, hq, hq3, hq2⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 3 = ‖m‖ ∧ ‖m‖ ^ (2 / 3 : ℝ) = q ^ 2 := by
    refine ⟨‖m‖ ^ (1 / 3 : ℝ), by positivity, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
      norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
      norm_num
  have hΛq : 1 ≤ Λ * q := by
    by_contra h1
    have h2 := pow_lt_one₀ (by positivity) (not_le.1 h1) three_ne_zero
    rw [mul_pow, hq3] at h2
    linarith
  obtain ⟨b, hb⟩ : ∃ b, b = ‖betaSection m g z‖ := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ norm_nonneg _
  have hS : fieldSize c m z = |c| + ‖m‖ * ‖z‖ + q ^ 2 := by rw [fieldSize, hq2]
  have hz : 0 ≤ ‖m‖ * ‖z‖ := by positivity
  have hS0 : 0 < fieldSize c m z := by rw [hS]; positivity
  have hr := Real.sqrt_pos.2 hS0
  have hqS : q ≤ √(fieldSize c m z) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hS]
    linarith [abs_nonneg c]
  have hΛS : 1 ≤ Λ * √(fieldSize c m z) := hΛq.trans (by gcongr)
  obtain ⟨h1, h2⟩ := h (norm_pos_iff.1 hm0) hg z
  rw [← hb] at h1 h2 ⊢
  rcases le_total c 0 with hc0 | hc0
  · have h3 := mul_le_mul_of_nonneg_left (h1 hc0) hΛ.le
    have h4 : 0 ≤ 3 * (Λ * (B * b)) := by positivity
    linarith
  · have h3 := (h2 hc0).1
    have hrS := Real.mul_self_sqrt hS0.le
    rcases le_total (‖m‖ * ‖z‖) (c + q ^ 2) with h4 | h4
    · have h5 : q ^ 2 ≤ Λ * ‖m‖ := by
        rw [← hq3]
        linarith [mul_le_mul_of_nonneg_right hΛq (sq_nonneg q)]
      have h6 : fieldSize c m z ≤ 4 * Λ * ‖m‖ := by
        rw [hS, abs_of_nonneg hc0]
        linarith
      have h7 : ‖m‖ * (√(fieldSize c m z))⁻¹ ≤ B * (b * √(fieldSize c m z)) :=
        h3.trans' (by gcongr; linarith [norm_nonneg z])
      rw [← div_eq_mul_inv, div_le_iff₀ hr, mul_assoc, mul_assoc, hrS] at h7
      have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hB.le hb0)
      refine le_of_mul_le_mul_right ?_ hm0
      linarith
    · have h5 : fieldSize c m z ≤ 2 * (‖m‖ * ‖z‖) := by
        rw [hS, abs_of_nonneg hc0]
        linarith
      have h6 : ‖m‖ * ‖z‖ ≤ B * (b * √(fieldSize c m z)) :=
        h3.trans' (by gcongr; linarith [inv_nonneg.2 hr.le])
      have h7 : √(fieldSize c m z) ≤ 2 * (B * b) := by
        refine le_of_mul_le_mul_right ?_ hr
        rw [hrS]
        linarith
      have h8 := mul_le_mul_of_nonneg_left h7 hΛ.le
      have h9 : 0 ≤ Λ * (B * b) := by positivity
      linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

theorem IsNearSlices.mono_set {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D D' : Set (ℝ × ℂ)}
    {f : ℝ × ℂ → Y} {κ ε ε' : ℝ} {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    (h : IsNearSlices he u v m n w D f κ ε μ c g A φ) (hD' : IsOpen D') (hD : D' ⊆ D)
    (hε : ε ≤ ε') : IsNearSlices he u v m n w D' f κ ε' μ c g A φ :=
  { h with
    isFlatRegion := { h.isFlatRegion with
      isOpen := hD'
      contMDiffOn := h.isFlatRegion.contMDiffOn.mono hD
      mfderiv_apply := fun p hp => h.isFlatRegion.mfderiv_apply p (hD hp) }
    injOn := h.injOn.mono hD
    direction_eq := fun p hp => h.direction_eq p (hD hp)
    abs_deriv_le := fun t => (h.abs_deriv_le t).trans (by gcongr)
    exists_pair := fun t p hp => by
      obtain ⟨x, y, h1, h2, h3⟩ := h.exists_pair t p (hD hp)
      exact ⟨x, y, h1, h2.trans (by gcongr), h3.trans (by gcongr)⟩ }

/-- **The linearised equations near a line of zeros** where the component of the perturbation along
the line is not large. -/
theorem IsNearSlices.exists_pathMean_le_of_lt [T2Space Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {κ : ℝ} (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
      {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {Λ s : ℝ},
      IsNearSlices he u v m n w D f κ ε μ c g A φ →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      0 < Λ → 1 ≤ Λ ^ 3 * ‖μ‖ → s = 1 ∨ s = -1 → ∀ V : ℝ → Y → SpinorPair,
        IsTestField {q : ℝ × Y | q.2 ∈ f '' {p ∈ D | c p.1 < Λ * ‖μ‖}} V →
          pathMean e V ≤ C * Λ * pathMean e (pathHessian he u s A φ V) := by
  obtain ⟨ε, C, hε, hC, h⟩ := IsNearSlices.exists_pathMean_le (Y := Y) hκ
  obtain ⟨B, hB, hβ⟩ := exists_one_le_norm_betaSection hκ
  refine ⟨ε, C * B, hε, by positivity, fun {e he u v m n w D f μ c g A φ Λ s} hN hu hA hφ hΛ hμ hs
    V hV => ?_⟩
  have hD : IsOpen {p ∈ D | c p.1 < Λ * ‖μ‖} := hN.isFlatRegion.isOpen.inter
    (isOpen_lt (hN.contDiff.continuous.comp continuous_fst) continuous_const)
  have h1 := h (hN.mono_set hD (sep_subset _ _) le_rfl) hu hA hφ (fun _ => (B * Λ)⁻¹)
    continuous_const (fun p hp => by
      rw [abs_of_pos (by positivity), inv_le_iff_one_le_mul₀' (by positivity)]
      exact hβ hΛ hμ hp.2.le (hN.isPotential p.1) p.2) s hs V hV
  have h2 : IsCompactPath fun t y => (B * Λ)⁻¹ • V t y :=
    hV.isCompactPath.of_eq_zero (hV.isCompactPath.1.const_smul (B * Λ)⁻¹) fun t y h => by
      rw [h, smul_zero]
  refine (h2.pathMean_le_mul he (c := B * Λ) (by positivity) fun t y => ?_).trans
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ (by positivity)]

end SeibergWitten.ZeroLine
