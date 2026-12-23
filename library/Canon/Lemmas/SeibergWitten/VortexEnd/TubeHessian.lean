/-
The linearised equation near ends with many sheets, on the product with the three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.HessianEstimate
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexEnd.TubePath

/-!
# The linearised equation near ends with many sheets

On the product of the line with the three-manifold the linearised Seiberg-Witten equation is bounded
below near the ends at elliptic orbits, with one constant for all small widths of the vortices. Here
all sheets that are not zero decay at the lowest rate, and together they turn less than once.

## Main results

* `SeibergWitten.VortexEnd.mul_ne_add_of_mul_lt`: the rates at which the coefficients of a field
  decay are no eigenvalues.
* `SeibergWitten.VortexEnd.IsSheets.exists_pathMean_le_hessian`: the estimate.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion Real

noncomputable section

namespace SeibergWitten.VortexEnd

/-- If `m` sheets turn less than once, then weights with their rate are between the eigenvalues. -/
theorem mul_ne_add_of_mul_lt {τ φ μ : ℝ} {m n : ℕ} (hμ : 0 < μ * τ)
    (hφ : ∃ N : ℤ, μ * τ = φ + 2 * π * N) (hm : m * (μ * τ) < 2 * π) {k : ℕ} (hk : k < m) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (N : ℤ) : τ * (min k n * μ * x) ≠ (k + 1) * φ + 2 * π * N := by
  obtain ⟨M, hM⟩ := hφ
  intro h
  have h1 : (0 : ℝ) ≤ min k n * x ∧ min k n * x ≤ k :=
    ⟨mul_nonneg (by positivity) hx.1, (mul_le_of_le_one_right (by positivity) hx.2).trans
      (by exact_mod_cast min_le_left k n)⟩
  have h2 : (k + 1 - min k n * x) * (μ * τ) = 2 * π * ((k + 1) * M - N : ℤ) := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
    linear_combination (k + 1 : ℝ) * hM - h
  have h3 : (k + 1 : ℝ) ≤ m := by exact_mod_cast hk
  have h4 : 0 < 2 * π * ((k + 1) * M - N : ℤ) := h2 ▸ mul_pos (by linarith) hμ
  have h5 : 2 * π * ((k + 1) * M - N : ℤ) < 2 * π * (1 : ℤ) := by
    rw [← h2, Int.cast_one, mul_one]
    exact (mul_le_mul_of_nonneg_right (by linarith) hμ.le).trans_lt hm
  have h6 : (0 : ℤ) < (k + 1) * M - N := by
    exact_mod_cast pos_of_mul_pos_right h4 Real.two_pi_pos.le
  have h7 : (k + 1) * M - N < (1 : ℤ) := by
    exact_mod_cast lt_of_mul_lt_mul_left h5 Real.two_pi_pos.le
  omega

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e} {κ ν : ℝ}

/-- **The linearised equation near an end with many sheets.** -/
theorem IsSheets.exists_pathMean_le_hessian (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hν : ∀ t, T.rotation t = ν)
    (hs : ∀ t, T.shear t = 0) {σ S μ : ℝ} {m n : ℕ} {a : Fin m → ℂ → ℂ} (hσ : σ = 1 ∨ σ = -1)
    (ha : IsSheets T.period (σ * ν * T.period) S a) (hκ : 0 < κ) (hμ : 0 < μ)
    (hr : HasRate μ S a n) (hφ : ∃ N : ℤ, μ * T.period = σ * ν * T.period + 2 * π * N)
    (hm : m * (μ * T.period) < 2 * π) : ∃ K ε S' : ℝ, 0 < ε ∧ S ≤ S' ∧
      ∀ (ρ R k d : ℝ) (g : ℂ → ℂ → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), 1 ≤ ρ →
        S' ≤ R → d ≤ T.radius → exp (k * T.period * I) = exp (m * ν * T.period * I) →
        IsNearPotential κ ρ T.period (σ * ν * T.period) R ε (sheetPolynomial ρ a) g →
        (∀ s p, R < σ * s → ‖p.2‖ < d →
          A s (T p) = tubeForm ν k ρ (fun b => g (σ * b)) s p ∧
          φ s (T p) = tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (σ * b))
            (fun b => g (σ * b)) s p) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun q : ℝ × Y => V q.1 q.2) →
        HasCompactSupport (fun q : ℝ × Y => V q.1 q.2) →
        tsupport (fun q : ℝ × Y => V q.1 q.2) ⊆ {q | R < σ * q.1 ∧ q.2 ∈ T.image d} →
          pathMean e V ≤ K * pathMean e (pathHessian he u 1 A φ V) := by
  obtain ⟨K, ε, S', hε, hS, hK⟩ := ha.exists_endIntegral_le_hessian hκ T.period_pos hr
    fun k hk x hx N => mul_ne_add_of_mul_lt (mul_pos hμ T.period_pos) hφ hm hk hx N
  refine ⟨√K, ε, S', hε, hS, fun ρ R k d g A φ V hρ hR hd hk hg hAφ hV hc hV' => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨x, y, hx, hy, h1, -, h2⟩ := exists_sq_mul_pathMean_sq hT hn hν hs hσ hρ0 hd hk
    ((ha.mono (hS.trans hR)).isEndPair hg) hAφ hV hc hV'
  have h3 := hK ρ R g x y hρ hR hg hx hy
  rw [← h1, ← h2, mul_left_comm] at h3
  have h4 := le_of_mul_le_mul_left h3 (by positivity)
  have h5 {W : ℝ → Y → SpinorPair} : 0 ≤ pathMean e W := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq (h5 (W := V))]
  refine (Real.sqrt_le_sqrt h4).trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq h5]

end SeibergWitten.VortexEnd
