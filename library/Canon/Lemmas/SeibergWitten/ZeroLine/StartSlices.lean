/-
The explicit field is near the solutions on the planes where the perturbation has no zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.Region
import Canon.Lemmas.SeibergWitten.ZeroLine.VacuumSlices

/-!
# The explicit field and the solutions on the planes

Near a line on which the component of a perturbation across the line is zero, the explicit field
along the zeros of a section is near the solutions on the planes across the line, if the component
along the line changes slowly and the perturbation has no zeros.

## Main result

* `SeibergWitten.ZeroLine.exists_isNearSlices_start`.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- **The explicit field is near the solutions on the planes** where the perturbation has no zeros.
The first bound for `c` says that it changes slowly, the second that it does not change where it is
positive on the line. -/
theorem exists_isNearSlices_start {g₀ : ℂ → ℝ} (hg₀ : IsProfile (1 / 2) g₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
      {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {F : Y → Fin 3 → ℝ},
      IsFlatLine he u v m n w D f μ c F → (∀ t, |deriv c t| ≤ δ * ‖μ‖) →
      ∀ {S K : Set (ℝ × ℂ)}, IsOpen S → S ⊆ K → IsCompact K → K ⊆ D →
      (∀ p ∈ K, c p.1 * |deriv c p.1| ≤ δ * (‖μ‖ ^ 2 * ‖p.2‖)) →
      (∀ p ∈ K, p.2 = 0 → c p.1 < 0 ∨ ∀ᶠ t in nhds p.1, c t = 1) →
      ∀ {v' d : ℝ → Y → Fin 3 → ℝ} {l : ℝ → Y → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]},
        (∀ t, ∀ᶠ p in nhdsSet K, 0 < l t (f p) ∧ F (f p) = l t (f p) • v' t (f p) ∧
          v' t (f p) ⬝ᵥ v' t (f p) = 1 ∧ P t (f p) = 0 ∧
          σ t (f p) = ‖μ‖⁻¹ • alphaPart (v' t (f p)) n (-(imQ m * w * lineValue n (μ / ‖μ‖))) ∧
          B t (f p) = (2 * ‖μ‖) • betaPart (v' t (f p)) n (-(imQ m * w * lineValue n (μ / ‖μ‖)))) →
        (∃ C, ∀ t, ∀ p ∈ K, ‖d t (f p)‖ ≤ C) →
        ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ {g : ℝ → ℂ → ℝ},
          (∀ t, IsPotential (1 / 2) (ρ ^ 2 * c t) (ρ ^ 2 * μ) (g t)) →
          IsNearSlices he u v m n w S f (1 / 2) ε (ρ ^ 2 * μ) (fun t => ρ ^ 2 * c t) g
            (fun t y => vortexForm he u v' g₀ ρ P σ t y + strengthForm e v' l t y)
            (fun t y => √(l t y) • correctedSpinor (1 / 2) ρ v' d
              (vortexSpinor (1 / 2) g₀ ρ σ B) t y) := by
  refine ⟨min ε (min (1 / 4) (ε / 48)), by positivity, fun {e he u v m n w D f μ c F} hF hc {S K} hS
    hSK hK hKD hcK h0 {v' d l σ P B} hst ⟨C, hd⟩ => ?_⟩
  have hδ1 := min_le_left ε (min (1 / 4) (ε / 48))
  have hδ2 := (min_le_right ε (min (1 / 4) (ε / 48))).trans (min_le_left _ _)
  have hδ3 := (min_le_right ε (min (1 / 4) (ε / 48))).trans (min_le_right _ _)
  have hδ0 : 0 < min ε (min (1 / 4) (ε / 48)) := by positivity
  generalize min ε (min (1 / 4) (ε / 48)) = δ at *
  have hμ := hF.rate_ne_zero
  have hSD := hSK.trans hKD
  have hs : IsStart m n w f μ F S v' l σ P B := by
    have h1 (t p) (hp : p ∈ S) := (hst t).self_of_nhdsSet p (hSK hp)
    exact ⟨fun t p hp => (h1 t p hp).1, fun t p hp => (h1 t p hp).2.1,
      fun t p hp => (h1 t p hp).2.2.1, fun t p hp => (h1 t p hp).2.2.2.1,
      fun t p hp => (h1 t p hp).2.2.2.2.1, fun t p hp => (h1 t p hp).2.2.2.2.2⟩
  have hQ (t p) (hp : p ∈ S) : ‖imQ (d t (f p))‖ ≤ ‖imQCLM‖ * C :=
    imQCLM.le_opNorm_of_le (hd t p (hSK hp))
  obtain ⟨δ₁, ρ₁, hδ₁, -, H₁⟩ := exists_near_ray (he := he) (u := u) hg₀ (half_pos hε) hμ
    (‖imQCLM‖ * C)
  have hU : IsOpen {p : ℝ × ℂ | ‖p.2‖ < δ₁ ∧ ∀ᶠ t in 𝓝 p.1, c t = 1} :=
    (isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_setOfPred_eventually_nhds.preimage continuous_fst)
  obtain ⟨ρ₂, H₂⟩ := exists_near_vacuum (he := he) (u := u) hg₀ (half_pos hε) (δ := δ / 2)
    (by linarith) (by linarith) hF (hK.diff hU)
    (fun p hp h1 => (h0 p hp.1 h1).resolve_right fun h2 => hp.2 ⟨by rwa [h1, norm_zero], h2⟩)
    (fun p hp => norm_acrossField_sub_le hδ0.le (hc p.1) (hcK p hp.1)) (‖imQCLM‖ * C)
  refine ⟨max 1 (max ρ₁ ρ₂), fun ρ hρ g hg => ?_⟩
  simp only [max_le_iff] at hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ.1
  have hρ2 : ‖(ρ : ℂ) ^ 2 * μ‖ = ρ ^ 2 * ‖μ‖ := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ0.le]
  refine ⟨{ hF.isFlatRegion with
      isOpen := hS
      contMDiffOn := hF.isFlatRegion.contMDiffOn.mono hSD
      mfderiv_apply := fun p hp => hF.isFlatRegion.mfderiv_apply p (hSD hp) },
    hF.injOn.mono hSD, hF.isFlatFrame, fun p hp => hF.direction_eq p (hSD hp),
    mul_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.2 hρ0.ne')) hμ, contDiff_const.mul hF.contDiff,
    fun t => ?_, hg, fun t p hp => ?_⟩
  · rw [deriv_const_mul _ (hF.contDiff.differentiable (by simp) t), abs_mul,
      abs_of_nonneg (sq_nonneg ρ), hρ2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hc t).trans (mul_le_mul_of_nonneg_right hδ1 (norm_nonneg _)))
      (sq_nonneg ρ)
  · have h4 : √(2 * (1 / 2)) = (1 : ℝ) := by norm_num
    simp only [h4, ofReal_one, one_mul]
    have h5 : ‖-(1 / 2 : ℝ) • star (vortexForm he u v' g₀ ρ P σ t (f p) +
          strengthForm e v' l t (f p)) + imQ m * lineValue v (realConnection (g p.1) p.2)‖ ≤
            ε / 2 * ‖betaSection (ρ ^ 2 * μ) (g p.1) p.2‖ ∧
        ‖√(l t (f p)) • correctedSpinor (1 / 2) ρ v' d (vortexSpinor (1 / 2) g₀ ρ σ B) t (f p) -
          partsSpinor m n w (profileSection (g p.1) p.2) (betaSection (ρ ^ 2 * μ) (g p.1) p.2)‖ ≤
            ε / 2 * ‖betaSection (ρ ^ 2 * μ) (g p.1) p.2‖ := by
      by_cases h6 : ‖p.2‖ < δ₁ ∧ ∀ᶠ t in 𝓝 p.1, c t = 1
      · refine H₁ hF hS hSD hs p hp h6.2 h6.1.le t (hQ t p hp) ρ hρ.2.1 ?_
        have h7 := hg p.1
        rwa [h6.2.self_of_nhds, mul_one] at h7
      · exact H₂ hS hSD hs p hp ⟨hSK hp, h6⟩ t (hQ t p hp) ρ hρ.2.2 (hg p.1)
    rw [div_mul_eq_mul_div] at h5
    exact exists_flatPair_of_le hF.isFlatFrame h5.1 h5.2

end SeibergWitten.ZeroLine
