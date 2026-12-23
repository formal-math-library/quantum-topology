/-
Values near the modes of the second type.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Plane
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowComode
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowReduction

/-!
# Values near the modes of the second type

Near a holomorphic curve let `U` be a value of the linearised vortex equations with the scale `ρ`.
The formal adjoint, together with the mean of `U`, bounds `ρ` times the distance of `U` from the
modes of the second type.

## Main result

* `SeibergWitten.VortexSurface.exists_norm_sub_comode_le`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

private theorem mul_le_of_bounds {ρ x y z q C C' a : ℝ} (hρ : 0 ≤ ρ) (hy : 0 ≤ y) (hq : 0 ≤ q)
    (hx : x ≤ y + z) (hz : ρ * z ≤ C * q) (h : q + ρ * y ≤ C' * a) :
    ρ * x ≤ (|C| + 1) * C' * a := by
  have h1 := mul_le_mul_of_nonneg_left hx hρ
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self C) hq
  have h3 := mul_nonneg (abs_nonneg C) (mul_nonneg hρ hy)
  linarith [mul_le_mul_of_nonneg_left h (add_nonneg (abs_nonneg C) zero_le_one)]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  {κ d : ℝ} {g : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {m : ℝ → Y → Fin 3 → ℝ}
  (hσ : IsNormalSection he u v Ω σ P B) (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hg : IsProfile κ g) (hκ : 0 < κ)

include hu hu0 hv hvl hv1 hσ hd hc hΩ hg hκ

/-- **Values near the modes of the second type.** -/
theorem exists_norm_sub_comode_le : ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ U : ℝ → Y → SpinorPair,
    IsTestField Ω U → ∃ w : ℝ → Y → ℍ[ℝ], IsTestField Set.univ w ∧
      IsTestField Ω (spread σ d foot w) ∧ IsConormal he u v σ w ∧
      ρ * pathMean e (fun t y => U t y - comode he u κ g ρ σ (spread σ d foot w) t y) ≤
        C * (pathMean e (pathHessian he u (-1) (vortexForm he u v g ρ P σ)
          (vortexSpinor κ g ρ σ B) U) + pathMean e U) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨m, d₁, hm, hml, -, hd₁, hd₁d, hm1, C₀, hm2⟩ := hσ.exists_plane hn hn1 hv hvl hv1 hd.pos
  obtain ⟨C₁, ρ₁, d₂, hd₂, hd₂₁, h1⟩ := exists_norm_sub_comode_le_of_slow hu hu0 hv hvl hv1 hσ hd hc
    hΩ hg hκ hd₁ hd₁d hm hml hm1 ⟨C₀, hm2⟩
  obtain ⟨C₂, ρ₂, h2⟩ := exists_slowHalf_near hu hu0 hv hvl hv1 hσ hg hκ hd₂ hm hml
    (fun t y hp h => hm1 t y hp (h.trans_le hd₂₁))
    ⟨C₀, fun t y hp h => hm2 t y hp (h.trans_le hd₂₁)⟩ (s := -1) (.inr rfl)
  refine ⟨(|C₁| + 1) * C₂, max 1 (max ρ₁ ρ₂), fun ρ hρ U hU => ?_⟩
  obtain ⟨hρ1, hρ2, hρ3⟩ := (max_le_iff.trans (and_congr_right' max_le_iff)).1 hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  obtain ⟨V, hV, hVs, h3⟩ := h2 ρ hρ3 U hU
  simp only [slowHalf, if_neg (by norm_num : ¬(0 : ℝ) < -1)] at hVs
  obtain ⟨w, hw, hw1, hw2, h4⟩ := h1 ρ hρ2 V hV hVs
  refine ⟨w, hw, hw1, hw2, ?_⟩
  have h5 := isTestField_comode (κ := κ) (ρ := ρ) (he := he) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.imQ_mul hw1
  have h6 := (hU.isCompactPath.sub hV.isCompactPath).pathMean_add_le he
    (hV.isCompactPath.sub h5.isCompactPath)
  simp only [sub_add_sub_cancel] at h6
  refine mul_le_of_bounds hρ0.le (pathMean_nonneg _) ?_ h6 h4 h3
  exact add_nonneg (add_nonneg (add_nonneg (pathMean_nonneg _) (Finset.sum_nonneg fun i _ =>
    pathMean_nonneg _)) (mul_nonneg hρ0.le (pathMean_nonneg _))) (pathMean_nonneg _)

end SeibergWitten.VortexSurface
