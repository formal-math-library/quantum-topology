/-
Functions on a strip are bounded by the variations of vortices.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlaneFunctions
import Canon.Lemmas.SeibergWitten.VortexSurface.StripModes

/-!
# Lower bounds for variations of vortices

A function on a strip is bounded by the variation of the vortices that it gives, if it is bounded by
its normal field along the curve. This is also true for a part of the function.

## Main results

* `SeibergWitten.VortexSurface.IsStripLift.exists_planeMean_le`
* `SeibergWitten.VortexSurface.IsStripLift.exists_planeMean_cutComponents_le`: parts of functions.
-/

open FloerAnalysis Manifold MeasureTheory SeibergWitten.DiscSurface SeibergWitten.LargeField Set
open SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface.IsStripLift

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {r κ K : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {f : ℂ → ℝ} {w : ℝ → Y → ℝ} {d : ℕ} {W : Fin d → Set ℂ} {π : ℝ × Y → ℂ}
  {L L' : ℝ × Y → EuclideanSpace ℂ (Fin d) →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  (h : IsStripLift he u v Ω σ P B r foot K W π L L' A A' C)
  (hS : IsCurveSetting he u v Ω σ P B r foot R)
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < r → ‖σ q.1 q.2‖ < r → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hσ : IsTransverseSection he u v σ) (hf : IsProfile κ f) (hκ : 0 < κ) (hw : HasBoundedDerivs e w)
  (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω) (hW : ∀ i t y, σ t y = 0 → π (t, y) ∈ W i → 1 < w t y)

include h hS hΩ hσ hf hκ hw hwΩ hW

/-- **Functions on the strip are bounded by the variations of the vortices**, if they are bounded by
the normal fields. -/
theorem exists_planeMean_le {N : ℝ} (hN : ∀ (η : ℝ → Y → ℍ[ℝ]) (b : ℂ → EuclideanSpace ℂ (Fin d)),
      IsTestField univ η → b ∈ componentTests W →
      (∀ t y, σ t y = 0 → η t y = L (t, y) (b (π (t, y)))) →
        ∫ z, ‖b z‖ ^ 2 ≤ N ^ 2 * curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) :
    ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (b : ℂ → EuclideanSpace ℂ (Fin d)), ρ₀ ≤ ρ → b ∈ componentTests W →
      planeMean b ≤ 2 * |N| * pathMean e (stripMode he u v κ f σ r foot π L ρ b) := by
  obtain ⟨ρ₀, h1⟩ := h.exists_sqrt_le_pathMean hS hΩ hf hκ
  exact ⟨ρ₀, fun ρ b hρ hb => h1 ρ N b hρ hb fun η hη hηb => hN η b hη hb hηb⟩

/-- **Parts of functions on the strip are bounded by the variations of the vortices** of the whole
functions, if this is true for the normal fields at the points of the curve. -/
theorem exists_planeMean_cutComponents_le {k : Fin d → ℂ → ℝ} (hk : ∀ i, ContDiff ℝ ∞ (k i))
    (hkL : ∀ b ∈ componentTests W, ∀ t y, σ t y = 0 →
      ‖L (t, y) (cutComponents k b (π (t, y)))‖ ^ 2 ≤
        ⟪L (t, y) (cutComponents k b (π (t, y))), L (t, y) (b (π (t, y)))⟫) {N : ℝ}
    (hN : ∀ (η : ℝ → Y → ℍ[ℝ]) (b : ℂ → EuclideanSpace ℂ (Fin d)), IsTestField univ η →
      b ∈ componentTests W → (∀ t y, σ t y = 0 → η t y = L (t, y) (cutComponents k b (π (t, y)))) →
        ∫ z, ‖cutComponents k b z‖ ^ 2 ≤
          N ^ 2 * curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) {c : ℝ} (hc : ∀ i z, |k i z| ≤ c)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (b : ℂ → EuclideanSpace ℂ (Fin d)), ρ₀ ≤ ρ → b ∈ componentTests W →
      planeMean (cutComponents k b) ≤
        2 * |N| * pathMean e (stripMode he u v κ f σ r foot π L ρ b) + γ * planeMean b := by
  obtain ⟨ρ₀, h1⟩ := h.exists_sqrt_le_pathMean hS hΩ hf hκ
  first
    | obtain ⟨C₁, hC₁, h2⟩ := h.exists_pathMean_sq_le hS hΩ hf hκ hw hwΩ hW
    | obtain ⟨C₁, hC₁, h2⟩ := h.exists_pathMean_sq_le hS hf hκ hw hwΩ hW
    | obtain ⟨C₁, hC₁, h2⟩ := h.exists_pathMean_sq_le hS hΩ hf hκ
    | obtain ⟨C₁, hC₁, h2⟩ := h.exists_pathMean_sq_le hS hf hκ
  first
    | obtain ⟨C₂, hC₂, h3⟩ := h.exists_pathMean_le hS hΩ hσ hf hκ hw hwΩ hW
    | obtain ⟨C₂, hC₂, h3⟩ := h.exists_pathMean_le hS hσ hΩ hf hκ hw hwΩ hW
    | obtain ⟨C₂, hC₂, h3⟩ := h.exists_pathMean_le hS hσ hf hκ hw hwΩ hW
    | obtain ⟨C₂, hC₂, h3⟩ := h.exists_pathMean_le hS hΩ hσ hf hκ
    | obtain ⟨C₂, hC₂, h3⟩ := h.exists_pathMean_le hS hσ hf hκ
  obtain ⟨δ, hδ, hδγ⟩ : ∃ δ > 0, 2 * |N| * δ ≤ γ := by
    refine ⟨γ / (2 * |N| + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith [abs_nonneg N]
  refine ⟨max ρ₀ (max 1 (C₁ * (2 * c ^ 2 + 1) / δ ^ 2)), fun ρ b hρ hb => ?_⟩
  obtain ⟨hρ₀, hρ1, hρC⟩ := (max_le_iff.1 hρ).imp id max_le_iff.1
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have ha : cutComponents k b ∈ componentTests W := fun i => (hb i).smul (hk i)
  have h4 := h1 ρ N _ hρ₀ ha fun η hη hηa => hN η b hη hb hηa
  have h5 := h2 ρ _ _ _ hρ1 ha ha hb (hkL b hb)
  have h6 := (le_abs_self _).trans
    ((h3 ρ _ hρ1 ha _ (.inl rfl)).1.isCompactPath.abs_integral_inner_le he
      (h3 ρ _ hρ1 hb _ (.inl rfl)).1.isCompactPath)
  have h7 : planeMean (cutComponents k b) ≤ |c| * planeMean b := by
    rw [← abs_abs c, ← planeMean_smul]
    refine planeMean_mono ((memLp_of_mem_componentTests hb).const_smul _) fun z => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_abs]
    exact norm_cutComponents_le (abs_nonneg c) fun i => (hc i z).trans (le_abs_self c)
  have h8 (b : ℂ → EuclideanSpace ℂ (Fin d)) : ∫ z, ‖b z‖ ^ 2 = planeMean b ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _)).symm
  have h9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (planeMean_nonneg _) h7 2)
    (by positivity : 0 ≤ 2 * (C₁ / ρ))
  rw [mul_pow, sq_abs] at h9
  have h10 : C₁ / ρ * (2 * c ^ 2 + 1) * planeMean b ^ 2 ≤ (δ * planeMean b) ^ 2 := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ0]
    exact (div_le_iff₀' (by positivity)).1 hρC
  rw [h8, h8] at h5
  change planeMean _ ≤ _ at h4
  have h11 := pathMean_nonneg (e := e) (stripMode he u v κ f σ r foot π L ρ b)
  have h12 := planeMean_nonneg b
  generalize pathMean e (stripMode he u v κ f σ r foot π L ρ (cutComponents k b)) = n at *
  generalize pathMean e (stripMode he u v κ f σ r foot π L ρ b) = n' at *
  have h13 : n ≤ n' + δ * planeMean b := by
    by_contra! h13
    have h14 : 0 ≤ δ * planeMean b := by positivity
    nlinarith
  calc _ ≤ 2 * |N| * (n' + δ * planeMean b) := h4.trans (by gcongr)
    _ = 2 * |N| * n' + 2 * |N| * δ * planeMean b := by ring
    _ ≤ _ := by gcongr

end SeibergWitten.VortexSurface.IsStripLift
