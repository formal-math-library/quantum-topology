/-
The linearised equation of a holomorphic curve on strips between two edges.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneStrip
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartSolution

/-!
# Strips between two edges

On a strip of a holomorphic curve between two edges with walls behind them the linearised equation
has solutions if the directions at the edges differ. They are cut off behind barriers in the walls,
where they are small, and slowly along the strip.

## Main result

* `SeibergWitten.VortexSurface.exists_isNearlySolvable_of_strip`: the solutions, up to a small
  error.
-/

open Complex SeibergWitten.DiscSurface Set
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Strips with two edges**: if the directions at the edges differ, and the walls behind them end
behind barriers, the equation can be solved up to a small error. -/
theorem exists_isNearlySolvable_of_strip {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) :
    ∃ c₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∃ a : ℝ, ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → ℓ ≤ 1 → κ * ℓ ≤ c₀ →
      ∃ r₀ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
        {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {K₁ r τ x₀ x₁ x₂ x₃ : ℝ} {p q : ℂ}
        {S : Set ℝ}
        {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ} {J : Set ℝ} {β : ℝ → ℝ}
        {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {Z Z' : Set (ℝ × Y)}, 0 < r → r ≤ r₀ →
        1 ≤ K₁ → IsWallOperator K κ ℓ r τ p q univ S m c A A' Q → θ ≤ ‖p - q‖ →
        IsBarrier a r univ S m x₀ x₁ →
        IsBarrier a r univ {x | ℓ - x ∈ S} (fun z => m (ℓ - conj z)) x₃ x₂ →
        IsOpen J → ContDiff ℝ ∞ β → (∀ x, β x ∈ Icc 0 1 ∧ |deriv β x| ≤ ε) → tsupport β ⊆ J →
        IsRetraction e σ d foot R → IsCurveChart he u v σ P B d foot K₁
          {z | z.im ∈ J ∧ z.re ∈ Ioo (x₁ - 2 * r) (ℓ - x₂ + 2 * r)} F k k' A A' Q →
        (∀ z : ℂ, z.im ∈ J → |z.im| ≤ 2 * |(F z).1| + 1) →
        (∀ p ∈ Z, σ p.1 p.2 = 0 → ∃ z, β z.im = 1 ∧ z.re ∈ Icc x₀ (ℓ - x₃) ∧ F z = p) →
        (∀ z : ℂ, z.im ∈ J → z.re ∈ Icc (x₁ - r) (ℓ - x₂ + r) → F z ∈ Z') →
          IsNearlySolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z')
            (C * K₁) (C * K₁ ^ 2 * ε)
            {s | IsTestField univ s ∧ ∀ t y, σ t y = 0 → s t y = 0} := by
  obtain ⟨c₀, hc₀, C, hC, h1⟩ := exists_isPlaneSolvable_of_strip hK hθ
  refine ⟨c₀, hc₀, C, hC, fun ε hε => ?_⟩
  obtain ⟨a, h1⟩ := h1 ε hε
  refine ⟨a, fun κ ℓ hκ hℓ hℓ1 hκℓ => ?_⟩
  obtain ⟨r₀, hr₀, h1⟩ := h1 κ ℓ hκ hℓ hℓ1 hκℓ
  refine ⟨r₀, hr₀, ?_⟩
  intro e he u v σ P B d foot R K₁ r τ x₀ x₁ x₂ x₃ p q S m c A A' Q J β F k k' Z Z' hr hrr hK₁ hA
    hpq hb hb' hJ hβ hβ' hβJ hd hF hFt hZ hZ'
  obtain ⟨hA1, hA2, hA3, -⟩ := hA.contDiffOn
  have hβJ' {z : ℂ} (hz : β z.im = 1) : z.im ∈ tsupport β := subset_tsupport _ (by
    show β z.im ≠ 0
    rw [hz]
    exact one_ne_zero)
  have hK₀ : 0 ≤ K₁ := zero_le_one.trans hK₁
  refine (hF.isNearlySolvable hd hK₁ (h1 hr hrr hA hpq hb hb' hβ hβ') isOpen_univ hA1.continuousOn
    hA2.continuousOn hA3.continuousOn
    ((isClosed_singleton.preimage (hβ.continuous.comp continuous_im)).inter
      (isClosed_Icc.preimage continuous_re)) (fun z hz => ⟨hβJ' hz.1, ?_, ?_⟩)
    (fun z hz => ⟨hβJ hz.1, ?_, ?_⟩) (subset_univ _) (fun f hf => ?_)
    (fun p hp h0 => ?_) (fun t => ?_)
    fun z hz => hZ' z (hβJ hz.1) hz.2).mono (by positivity) (mul_comm K₁ C).le (by positivity) ?_ ?_
  · linarith [hz.2.1, hb.le]
  · linarith [hz.2.2, hb'.le]
  · linarith [hz.2.1]
  · linarith [hz.2.2]
  · rw [mem_singleton_iff.1 hf]
    exact ⟨contDiff_const, .zero, by simp [tsupport]⟩
  · obtain ⟨z, h1, h2, h3⟩ := hZ p hp h0
    exact ⟨z, ⟨h1, h2⟩, h3⟩
  · refine ⟨|x₀| + |ℓ - x₃| + (2 * t + 1), fun z hz hzt => (norm_le_abs_re_add_abs_im z).trans
      (add_le_add ?_ ((hFt z (hβJ (hβJ' hz.1))).trans (by linarith)))⟩
    exact abs_le.2 ⟨by linarith [neg_abs_le x₀, abs_nonneg (ℓ - x₃), hz.2.1],
      by linarith [le_abs_self (ℓ - x₃), abs_nonneg x₀, hz.2.2]⟩
  · nlinarith [mul_nonneg (mul_nonneg hC hε.le) (mul_nonneg hK₀ (sub_nonneg.2 hK₁))]
  · rintro s ⟨hs, -, f, rfl, hs0, -⟩
    exact ⟨hs, fun t y h0 => hs0 t y h0 (by simp [tsupport])⟩

end SeibergWitten.VortexSurface
