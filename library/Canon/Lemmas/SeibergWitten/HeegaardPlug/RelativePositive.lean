/-
Positive one-forms that vanish on the surface of a moving curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LargerBarrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeNeckOuter
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeOuter

/-!
# Positive one-forms in the strips

The one-form that vanishes on the surface of a moving curve is positive on the complex lines of the
strips behind the pages: near the curve and far from it, before the neck and in it.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_isPositiveForm`
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w δ σ κ ℓ : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S}
  {ν : ℂ × ℝ → ℂ} (hν : IsSqueeze w δ P ν)
  (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
  (hw : 0 < w) (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ)

include hν hP hw hδ hσ hκ hℓ

/-- **The one-form is positive** in the strips. -/
theorem IsSqueeze.exists_isPositiveForm : ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ B₀ : ℝ,
    ∀ B ≥ B₀, ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∃ C₀ > 0, ∃ C₁ ℓ₁ : ℝ, 0 < ℓ₁ ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ D f,
      IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
        let h := neckHeight H.stretch μ D
        let E := edgeGuide w σ μ d D ν h f
        ∀ p s t z, t ∈ Ioo (-ℓ₁) (D - μ) → |z.im| ≤ η * collarHeight μ h t →
          IsSteepAt C₀ C₁ η μ E.turn h p t →
            let A := E.edgeRelativeForm B η μ d D h p
            ∃ m, deriv p t * (z.im - (A (s, z, t)).1.1) ^ 2 / 32 ≤ m ∧
              ((∀ k : ℤ, z ≠ E.curve (s, t) + k * w) → 0 < m) ∧
              IsPositiveForm σ m (E.turn (z, t)) (E.field η μ h (s, z, t)) A (s, z, t) := by
  obtain ⟨d₁, h₁⟩ := hν.exists_isPositiveForm_near hP hw hδ hσ hκ hℓ C 1
  obtain ⟨d₂, h₂⟩ := hν.exists_isPositiveForm_near_neck hw hδ hσ hκ hℓ C 1
  obtain ⟨d₃, h₃⟩ := hν.exists_isPositiveForm_far hP hw hδ hσ hκ hℓ C
  obtain ⟨d₄, h₄⟩ := hν.exists_isPositiveForm_far_neck hP hw hδ hσ hκ hℓ C 1
  refine ⟨max (max d₁ d₂) (max d₃ d₄), fun d hd H => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hd
  obtain ⟨B₁, h₁⟩ := h₁ d hd.1.1 H
  obtain ⟨B₂, h₂⟩ := h₂ d hd.1.2 H
  refine ⟨max B₁ B₂, fun B hB => ?_⟩
  obtain ⟨η₁, hη₁, h₁⟩ := h₁ B ((le_max_left _ _).trans hB)
  obtain ⟨η₂, hη₂, h₂⟩ := h₂ B ((le_max_right _ _).trans hB)
  obtain ⟨η₃, hη₃, h₃⟩ := h₃ d hd.2.1 H B
  obtain ⟨η₄, hη₄, h₄⟩ := h₄ d hd.2.2 H B
  refine ⟨min (min η₁ η₂) (min η₃ η₄), lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄), fun η hη => ?_⟩
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨C₁, l₁, hl₁, h₁⟩ := h₁ η ⟨hη0, hη.1.1⟩
  obtain ⟨C₂, l₂, hl₂, h₂⟩ := h₂ η ⟨hη0, hη.1.2⟩
  obtain ⟨C₀, hC₀, C₃, l₃, hl₃, h₃⟩ := h₃ η ⟨hη0, hη.2.1⟩
  obtain ⟨C₄, l₄, hl₄, h₄⟩ := h₄ η ⟨hη0, hη.2.2⟩
  refine ⟨min 1 C₀, lt_min one_pos hC₀, max (max C₁ C₂) (max C₃ C₄), min l₁ l₃, lt_min hl₁ hl₃, ?_⟩
  filter_upwards [h₁, h₂, h₃, h₄] with μ h₁ h₂ h₃ h₄ D f hf hH h E p s t z ht hz hp
  have hp' {c : ℝ} (hc : c ≤ max (max C₁ C₂) (max C₃ C₄)) := hp.mono (min_le_left _ _) hc
  rcases le_or_gt t (D - μ * d) with htd | htd <;>
    rcases lt_or_ge |z.im| (η * collarHeight μ (neckHeight H.stretch μ D) t / 2) with hzt | hzt
  · exact h₁ D f hf hH p s t z ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1, htd⟩ hzt
      (hp' (by simp))
  · obtain ⟨m, hm, h5, h6⟩ := h₃ D f hf hH p s t z
      ⟨(neg_le_neg (min_le_right _ _)).trans_lt ht.1, htd⟩ ⟨hzt, hz⟩
        (hp.mono (min_le_right _ _) (by simp))
    exact ⟨m, h5, fun _ => hm, h6⟩
  · exact h₂ D f hf hH p s t z ⟨htd, ht.2⟩ hzt (hp' (by simp))
  · obtain ⟨m, hm, h5, h6⟩ := h₄ D f hf hH p s t z ⟨htd, ht.2⟩ ⟨hzt, hz⟩ (hp' (by simp))
    exact ⟨m, h5, fun _ => hm, h6⟩

end SeibergWitten.HeegaardPlug
