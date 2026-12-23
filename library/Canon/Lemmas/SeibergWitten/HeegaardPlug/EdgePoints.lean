/-
The points of the surfaces of discs where an edge function is not one.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeFunction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedLines

/-!
# Edge functions on the surfaces of discs

An edge function is one on the lines behind the pages of a plug, and on the axes of the handles far
from the zeros. So it is one on the surface of a disc, except for the pages and for a part of the
axes.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsEdgeFunction.page_or_axis`
-/

open Manifold Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- **The points of the surface** where an edge function is not one are in the open pages, or on the
axes near the zeros. -/
theorem AlignedField.IsEdgeFunction.page_or_axis {x r₁ r₂ : ℝ} {θ : M → ℝ}
    (h : N.IsEdgeFunction x r₁ r₂ θ) {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
    {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ)
    (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hε : 0 < ε) (hB : H.radius 0 < B) {p : ℝ × M}
    (hp : p ∈ N.surface q ξ) (hθ : θ p.2 ≠ 1) :
    (∃ y ∈ F.page.source, y.2 ∈ Ioo (1 + ε) (2 - ε) ∧ F.page y = p.2) ∨
      ∃ j, ∃ r ∈ Ico 0 r₂, N.handle j (spacePoint (r, 0)) = p.2 := by
  have hline (j : Fin g ⊕ Fin g) (s t : ℝ) (ht : t ∈ Ico 0 (N.delay j)) :
      θ (N.line j (ξ j (s, t), t)) = 1 := h.line_eq (hG.curve_mem j hμ s ht).2 ht.1
  obtain (⟨ζ, hζ, s, hs, h0, rfl⟩ | ⟨j, t, ht, h1⟩) | ⟨j, r, hr, h1⟩ := hp
  · by_cases h5 : ζ.re = ε ∨ ζ.re = 1 - ε
    · obtain ⟨i, h6⟩ := hG.exists_line_eq_edge hμ hℓ hd hs h5
      exact (hθ (h6 ▸ hline i _ 0 ⟨le_rfl, N.delay_pos hμ hd i⟩)).elim
    · rw [not_or] at h5
      exact .inl ⟨(s, 2 - ζ.re), PlugField.mem_page_source_of_mem_Ioo h0
        ⟨by linarith [hζ.2], by linarith [hζ.1]⟩, ⟨by linarith [lt_of_le_of_ne hζ.2 h5.2],
          by linarith [lt_of_le_of_ne hζ.1 (Ne.symm h5.1)]⟩, rfl⟩
  · exact (hθ (h1 ▸ hline j p.1 t ht)).elim
  · exact .inr ⟨j, r, ⟨hr.1, not_le.1 fun h2 => hθ (h1 ▸ h.axis_eq ⟨h2, hr.2.trans_lt hB⟩)⟩, h1⟩

end SeibergWitten.HeegaardPlug
