import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.Faces
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.Quad

/-!
# Existence of flips

An edge between two different faces of an ideal triangulation can be flipped.

## Main results

* `Canon.IdealTriangulation.exists_isFlip`
-/

namespace Canon.IdealTriangulation

/-- **Every flippable edge has a flip.** -/
theorem exists_isFlip {S : MarkedSurface} (T : IdealTriangulation S) (i : Fin T.numEdges)
    (h : T.gluing.IsFlippable i) : ∃ T', IsFlip T T' i := by
  obtain ⟨f₁, f₂, hne, ⟨k₁, h₁⟩, k₂, h₂⟩ := h
  obtain ⟨Φ, hΦ⟩ := T.exists_isSmoothQuad hne (h₁.trans h₂.symm)
  obtain ⟨T', _, hT', -⟩ := hΦ.exists_isFlip hne (h₁.trans h₂.symm)
  exact ⟨T', (show T.side f₁ k₁ = i from h₁) ▸ hT'⟩

end Canon.IdealTriangulation
