/-
The determinant of the words of a Heegaard splitting.
-/
import Canon.Lemmas.Walker.Assembly.HasWords
import Canon.Lemmas.Walker.Assembly.Words
import Canon.Lemmas.Walker.Proofs.Marking.Exists

/-!
# The determinant of the words of a Heegaard splitting

## Main result

* `ComparisonTheorems.Walker.HasWords.det_eq`: it is the order of the first homology group.
-/

open Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M} {o : Manifold.Orientation (𝓡 3) M}

/-- The determinant of the words of a Heegaard splitting is the order of the first homology
group. -/
theorem HasWords.det_eq (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) {W : WordPair g}
    (h : HasWords o H₁ H₂ W.u W.v) : W.det = Manifold3.firstHomologyOrder M := by
  obtain ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, hm, hu, hv⟩ := h
  rw [← det_homologyMatrix_of_isMarking hs hm, WordPair.det]
  congr 1
  ext q s
  simp only [homologyMatrix, Matrix.of_apply, FreeGroup.lift_apply_of, ← hu, ← hv]
  rfl

end ComparisonTheorems.Walker
