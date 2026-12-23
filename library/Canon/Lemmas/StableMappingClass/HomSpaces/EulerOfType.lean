import Canon.Lemmas.Surface.EulerType

/-!
# The Euler characteristic of a compact surface

A compact surface of type `(g, n, 0)` has Euler characteristic `2 - 2 g - n`.
-/

open Set Function Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The Euler characteristic of a compact surface** of type `(g, n, 0)` is `2 - 2 g - n`. -/
theorem eulerCharacteristic_eq_of_isOfType {g n : ℕ} (h : Surface.IsOfType S g n 0) :
    eulerCharacteristic S = 2 - 2 * g - n := by
  have hint : Surface.IsOfType ((𝓡∂ 2).interior S) g 0 n := h.interior (𝓡∂ 2) (by simp)
  obtain ⟨e, -, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 2) (F := S)
  rw [← eulerCharacteristic_eq_of_homotopyEquiv e, hint.eulerCharacteristic_eq_of_punctured]

end StableMappingClass.HomSpaces
