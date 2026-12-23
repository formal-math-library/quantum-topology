/-
The Euler characteristic of a compact surface of finite type.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.StableMappingClass.HomSpaces.EulerOfType
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.TypeCompact

/-!
# The Euler characteristic of a surface of finite type

A space of type `(g, n, 0)` is homeomorphic to a smooth surface with collared boundary.  So its
homology is of finite type and its Euler characteristic is `2 - 2 g - n`.

## Main results

* `Surface.IsOfType.eulerCharacteristic_eq_of_compact`: the Euler characteristic.
-/

open Set Function Topology Manifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {T : Type} [TopologicalSpace T] {g n : ℕ}

/-- The Euler characteristic of a space of type `(g, n, 0)` is `2 - 2 g - n`, and its homology
is of finite type. -/
theorem IsOfType.eulerCharacteristic_eq_of_compact (hT : IsOfType T g n 0) :
    (∃ N, IsHomologyFinite T N) ∧ eulerCharacteristic T = 2 - 2 * g - n := by
  obtain ⟨W, -, -, ⟨e⟩⟩ := hT.exists_bordism_tensorPow
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) W.carrier
  refine ⟨⟨N, hN.of_homeomorph e⟩, ?_⟩
  rw [← eulerCharacteristic_eq_of_homeomorph e]
  exact StableMappingClass.HomSpaces.eulerCharacteristic_eq_of_isOfType (hT.of_homeomorph e.symm)

end Surface
