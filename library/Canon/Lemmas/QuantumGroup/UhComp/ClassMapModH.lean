/-
The images of the R-matrices of the components under the class maps, modulo `h`.
-/
import Canon.Lemmas.QuantumGroup.UhComp.ClassMap
import Canon.Lemmas.QuantumGroup.UhCentralGroupLike

/-!
# The class maps on the R-matrices, modulo `h`

The element `D Θ⁻¹` of the completed tensor square of `QuantumGroup.UhB` is `1` modulo `h`
along every word, and the completed tensor square of a class map is a map of algebras over
`k⟦X⟧`; so the image of `D Θ⁻¹` in the completed tensor square of
`QuantumGroup.UhComp.ofSeries` is `1` modulo `h`.

* `QuantumGroup.UhComp.ofSeries.exists_completedTensorMap_classMap_rMatrixOp_eq`: the image of
  the element `D Θ⁻¹` of the algebra of a component is `1 + h • Y` for some `Y`.
-/

namespace QuantumGroup

namespace UhComp.ofSeries

open PowerSeries

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : C.Component → k⟦X⟧)

/-- The image, under the completed tensor square of the class map of a component `κ`, of the
element `D Θ⁻¹` of `UhB k C (t κ)` along a word is `1` modulo `h`. -/
theorem exists_completedTensorMap_classMap_rMatrixOp_eq (κ : C.Component) (hC : C.IsFiniteType)
    (w : List I) :
    ∃ Y : Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t),
      Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (UhB.rMatrixOp k C (t κ) hC w) = 1 + (X : k⟦X⟧) • Y := by
  obtain ⟨Z, hZ⟩ := UhB.exists_rMatrixOp_eq_one_add_X_smul k C (t κ) hC w
  exact ⟨Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ) Z, by
    rw [hZ, map_add, map_one, map_smul]⟩

end UhComp.ofSeries

end QuantumGroup
