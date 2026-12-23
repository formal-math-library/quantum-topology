import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralTranslates

/-!
# The diagonal of a classifying stack

## Main results

* `MainEquivalence.isInducedClassifyingMap_diagonal`: it is induced by the diagonal of the group.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack SatakeTheory SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {B : Prestack k}

/-- **The diagonal** of a classifying stack is induced by the diagonal of the group. -/
theorem isInducedClassifyingMap_diagonal (η : classifyingPoints k H ⟶ B.obj) :
    IsInducedClassifyingMap (Bialgebra.mulBialgHom k H) η (productClassifyingMap η η)
      (prod.lift (𝟙 B) (𝟙 B)) := by
  have h {i : H →ₐc[k] TensorProduct k H H}
      (hi : (Bialgebra.mulBialgHom k H).comp i = BialgHom.id k H) :
      IsInducedClassifyingMap ((Bialgebra.mulBialgHom k H).comp i) η η (𝟙 B) :=
    hi ▸ isInducedClassifyingMap_id η
  exact isInducedClassifyingMap_lift (h (BialgHom.ext mul_one)) (h (BialgHom.ext one_mul))

end MainEquivalence

end
