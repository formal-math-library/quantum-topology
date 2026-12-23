import Canon.Lemmas.MainEquivalence.HighestParts.DegreeTransformations

/-!
# Irreducible labels

The irreducible objects among the graded representations with bounded weights have one degree.

## Main definition

* `MainEquivalence.IsIrreducibleLabel`
-/

universe u

open CategoryTheory HopfAlgebra

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Irreducible labels of degree `d`**: irreducible representations in this degree. -/
def IsIrreducibleLabel (d : ℕ) (V : (levelRepresentations ψ).FullSubcategory) : Prop :=
  ∃ U : (ofDegreeProperty (boundedRepresentations ψ) d).FullSubcategory, Simple U.obj ∧
    Nonempty ((degreeInclusion _ d ⋙ ofBounded ψ).obj U ≅ V)

end MainEquivalence
