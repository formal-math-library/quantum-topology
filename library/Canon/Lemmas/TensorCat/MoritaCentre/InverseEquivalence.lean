import Canon.Lemmas.TensorCat.Functor
import Canon.TensorCat.DrinfeldCenter

/-!
# The inverse of a braided equivalence of centres

A braided equivalence `Z(C) ≌ Z(D)` for the linear structures of the library on the two centres
gives a braided functor `Z(D) ⥤ Z(C)` that is additive, linear and essentially surjective.

* `TensorCat.MoritaCentre.exists_inverse_braided`: the statement.
-/

open CategoryTheory MonoidalCategory

universe w v₁ u₁ v₂ u₂

namespace TensorCat.MoritaCentre

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]

/-- A braided equivalence of the centres gives a braided, additive, linear, essentially
surjective functor in the other direction. -/
theorem exists_inverse_braided
    (h : IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D)) :
    ∃ (P : DrinfeldCenter D ⥤ DrinfeldCenter C) (_ : P.Braided),
      P.Additive ∧ P.Linear k ∧ P.EssSurj := by
  obtain ⟨P, hB, hP, hE⟩ := h.symm
  exact ⟨P, hB, hP.additive, hP.linear, inferInstance⟩

end TensorCat.MoritaCentre
