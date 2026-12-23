/-
Objects of semisimple categories are projective.
-/
import Canon.Lemmas.Semisimple.Projective
import Canon.TensorCat.Basic

/-!
# Objects of semisimple categories are projective
-/

universe w v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section Semisimple

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [Linear k D] [IsLocallyFinite k D] (F : C ⥤ D) [F.Additive]

include k in
/-- Every object of a semisimple locally finite category is projective. -/
theorem projective_of_isSemisimple_of_isLocallyFinite (X : C) : Projective X := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact CategoryTheory.Semisimple.projective_of_isSemisimple
    (fun X => IsSemisimple.isSemisimpleObject X) X

end Semisimple

end TensorCat
