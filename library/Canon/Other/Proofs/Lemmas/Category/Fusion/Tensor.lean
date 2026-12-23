import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Lemmas.Category.Semisimple.FiniteLength

/-!
# Fusion categories are tensor categories
-/

open CategoryTheory MonoidalCategory

namespace Canon.IsFusionCategory

universe w v u

/-- The objects of a fusion category have finite length, so it is a tensor category. -/
theorem isTensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsFusionCategory k C] : IsTensorCategory k C :=
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  { toIsMultitensorCategory :=
      { toIsLocallyFinite :=
          { finiteDimensional_hom := IsMultifusionCategory.finiteDimensional_hom
            hasFiniteLength := fun X =>
              ⟨inferInstance, inferInstance⟩ } }
    finrank_end_unit := IsFusionCategory.finrank_end_unit }

/-- A fusion category is a multitensor category. -/
instance (priority := 100) isMultitensorCategory (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C] : IsMultitensorCategory k C :=
  (isTensorCategory k C).toIsMultitensorCategory

end Canon.IsFusionCategory
