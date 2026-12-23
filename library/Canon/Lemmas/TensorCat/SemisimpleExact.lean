/-
Exactness of functors and module categories in the semisimple case.
-/
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.VecGForgetAction

/-!
# Semisimple categories: exactness for free

* `TensorCat.preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite`,
  `TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite`: additive functors out
  of a semisimple locally finite category are exact;
* `TensorCat.isExactModuleCategory_of_isSemisimple`: a semisimple locally finite category
  with a bilinear action of a semisimple locally finite monoidal category is an exact module
  category.
-/

universe w v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

section Semisimple

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [Linear k D] [IsLocallyFinite k D] (F : C ⥤ D) [F.Additive]

include k in
/-- An additive functor from a semisimple locally finite category to a locally finite category
preserves finite limits. -/
theorem preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite : PreservesFiniteLimits F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  subst ha
  exact preservesFiniteLimits_of_isSemisimple k F

include k in
/-- An additive functor from a semisimple locally finite category to a locally finite category
preserves finite colimits. -/
theorem preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite :
    PreservesFiniteColimits F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  subst ha
  exact preservesFiniteColimits_of_isSemisimple k F

include k in
/-- Every object of a semisimple locally finite category is projective. -/
theorem projective_of_isSemisimple_of_isLocallyFinite (X : C) : Projective X := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact CategoryTheory.Semisimple.projective_of_isSemisimple
    (fun X => IsSemisimple.isSemisimpleObject X) X

end Semisimple

section Exact

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsLocallyFinite k C] [IsSemisimple C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] [IsLocallyFinite k M] [IsSemisimple M]

/-- A semisimple locally finite category with a bilinear action of a semisimple locally finite
monoidal category is an exact module category. -/
theorem isExactModuleCategory_of_isSemisimple : IsExactModuleCategory k C M where
  preservesFiniteLimits_actionRight m := by
    have : (actionRight C m).Additive := ⟨fun {_ _ f g} => by
      change (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m
      exact ActionLinear.add_actionHomLeft (k := k) f g m⟩
    exact preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite k _
  preservesFiniteColimits_actionRight m := by
    have : (actionRight C m).Additive := ⟨fun {_ _ f g} => by
      change (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m
      exact ActionLinear.add_actionHomLeft (k := k) f g m⟩
    exact preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  projective_actionObj P m _ := projective_of_isSemisimple_of_isLocallyFinite k _

end Exact

end TensorCat
