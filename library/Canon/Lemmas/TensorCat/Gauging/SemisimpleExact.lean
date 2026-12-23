/-
Additive functors out of semisimple locally finite categories are exact.
-/
import Canon.Lemmas.TensorCat.VecGForgetAction

/-!
# Exactness out of semisimple categories

* `TensorCat.Gauging.exact_of_isSemisimple`: an additive functor from a semisimple locally
  finite category to a locally finite category preserves finite limits and finite colimits.
-/

open CategoryTheory CategoryTheory.Limits

universe w v v' u u'

namespace TensorCat.Gauging

/-- An additive functor from a semisimple locally finite category to a locally finite category is
exact. -/
theorem exact_of_isSemisimple (k : Type w) [Field k] {A : Type u} [Category.{v} A]
    [Preadditive A] [Linear k A] [IsLocallyFinite k A] [IsSemisimple A] {B : Type u'}
    [Category.{v'} B] [Preadditive B] [Linear k B] [IsLocallyFinite k B] (F : A ⥤ B)
    [F.Additive] : PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := B)
  subst ha
  exact ⟨preservesFiniteLimits_of_isSemisimple k F,
    preservesFiniteColimits_of_isSemisimple k F⟩

end TensorCat.Gauging
