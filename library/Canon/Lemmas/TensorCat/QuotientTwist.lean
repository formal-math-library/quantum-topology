/-
The twist of the quotient of a ribbon category by a tensor ideal.
-/
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.Ribbon

/-!
# The twist of a quotient

## Main results

* `CategoryTheory.TensorIdeal.Quotient.eq_natIsoId_iff`: the ribbon structure that a ribbon
  structure induces on the quotient by a tensor ideal.
-/

open TensorCat

namespace CategoryTheory.TensorIdeal.Quotient

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (I : TensorIdeal k C)
  [BraidedCategory C] [RightRigidCategory C]

/-- **The twist of a quotient.**  A ribbon structure `θ` of a category induces exactly one ribbon
structure of its quotient by a tensor ideal: the one whose component at the class of an object is
the class of the component of `θ`. -/
theorem eq_natIsoId_iff {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) {θ' : 𝟭 I.Quotient ≅ 𝟭 I.Quotient} :
    θ' = natIsoId I θ ↔ IsRibbon θ' ∧ ∀ X : C,
      θ'.hom.app (I.quotientFunctor.obj X) = I.quotientFunctor.map (θ.hom.app X) := by
  constructor
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun X => rfl⟩
    · rintro ⟨X⟩ ⟨Y⟩
      have h1 := congrArg I.quotientFunctor.map (h.1 X Y)
      rw [Functor.map_comp, Functor.map_comp, quotientFunctor_map_tensorHom] at h1
      exact h1
    · rintro ⟨X⟩
      have h1 := congrArg I.quotientFunctor.map (h.2 X)
      rw [quotientFunctor_map_rightAdjointMate] at h1
      exact h1
  · rintro ⟨-, h'⟩
    ext ⟨X⟩
    exact h' X

end CategoryTheory.TensorIdeal.Quotient
