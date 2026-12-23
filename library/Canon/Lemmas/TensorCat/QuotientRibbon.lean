/-
Twists and ribbon structures of the quotient of a braided category by a tensor ideal.
-/
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.Ribbon

/-!
# Twists and ribbon structures of the quotient by a tensor ideal

Let `I` be a tensor ideal of a braided linear monoidal category `C` and `θ` an automorphism of
the identity functor of `C`.  The automorphism `TensorIdeal.Quotient.natIsoId I θ` that `θ`
induces on the quotient `I.Quotient` is a twist when `θ` is one (`TensorCat.IsTwist.quotient`),
and a ribbon structure when `θ` is one (`TensorCat.IsRibbon.quotient`): both laws are equations
between morphisms of `C`, and the quotient functor carries the braiding, the tensor product of
morphisms and the dual of a morphism to those of the quotient.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A twist of a braided linear monoidal category induces a twist of its quotient by a tensor
ideal. -/
theorem IsTwist.quotient (h : IsTwist θ) (I : TensorIdeal k C) :
    IsTwist (TensorIdeal.Quotient.natIsoId I θ) := by
  rintro ⟨X⟩ ⟨Y⟩
  have h1 := congrArg I.quotientFunctor.map (h X Y)
  rw [Functor.map_comp, Functor.map_comp, TensorIdeal.quotientFunctor_map_tensorHom] at h1
  exact h1

/-- A ribbon structure of a braided linear monoidal category with duals induces a ribbon
structure of its quotient by a tensor ideal, for the duals of the quotient that are the classes
of the duals of the category. -/
theorem IsRibbon.quotient [RightRigidCategory C] (h : IsRibbon θ) (I : TensorIdeal k C) :
    IsRibbon (TensorIdeal.Quotient.natIsoId I θ) := by
  refine ⟨h.1.quotient I, ?_⟩
  rintro ⟨X⟩
  have h1 := congrArg I.quotientFunctor.map (h.2 X)
  rw [TensorIdeal.quotientFunctor_map_rightAdjointMate] at h1
  exact h1

end TensorCat
