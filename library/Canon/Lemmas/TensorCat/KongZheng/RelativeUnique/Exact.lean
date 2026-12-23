/-
Exactness of the tensor product on a category equivalent to a semisimple one.
-/
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.TensorCat.LinearMonoidalCat
import Canon.TensorCat.RelativeDeligne

/-!
# Exactness of the tensor product

* `TensorCat.isRightExactLinear_of_equivalence_isSemisimple`: an additive linear functor out of
  a category that is equivalent to a locally finite semisimple one, into an abelian category,
  is right exact linear.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  {S : Type u} [Category.{v} S] [Preadditive S] [Linear k S] [IsLocallyFinite k S]
  [IsSemisimple S] {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- An additive linear functor to an abelian category out of a category with an additive
equivalence to a locally finite semisimple category is right exact linear. -/
theorem isRightExactLinear_of_equivalence_isSemisimple (e : A ≌ S) [e.functor.Additive]
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) (F : A ⥤ L) [F.Additive]
    [F.Linear k] : IsRightExactLinear k F := by
  obtain ⟨a, ha⟩ := hL
  subst ha
  have : e.inverse.Additive := e.inverse_additive
  have : PreservesFiniteColimits (e.inverse ⋙ F) := preservesFiniteColimits_of_isSemisimple k _
  have : PreservesFiniteColimits e.functor :=
    PreservesFiniteColimits.mk fun J _ _ => inferInstance
  have := comp_preservesFiniteColimits e.functor (e.inverse ⋙ F)
  exact ⟨inferInstance, inferInstance, preservesFiniteColimits_of_natIso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm F ≪≫
      F.leftUnitor : e.functor ⋙ e.inverse ⋙ F ≅ F)⟩

end TensorCat
