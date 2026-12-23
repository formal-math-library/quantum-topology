/-
The internal Hom of a module category over a semisimple category is right exact and linear in
each variable.
-/
import Canon.Lemmas.TensorCat.Dual.HomPairing
import Canon.Lemmas.TensorCat.Finite.Opposite
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.TensorCat.LinearFunctor

/-!
# Exactness of the internal Hom pairing

Let a linear monoidal category `A` act bilinearly on a linear category `M`, with a choice `ih`
of internal Homs. The functor of two variables `TensorCat.Ostrik.ihomFunctor ih : M ⥤ Mᵒᵖ ⥤ A`,
`(m, m₁) ↦ Hom(m₁, m)`, is additive and linear in each variable. In general it is left exact in
each variable; when `M` is locally finite and semisimple, every additive functor out of `M` or
out of its opposite is exact, so the internal Hom is right exact linear in each variable
(`TensorCat.Ostrik.isRightExactBilinear_ihomFunctor`). The opposite category carries the linear
structure `TensorCat.opLinear`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open scoped MonoidalLeftAction

namespace TensorCat.Ostrik

attribute [local instance] opLinear

variable {k : Type w} [Field k] {A M : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [ActionLinear k A M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)

include k in
/-- The internal Hom is additive in its first variable. -/
theorem ihomFunctor_obj_additive (m : M) : ((ihomFunctor ih).obj m).Additive :=
  ⟨fun {_ _ f g} => ihomPre_add (k := k) ih f.unop g.unop m⟩

/-- The internal Hom is linear in its first variable. -/
theorem ihomFunctor_obj_linear (m : M) [((ihomFunctor ih).obj m).Additive] :
    ((ihomFunctor ih).obj m).Linear k :=
  ⟨fun {_ _} f r => ihomPre_smul ih r f.unop m⟩

include k in
/-- The internal Hom is additive in its second variable. -/
theorem ihomFunctor_flip_obj_additive (n : Mᵒᵖ) : ((ihomFunctor ih).flip.obj n).Additive :=
  ⟨fun {_ _ f g} => (ihom_additive (k := k) (ih n.unop)).map_add (f := f) (g := g)⟩

/-- The internal Hom is linear in its second variable. -/
theorem ihomFunctor_flip_obj_linear (n : Mᵒᵖ) [((ihomFunctor ih).flip.obj n).Additive] :
    ((ihomFunctor ih).flip.obj n).Linear k :=
  haveI := ihom_additive (k := k) (ih n.unop)
  ⟨fun {_ _} f r => (ihom_linear (k := k) (ih n.unop)).map_smul f r⟩

/-- Over a semisimple category `M`, the internal Hom `(m, m₁) ↦ Hom(m₁, m)` is right exact
and linear in each variable: every additive functor out of a semisimple category is exact. -/
theorem isRightExactBilinear_ihomFunctor [IsLocallyFinite k M] [IsSemisimple M]
    (hA : ∃ a : Abelian A, a.toPreadditive = ‹Preadditive A›) :
    IsRightExactBilinear k (ihomFunctor ih) := by
  obtain ⟨a, ha⟩ := hA
  subst ha
  refine ⟨fun m => ?_, fun n => ?_⟩
  · have := ihomFunctor_obj_additive (k := k) ih m
    refine ⟨inferInstance, ihomFunctor_obj_linear ih m, ?_⟩
    have : PreservesFiniteLimits ((ihomFunctor ih).obj m).rightOp :=
      preservesFiniteLimits_of_isSemisimple k _
    exact preservesFiniteColimits_leftOp ((ihomFunctor ih).obj m).rightOp
  · have := ihomFunctor_flip_obj_additive (k := k) ih n
    exact ⟨inferInstance, ihomFunctor_flip_obj_linear ih n,
      preservesFiniteColimits_of_isSemisimple k _⟩

end TensorCat.Ostrik
