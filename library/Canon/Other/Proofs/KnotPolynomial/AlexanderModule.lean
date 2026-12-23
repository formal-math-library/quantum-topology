import Canon.Other.Proofs.KnotPolynomial.ElementaryIdeal
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The Alexander module and Alexander polynomial of a group with a distinguished element
-/

noncomputable section

namespace Canon

variable {G : Type*} [Group G]

open scoped LaurentPolynomial

namespace AlexanderModule

/-- The abelianised commutator subgroup `G'/G''`, written additively. -/
abbrev Carrier (G : Type*) [Group G] : Type _ := Additive (Abelianization ↥(commutator G))

/-- Conjugation by a group element, acting additively on `G'/G''`. -/
def conjAction : G →* AddMonoid.End (Carrier G) where
  toFun g := MonoidHom.toAdditive (Abelianization.map (MulAut.conjNormal g).toMonoidHom)
  map_one' := by
    ext x
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    exact congrArg Abelianization.of (show MulAut.conjNormal 1 c = c by simp)
  map_mul' g h := by
    ext x
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    exact congrArg Abelianization.of
      (show MulAut.conjNormal (g * h) c = MulAut.conjNormal g (MulAut.conjNormal h c) by simp)

/-- `G'/G''` as a module over the Laurent polynomials: the variable acts as conjugation by
`t`. -/
abbrev laurentModule (t : G) :
    Module ℤ[T;T⁻¹] (Carrier G) :=
  Module.compHom (Carrier G)
    (AddMonoidAlgebra.lift ℤ (AddMonoid.End (Carrier G)) ℤ
      (conjAction.comp (zpowersHom G t))).toRingHom

end AlexanderModule

/-- The Alexander module of a group `G` with an element `t`: the abelianised commutator subgroup
`G'/G''`, on which the variable acts as conjugation by `t`. For a knot group and a meridian `t`
this is the first homology of the infinite cyclic cover.

-/
def AlexanderModule (t : G) : Type _ :=
  @ModuleCat.of ℤ[T;T⁻¹] _ (AlexanderModule.Carrier G) _
    (AlexanderModule.laurentModule t)

instance (t : G) : AddCommGroup (AlexanderModule t) :=
  inferInstanceAs (AddCommGroup (AlexanderModule.Carrier G))

/-- Laurent polynomials act on the Alexander module: the variable acts as conjugation by `t`. -/
instance AlexanderModule.instModuleLaurent (t : G) : Module ℤ[T;T⁻¹] (AlexanderModule t) :=
  AlexanderModule.laurentModule t

/-- An Alexander polynomial of a group with a distinguished element `t`: an order of its
Alexander module.

-/
def IsGroupAlexanderPolynomial (t : G) (p : ℤ[T;T⁻¹]) : Prop :=
  IsModuleOrder ℤ[T;T⁻¹] (AlexanderModule t) p

end Canon
