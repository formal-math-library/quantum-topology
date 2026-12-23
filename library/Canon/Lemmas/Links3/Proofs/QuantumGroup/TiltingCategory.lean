import Canon.Bridge.Proofs.QuantumGroup.TiltingEquivalence
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootDatum

/-!
# The category of tilting modules

`Canon.LusztigSpecialisation.tiltingModules` is a property of finite-dimensional modules of
Lusztig's quantum group at a value of the parameter; the official `Tilting.isTilting` is a property
of the finite-dimensional representations of the restricted quantum group. The two algebras are
isomorphic, a representation of the one is a module of the other on the same space, and the two
properties correspond. So the two categories of tilting modules are equivalent.

## Main results

* `Published3.Links.TiltingCategory.tiltingModules_otherFunctor_iff`
* `Published3.Links.TiltingCategory.isEquivalence_tilting`
-/

universe u

open CategoryTheory QuantumGroup Canon.LusztigSpecialisation

namespace Published3.Links.TiltingCategory

variable {I : Type} {k : Type u} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)

/-- A representation of the restricted quantum group, read as a module of Lusztig's quantum group
on the same space, is a tilting module if and only if it is one officially. -/
theorem tiltingModules_otherFunctor_iff (D : Canon.CartanDatum I)
    (M : Hopf.FDRep k
      (RestrictedUq (QuantumGroup.RootDatum.rootLattice (RootDatum.cartanDatum D)) k ζ)) :
    tiltingModules D ζ ((RestrictedUq.otherFunctor (RootDatum.cartanDatum D) ζ).obj M) ↔
      Tilting.isTilting (RootDatum.cartanDatum D) ζ M :=
  (Tilting.isTilting_iff_otherFunctor (RootDatum.cartanDatum D) ζ M).symm

/-- Reading representations as modules is an equivalence of the official category of tilting modules
with the category of the tilting modules of Lusztig's quantum group. -/
theorem isEquivalence_tilting (C : CartanDatum I) :
    (TensorCat.restrictSubcategory (P := Tilting.isTilting C ζ) (Q := tiltingModules C.toOther ζ)
      (RestrictedUq.otherFunctor C ζ) (Tilting.isTilting_iff_otherFunctor C ζ)).IsEquivalence :=
  TensorCat.isEquivalence_restrictSubcategory _ _ (Tilting.exists_otherFunctor_obj_iso C ζ)

end Published3.Links.TiltingCategory
