import Canon.BraidedDualizability.TensDuality.Proofs.Assembly
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.TensorDuality.Existence
import Canon.PrTensor.MultiplicationOpposite

/-!
# Multiplication opposites and duals of tensor categories

Two ways to keep a tensor category `C` as data are compared: a `PrTensor.TensCat k`, and the
`Canon.TensorCat` that `Canon.Bridge.PrTensorCells.tens` makes of it. The tensor product of `C` can
be reversed on either side, and both sides have a notion of a dual of `C`.

## Main definitions

* `toMop`: the functor from the multiplication opposite of `C` to the opposite formed among the
  `Canon.TensorCat`s.

## Main results

* `exists_monoidal_equivalence`: that functor is a `k`-linear monoidal equivalence, and it moves no
  object of `C`.
* `hasDual_iff`: `C` has a dual in the one sense if and only if it has one in the other.
-/

universe u

open CategoryTheory MonoidalOpposite Canon.Bridge.PrTensorCells

namespace Published3.Links.MultiplicationOpposite

variable {k : Type u} [Field k] (C : PrTensor.TensCat k)

/-- The functor between the two categories with the reversed tensor product. -/
def toMop : C.mulOpposite.carrier ⥤ (tens C).mop.carrier := mopFunctor C.carrier

instance : (toMop C).Monoidal := PrTensorLemmas.mopFunctorMonoidal C.carrier

instance : (toMop C).IsEquivalence := inferInstanceAs (mopEquiv C.carrier).functor.IsEquivalence

instance : (toMop C).Additive := ⟨rfl⟩

instance : (toMop C).Linear k := ⟨fun _ _ => rfl⟩

/-- The two multiplication opposites of a tensor category are equivalent as `k`-linear monoidal
categories, by a functor that moves no object. -/
theorem exists_monoidal_equivalence :
    ∃ F : C.mulOpposite.carrier ⥤ (tens C).mop.carrier, Nonempty F.Monoidal ∧ F.IsEquivalence ∧
      F.Additive ∧ F.Linear k ∧ ∀ X : C.carrier, F.obj X = .mop X :=
  ⟨toMop C, ⟨inferInstance⟩, inferInstance, inferInstance, inferInstance, fun _ => rfl⟩

/-- A tensor category has a dual among the `Canon.TensorCat`s if and only if it has one among the
`PrTensor.TensCat`s; both always hold. -/
theorem hasDual_iff : (tens C).HasDual ↔
    ∃ D, Nonempty (BraidedDualizability.TensDuality C D) :=
  iff_of_true (tens C).hasDual
    ⟨_, BraidedDualizability.TensDual.nonempty_tensDuality_mulOpposite C⟩

end Published3.Links.MultiplicationOpposite
