import Canon.Other.Proofs.Lemmas.Category.Unitary.Hilbert
import Canon.Published3.TensorCat.Hilb

/-!
# The adjoint as the dagger of finite-dimensional Hilbert spaces

The proofs have a category of finite-dimensional Hilbert spaces, whose morphisms are those of the
underlying modules, with a unitary structure.  It is equivalent to the official category
`Published3.Hilb` as a complex linear braided monoidal category, and the dagger of the unitary
structure is the official one, `Published3.Hilb.adjoint`.

## Main definitions

* `hilbertEquivalence`: the equivalence of the two categories.

## Main results

* `adjoint_dagger_map`: the equivalence carries the dagger of the proofs to the official one.
-/

open CategoryTheory MonoidalCategory Canon.Witness
open scoped TensorProduct

noncomputable section

namespace Published3.Links.HilbertAdjoint

/-- The two categories of finite-dimensional Hilbert spaces are equivalent: the Hilbert spaces and
the linear maps between them stay the same. -/
def hilbertEquivalence : HilbertSpace.Hilb ≌ Hilb where
  functor :=
    { obj H := ⟨H.carrier⟩
      map f := HilbertSpace.lin f }
  inverse :=
    { obj X := ⟨X.space⟩
      map f := HilbertSpace.ofLin f }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance : hilbertEquivalence.functor.Additive where

instance : hilbertEquivalence.functor.Linear ℂ where

/-- The equivalence respects the tensor products. -/
instance : hilbertEquivalence.functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      associativity := fun _ _ _ => TensorProduct.ext_threefold fun _ _ _ => rfl
      left_unitality := fun _ => TensorProduct.ext' fun _ _ => rfl
      right_unitality := fun _ => TensorProduct.ext' fun _ _ => rfl }

/-- The equivalence respects the braidings. -/
instance : hilbertEquivalence.functor.Braided where
  braided _ _ := TensorProduct.ext' fun _ _ => rfl

/-- The equivalence carries the dagger of the unitary structure of the proofs to the official
dagger. -/
theorem adjoint_dagger_map {H K : HilbertSpace.Hilb} (f : H ⟶ K) :
    Hilb.adjoint.dagger (hilbertEquivalence.functor.map f) =
      hilbertEquivalence.functor.map (HilbertSpace.unitaryStructure.dagger f) :=
  rfl

end Published3.Links.HilbertAdjoint

end
