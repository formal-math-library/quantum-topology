/-
The relative tensor product of bimodule functors as one morphism of the homotopy category.
-/
import Canon.Lemmas.Links5.RelativeTensorConstraints
import Canon.Lemmas.TensorCat.InducedFunctorComp

/-!
# The relative tensor product of bimodule functors

Two bimodule functors induce a functor on the relative tensor products, which exists and is unique
up to isomorphism of bimodule functors.  So it is one morphism in the category of bimodule categories
and isomorphism classes of bimodule functors.

## Main results

* `PrTensor.BimodCatB.existsUnique_homMk_isInducedFunctor`
-/

namespace PrTensor.BimodCatB

open CategoryTheory StatementNotions

open StatementNotions.HomotopyOneCategory (homMk homMk_eq_iff)

universe u

variable {k : Type u} [Field k] {A B C : TensCat k} {M M' : BimodCatB A B} {N N' : BimodCatB B C}
  {Q Q' : BimodCatB A C}

/-- **The relative tensor product of two bimodule functors** exists and is unique: up to isomorphism
exactly one bimodule functor is induced by `F` and `G` on the relative tensor products. -/
theorem existsUnique_homMk_isInducedFunctor (c : Composite M N Q) (c' : Composite M' N' Q')
    (F : M ⟶ M') (G : N ⟶ N') :
    ∃! t : (⟨Q⟩ : HomotopyOneCategory (BimodCatB A C)) ⟶ ⟨Q'⟩,
      ∀ H : Q ⟶ Q', IsInducedFunctor c c' F G H ↔ homMk H = t := by
  obtain ⟨H₀, h₀⟩ := PrTensorLemmas.exists_bimodCatHom_isInducedFunctor c c' F G
  refine ⟨homMk H₀, fun H => Iff.trans ⟨fun h => ?_, fun ⟨η⟩ => ?_⟩
    homMk_eq_iff.symm, fun t ht => ((ht H₀).1 h₀).symm⟩
  · exact Published5Lemmas.nonempty_iso_of_isInducedFunctor_bimod h h₀
  · exact TensorCat.IsInducedFunctor.of_iso ⟨η.inv, η.hom, η.inv_hom_id, η.hom_inv_id⟩ h₀

end PrTensor.BimodCatB
