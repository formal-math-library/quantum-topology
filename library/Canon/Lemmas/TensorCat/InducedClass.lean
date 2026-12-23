import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct

/-!
# The bimodule functor that two bimodule functors induce on composites

Composition of 2-morphisms along an object of the 3-category of finite tensor categories: two
bimodule functors induce one between the relative Deligne products, up to isomorphism.

## Main results

* `TensorCat.FinBimodCat.Composite.existsUnique_isInduced`
-/

open CategoryTheory

universe u

namespace TensorCat.FinBimodCat

variable {k : Type u} [Field k] {A B C : FinTensorCat.{u, u, u + 1} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- **Two bimodule functors induce one between composites**, and only one up to isomorphism. -/
theorem Composite.existsUnique_isInduced (c : Composite M N P) (c' : Composite M' N' P')
    (F : M ⟶ M') (G : N ⟶ N') : ∃! h : Quotient (isIsomorphicSetoid (P ⟶ P')),
      ∀ H : P ⟶ P', c.IsInduced c' F G H ↔ Quotient.mk _ H = h := by
  obtain ⟨H, h⟩ := c.isRelativeDeligneProduct.exists_isInducedFunctor P'.isFiniteAbelian.abelian
    c.isBimoduleBalanced c'.isBimoduleBalanced (fun a => P.leftAction_bilinear.1 a)
    (fun γ => P.rightAction_bilinear.1 γ) (fun a => P'.leftAction_bilinear.1 a)
    (fun γ => P'.rightAction_bilinear.1 γ) F G
  refine ⟨Quotient.mk _ H, fun H' => ⟨fun h' => Quotient.sound ?_, fun h' => ?_⟩, fun q hq => ?_⟩
  · exact Composite.IsInduced.iso_of_iso h' h (Iso.refl F) (Iso.refl G)
  · obtain ⟨e⟩ := Quotient.exact h'
    exact IsInducedFunctor.of_iso e.symm h
  · exact ((hq H).1 h).symm

end TensorCat.FinBimodCat
