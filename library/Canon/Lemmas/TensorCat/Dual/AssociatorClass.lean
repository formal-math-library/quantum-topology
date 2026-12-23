/-
The associativity equivalence of the composition of bimodule categories is unique.
-/
import Canon.Lemmas.TensorCat.AssociatorBasic
import Canon.Lemmas.TensorCat.AssociatorUnique
import Canon.Lemmas.TensorCat.BimoduleFunctorIso
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence

/-!
# The associativity equivalences form one isomorphism class

The composites `(M ⊠ N) ⊠ K` and `M ⊠ (N ⊠ K)` of three finite bimodule categories are presented by
universal balanced functors.  There is an associativity equivalence between them, and a bimodule
functor is another one if and only if it is isomorphic to it.

## Main result

* `TensorCat.FinBimodCat.Composite.exists_isAssociator_iff`: the bimodule functors with the relation
  `TensorCat.FinBimodCat.Composite.IsAssociator` to four composites form one isomorphism class, that
  of an equivalence.
-/

universe u

open CategoryTheory

namespace TensorCat.FinBimodCat

variable {k : Type u} [Field k] {A B C D : FinTensorCat.{u, u, u + 1} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {K : FinBimodCat k C D} {P : FinBimodCat k A C} {Q : FinBimodCat k B D}
  {X Y : FinBimodCat k A D}

/-- **The associativity equivalence of the relative tensor product exists and is unique** up to
isomorphism: for all presentations of `X` as `(M ⊠ N) ⊠ K` and of `Y` as `M ⊠ (N ⊠ K)` there is an
equivalence `a : X ⟶ Y` such that `Composite.IsAssociator` holds exactly for the bimodule functors
isomorphic to `a`. -/
theorem Composite.exists_isAssociator_iff (cP : Composite M N P) (cX : Composite P K X)
    (cQ : Composite N K Q) (cY : Composite M Q Y) :
    ∃ a : X ⟶ Y, a.toFunctor.IsEquivalence ∧
      ∀ b : X ⟶ Y, Composite.IsAssociator cP cX cQ cY b ↔ Nonempty (a ≅ b) := by
  obtain ⟨a, a', ha, ⟨e⟩, ⟨e'⟩⟩ := Composite.exists_isAssociator cP cX cQ cY
  refine ⟨a, ?_, fun b => ⟨fun hb => ?_, fun ⟨e⟩ => TensorCat.IsAssociator.of_iso e ha⟩⟩
  · exact .mk' a'.toFunctor (toFunctorIso e).symm (toFunctorIso e')
  · exact TensorCat.IsAssociator.nonempty_iso cP.isRelativeDeligneProduct
      cX.isRelativeDeligneProduct Y.isFiniteAbelian.abelian P.rightAction_bilinear.1
      X.leftAction_bilinear.1 X.rightAction_bilinear.1 Y.leftAction_bilinear.1
      Y.rightAction_bilinear.1 ha hb

end TensorCat.FinBimodCat
