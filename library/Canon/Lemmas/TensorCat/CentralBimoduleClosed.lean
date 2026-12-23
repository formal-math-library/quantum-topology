/-
Closed bimodules and functors out of a Deligne tensor product.
-/
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.CentralBimodule

/-!
# Closed bimodules and any given Deligne tensor product

If `T` is a Deligne tensor product of `A` and `B` and `G` is a right exact linear functor out of
it whose composite with `T` is the functor `φ` of a monoidal bimodule, then the bimodule is
closed exactly when `G` is an equivalence.

## Main results

* `TensorCat.CentralBimodule.isClosed_iff_isEquivalence`: the criterion.
-/

noncomputable section

namespace TensorCat

open CategoryTheory

universe w v u

variable {k : Type w} [Field k] {A : Type (max u v)} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] {_ : BraidedCategory A} {B : Type (max u v)} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] {_ : BraidedCategory B}

/-- **A bimodule is closed exactly when the functor `Ā ⊠ B ⥤ Z(P)` that it induces is an
equivalence**, whichever Deligne tensor product `T` is taken. -/
theorem CentralBimodule.isClosed_iff_isEquivalence (P : CentralBimodule.{w, v, u} k A B)
    {Q : Type (max u v)} [Category.{v} Q] [Preadditive Q] [Linear k Q] {T : A ⥤ B ⥤ Q}
    (hT : IsDeligneTensorProduct k T) (G : Q ⥤ DrinfeldCenter P.carrier)
    (hG : IsRightExactLinear k G)
    (e : T ⋙ (Functor.whiskeringRight B Q (DrinfeldCenter P.carrier)).obj G ≅
      Functor.curry.obj P.functor) :
    P.IsClosed ↔ G.IsEquivalence := by
  constructor
  · intro h
    exact IsDeligneTensorProduct.isEquivalence_of_postcomp hT G hG
      (IsDeligneTensorProduct.of_iso e.symm h)
  · intro _
    exact IsDeligneTensorProduct.of_iso e
      (IsDeligneTensorProduct.postcomp_of_isEquivalence hT G hG)

end TensorCat
