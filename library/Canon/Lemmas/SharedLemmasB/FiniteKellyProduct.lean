/-
A Deligne tensor product of finite abelian categories is a Deligne–Kelly tensor product.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.RelativeDeligneKellyGenerated
import Canon.Lemmas.HigherFusion.GappedBoundary.VectBalancedKelly
import Canon.Lemmas.TensorCat.Dual.VectAction
import Canon.Lemmas.TensorCat.Dual.VectTensoring
import Canon.Lemmas.TensorCat.IdentityBimoduleVect

/-!
# Deligne products of finite abelian categories among finitely cocomplete targets

A Deligne tensor product is universal among abelian targets, a Deligne–Kelly tensor product among
all linear categories with finite colimits.  For finite abelian categories, over any field and
semisimple or not, the first is the second.  Vector spaces act on a finite abelian category in
essentially one way, and over vector spaces the relative products are the absolute ones, so the
statement follows from the one for relative products over a finite rigid monoidal category.

* `SharedLemmasB.FiniteKellyProduct.isDeligneKellyProduct`
-/

namespace SharedLemmasB.FiniteKellyProduct

open CategoryTheory MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
  {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]

/-- **A Deligne tensor product of finite abelian categories is a Deligne–Kelly tensor product**:
a functor of two variables on finite abelian categories that is universal among the right exact
bilinear functors into abelian categories is universal among those into all linear categories with
finite colimits. -/
theorem isDeligneKellyProduct {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) :
    IsDeligneKellyProduct k T := by
  obtain ⟨U, hU, ⟨u⟩⟩ := IsFiniteAbelian.exists_vectTensoring k M
  obtain ⟨V, hV, ⟨v⟩⟩ := IsFiniteAbelian.exists_vectTensoring k N
  let _ : MonoidalRightAction (FGModuleCat.{w} k) M :=
    vectRightActionOfTensoring hU u.app fun f => u.hom.naturality f
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) N :=
    vectLeftActionOfTensoring hV v.app fun f => v.hom.naturality f
  have hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M) :=
    hU.flip
  have hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N) :=
    hV.flip
  have : IsFiniteAbelian k (FGModuleCat.{w} k) := (FinTensorCat.vect k).isFiniteAbelian
  exact HigherFusion.isDeligneKellyProduct_of_vect hM hN
    (HigherFusion.isRelativeDeligneKellyProduct_of_finite fgModuleCat_nonempty_rigidCategory hM hN
      (IsDeligneTensorProduct.isRelativeDeligneProduct_vect hM
        (B := FiniteModules.vectBalancedFunctor hM hN hT.isRightExactBilinear) hT))

end SharedLemmasB.FiniteKellyProduct
