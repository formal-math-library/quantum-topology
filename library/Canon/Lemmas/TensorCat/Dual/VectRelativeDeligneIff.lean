/-
Deligne tensor products of linear categories are relative Deligne tensor products over vector
spaces.
-/
import Canon.Lemmas.TensorCat.Dual.VectRelativeDeligne
import Canon.Lemmas.TensorCat.IdentityBimoduleVect

/-!
# The Deligne tensor product as a relative one

* `TensorCat.isDeligneTensorProduct_iff_exists_balancedFunctor`: a functor of two variables is a
  Deligne tensor product exactly when it underlies a relative Deligne tensor product over the
  finite-dimensional vector spaces.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k]

/-- **The Deligne tensor product is the relative Deligne tensor product over vector spaces.** Let
finite-dimensional vector spaces over `k` act on `M` from the right and on `N` from the left,
both actions being right exact and linear in each variable. A functor of two variables on `M` and
`N` is a Deligne tensor product exactly when it is the functor of a balanced functor that is a
relative Deligne tensor product over vector spaces. -/
theorem isDeligneTensorProduct_iff_exists_balancedFunctor
    {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction (FGModuleCat.{w} k) M]
    {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction (FGModuleCat.{w} k) N]
    {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
    {T : M ⥤ N ⥤ P} :
    IsDeligneTensorProduct k T ↔
      ∃ B : BalancedFunctor k (FGModuleCat.{w} k) M N P,
        B.functor = T ∧ IsRelativeDeligneProduct k B := by
  refine ⟨fun h => ⟨FiniteModules.vectBalancedFunctor hM hN h.isRightExactBilinear, rfl,
    IsDeligneTensorProduct.isRelativeDeligneProduct_vect hM h⟩, ?_⟩
  rintro ⟨B, rfl, h⟩
  exact h.isDeligneTensorProduct_vect hM hN

end TensorCat
