/-
Composites of semisimple finite bimodule categories over the tensor category of vector spaces
are semisimple.
-/
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced
import Canon.TensorCat.TC.Composite
import Canon.TensorCat.TC.Vect

/-!
# Composites over vector spaces of semisimple bimodule categories

Let `M` and `N` be finite bimodule categories that are composable along the finite tensor
category of finite-dimensional vector spaces over a perfect field `k`. When `M` and `N` are
semisimple, so is every composite of them, a relative Deligne tensor product over vector
spaces.

By `TensorCat.IsRelativeDeligneProduct.isSemisimple_of_lifting` it is enough to lift balanced
transformations of balanced functors `M × N → Vect` through a balanced transformation whose
components are epimorphisms. Forgetting the balancings, such a lift exists by
`TensorCat.exists_natTrans_lift_of_isSemisimple`; and over vector spaces every natural
transformation of balanced functors is balanced
(`TensorCat.FiniteModules.balancing_comm_of_natTrans`).

* `TensorCat.IsRelativeDeligneProduct.isSemisimple_of_vect`: a relative Deligne tensor product
  over vector spaces of two finite semisimple module categories is semisimple.
* `TensorCat.FinBimodCat.Composite.isSemisimple_of_vect`: the same for composites of finite
  bimodule categories.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

/-- **Relative Deligne tensor products over vector spaces of semisimple categories are
semisimple.** Over a perfect field `k`, let finite-dimensional vector spaces act on the finite
semisimple linear categories `M`, from the right, and `N`, from the left, the action on `M`
being right exact and linear in each variable. Then a locally finite category `P` that is a
relative Deligne tensor product of `M` and `N` over vector spaces is semisimple. -/
theorem IsRelativeDeligneProduct.isSemisimple_of_vect [PerfectField k]
    {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction (FGModuleCat.{w} k) M] [IsFiniteAbelian k M] [IsSemisimple M]
    {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction (FGModuleCat.{w} k) N] [IsFiniteAbelian k N] [IsSemisimple N]
    {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P] [IsLocallyFinite k P]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    {T : BalancedFunctor k (FGModuleCat.{w} k) M N P} (hT : IsRelativeDeligneProduct k T) :
    IsSemisimple P := by
  refine IsRelativeDeligneProduct.isSemisimple_of_lifting k hT fun F G H θ φ hθ => ?_
  obtain ⟨ψ₀, hψ₀⟩ := exists_natTrans_lift_of_isSemisimple k F.isRightExactBilinear
    G.isRightExactBilinear H.isRightExactBilinear θ.natTrans φ.natTrans hθ
  exact ⟨⟨ψ₀, FiniteModules.balancing_comm_of_natTrans (S := k) hM H F ψ₀⟩,
    BalancedFunctor.Hom.ext hψ₀⟩

/-- **Composites over vector spaces of semisimple bimodule categories are semisimple.** Over
a perfect field `k`, let `M` be a finite bimodule category from `A` to the finite tensor
category of finite-dimensional vector spaces and `N` one from vector spaces to `B`, both
semisimple. Then every composite `P` of `M` and `N`, a relative Deligne tensor product of the
two over vector spaces, is semisimple. -/
theorem FinBimodCat.Composite.isSemisimple_of_vect [PerfectField k]
    {A B : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A (FinTensorCat.vect k)}
    {N : FinBimodCat k (FinTensorCat.vect k) B} {P : FinBimodCat k A B}
    (c : FinBimodCat.Composite M N P) [IsSemisimple M.carrier] [IsSemisimple N.carrier] :
    IsSemisimple P.carrier := by
  let _ : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
  exact IsRelativeDeligneProduct.isSemisimple_of_vect (M := M.carrier) (N := N.carrier)
    (P := P.carrier) M.rightAction_bilinear c.isRelativeDeligneProduct

end TensorCat
