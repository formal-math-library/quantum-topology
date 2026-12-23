/-
The left action as a balanced functor of the proofs.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.LeftAction
import Canon.Published3.TensorCat.ActionFunctor

/-!
# The left action as a balanced functor

The balanced functor of a left action in the proofs on the Morita theory of tensor categories is the
official action functor.

## Main result

* `Published3.Links.leftActionBalanced_eq`: the two balanced functors agree.
-/

universe w v u

namespace Published3.Links

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]

/-- **The left action** as a balanced functor of the proofs is the official action functor. -/
theorem leftActionBalanced_eq (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) :
    BalancedFunctor.ofOther (Canon.leftActionBalanced (k := k) (C := C) (N := N)
      (fun c => isRightExactLinear_iff_other.1 (h.1 c))
      (fun n => isRightExactLinear_iff_other.1 (h.2 n))) = balancedLeftAction k C N h :=
  rfl

end Published3.Links
