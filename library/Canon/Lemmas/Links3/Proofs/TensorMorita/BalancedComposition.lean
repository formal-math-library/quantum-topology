/-
Comparison of two compositions of balanced functors with right exact linear functors.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Published3.TensorCat.BalancedComposition

/-!
# Composition of balanced functors with right exact linear functors

Let a monoidal category `C` act on `M` from the right and on `N` from the left.  A balanced functor
`B` on `M × N` with values in `P` followed by a right exact linear functor `G` on `P` is a balanced
functor.  The proofs have this balanced functor, and the functor of the variable `G` for a fixed
`B`, and so does the official notion `Published3.balancedComposition`, which is a functor of `B` as
well.  They are compared over a field and for categories in the same universes, under the
equivalences `TensorCat.BalancedFunctor.otherEquivalence`, which keeps functors and balancings, and
`TensorCat.BalancedFunctor.rightExactLinearEquivalence`, which keeps functors.

## Main statements

* `postcompObj_eq`: the composite of a balanced functor and a right exact linear functor.
* `postcomp_eq`: the composites with a fixed balanced functor, as a functor.
-/

universe w v u

namespace Published3.Links.BalancedComposition

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- The composite of a balanced functor `B` with a right exact linear functor `G` is the official
one. -/
theorem postcompObj_eq {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    (B : Canon.BalancedFunctor k C M N P) (G : Canon.RightExactLinearFunctor k P L) :
    B.postcompObj G =
      (((balancedComposition k C M N P L).obj (BalancedFunctor.ofOther B)).obj
        ((BalancedFunctor.rightExactLinearEquivalence k P L).inverse.obj G)).toOther :=
  rfl

/-- Composition with a fixed balanced functor `B`, as a functor from the right exact linear functors
on its target to the balanced functors, is the official one. -/
theorem postcomp_eq (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L]
    (B : Canon.BalancedFunctor k C M N P) :
    B.postcomp L = (BalancedFunctor.rightExactLinearEquivalence k P L).inverse ⋙
      (balancedComposition k C M N P L).obj (BalancedFunctor.ofOther B) ⋙
        (BalancedFunctor.otherEquivalence k C M N L).functor :=
  rfl

end Published3.Links.BalancedComposition
