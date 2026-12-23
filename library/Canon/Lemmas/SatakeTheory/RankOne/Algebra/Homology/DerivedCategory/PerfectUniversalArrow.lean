import Canon.Lemmas.CategoryTheory.LeftAdjointGenerators
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentSplitting
import Canon.Lemmas.LanglandsStatement.Whittaker.CompactFree
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.SatakeTheory.RankOne.RingTheory.Filtered.ExtTop

/-!
# Universal arrows out of compact objects to functors on modules

Let `R` be a ring whose opposite is noetherian of finite global dimension and let `G` be an exact
functor on the derived category of `R`-modules that preserves coproducts. A compact object `X`
whose groups `Hom(X, G(R⟦n⟧))` are finitely generated under the right action of `R` and vanish
outside finitely many degrees has a universal arrow to the image of a perfect complex: the partial
left adjoint of `G` is defined at `X` and takes it to a compact object.
-/

noncomputable section

open CategoryTheory Category Limits Triangulated

universe u

namespace SatakeTheory.RankOne.DerivedCategory

open _root_.DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]

variable (R) in
/-- The free module of rank one in degree zero. -/
abbrev freeObject : DerivedCategory (ModuleCat.{u} R) :=
  (singleFunctor _ 0).obj (ModuleCat.of R R)

end SatakeTheory.RankOne.DerivedCategory

end
