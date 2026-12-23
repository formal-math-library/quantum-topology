import Canon.Lemmas.InfinityCat.NerveHoFunctor

/-!
# Sections over the nerve of a category, on homotopy categories

A section of a map to the nerve of a category gives a section of the functor of homotopy categories,
and its maps are universal where its edges are coCartesian.

## Main results

* `SatakeTheory.nerveHoFunctor_comp_indexFunctor_of_section`
* `SatakeTheory.isStronglyCocartesian_nerveHoFunctor_of_section`
-/

universe v u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

variable {J : Type u} [Category.{v} J] {X : SSet.{max u v}} {φ : nerve J ⟶ X} {p : X ⟶ nerve J}
  (h : φ ≫ p = 𝟙 _)

include h

/-- **A section gives a section** of the functor of homotopy categories. -/
theorem nerveHoFunctor_comp_indexFunctor_of_section : nerveHoFunctor φ ⋙ indexFunctor p = 𝟭 J := by
  have h₀ : ∀ i, p.app (op ⦋0⦌) (φ.app (op ⦋0⦌) (nerveEquiv.symm i)) = nerveEquiv.symm i :=
    fun i => ConcreteCategory.congr_hom (NatTrans.congr_app h _) _
  refine CategoryTheory.Functor.ext
    (fun i => (congrArg nerveEquiv (h₀ i)).trans (nerveEquiv.apply_symm_apply _)) fun i j f => ?_
  refine (indexFunctor_map p ((nerve.edgeMk f).map φ)).trans ?_
  exact ((Arrow.mk_eq_mk_iff _ _).1 (ComposableArrows.arrowEquiv.symm.injective
    ((mk₁_arrowBelow p ((nerve.edgeMk f).map φ)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h _) _)))).2.2

/-- Its maps are universal where its edges are coCartesian. -/
theorem isStronglyCocartesian_nerveHoFunctor_of_section [Quasicategory X] {i j : J} (f : i ⟶ j)
    (hf : IsCoCartesianEdge p (φ.app _ (ComposableArrows.mk₁ f))) :
    (indexFunctor p).IsStronglyCocartesian f ((nerveHoFunctor φ).map f) :=
  IsCoCartesianEdge.isStronglyCocartesian_homMk (e := (nerve.edgeMk f).map φ) hf f
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) _)

end SatakeTheory
