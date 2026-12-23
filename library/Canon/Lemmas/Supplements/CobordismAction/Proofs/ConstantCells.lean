import Canon.CobordismProgram.Descent.Proofs.Sharp
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.WeakEquivalence
import Canon.Lemmas.Supplements.CobordismAction.BoxShapes
import Canon.Lemmas.Supplements.CobordismAction.LiftRestriction

/-!
# The cells of 2-endomorphisms only depend on the numbers of intervals

## Main result

* `Supplements.isWeakEquivalence_lifts_map`: operators of boxes that keep the numbers of intervals
  give weak equivalences of the spaces of cells of 2-endomorphisms.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat HigherFusion

namespace Supplements

/-- Every operator gives a weak equivalence of simplices. -/
theorem isWeakEquivalence_stdSimplex_map {m n : SimplexCategory} (θ : m ⟶ n) :
    IsWeakEquivalence (SSet.stdSimplex.{0}.map θ) :=
  .of_comp_right (CobordismProgram.Descent.isWeakEquivalence_stdSimplex_from (n := n.len))
    ((congrArg IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mpr
      (CobordismProgram.Descent.isWeakEquivalence_stdSimplex_from (n := m.len)))

/-- An operator of boxes that keeps the numbers of intervals gives a weak equivalence of the shapes
that a functor of multi-indices and the parameters give. -/
theorem isWeakEquivalence_shape_map {J K : BoxCell} {e : J ⟶ K}
    (he : IsIso (BoxCell.toIndex.map e)) (k : (Fin 3 → SimplexCategory)ᵒᵖ)
    (F : (Fin 3 → SimplexCategory) ⥤ NUpleSimplicialSpace.{0} 3) :
    IsWeakEquivalence ((((BoxCell.toIndex ⋙ F) ⊗ paramShape).map e).app k) :=
  have : IsIso (((BoxCell.toIndex ⋙ F).map e).app k) :=
    inferInstanceAs (IsIso ((F.map (BoxCell.toIndex.map e)).app k))
  FurtherTheory.FusionLoops.HigherCat.isWeakEquivalence_tensorHom (isWeakEquivalence_of_isIso _)
    (isWeakEquivalence_stdSimplex_map _)

/-- **The cells of 2-endomorphisms are locally constant.** Operators of boxes that keep the numbers
of intervals go to weak equivalences. -/
theorem isWeakEquivalence_lifts_map {E D : NUpleSimplicialSpace.{0} 3}
    (hE : ∀ k, SSet.KanComplex (E.obj k)) (hD : ∀ k, SSet.KanComplex (D.obj k)) (p : E ⟶ D)
    {x y : (transformationVertices E paramShape).Elements} (f : x ⟶ y)
    (h : IsIso (BoxCell.toIndex.map f.1.unop)) :
    IsWeakEquivalence ((lifts p loopedShape.ι boxShape.param).map f) :=
  isWeakEquivalence_liftSpace_restrict p _ _ (paramShape.map f.1.unop) hE hD
    (isWeakEquivalence_shape_map h · _) (isWeakEquivalence_shape_map h · _)
    (loopedShape.ι.naturality _).symm (boxShape.param.naturality _).symm f.2

end Supplements
