import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms

/-!
# Strict cones over fibre products by paths, with the two maps exchanged

A strict cone of left fibrations that is equivalent to the fibre product by paths of `f` and `g` is
so to that of `g` and `f`.

## Main result

* `InfinityCat.pathFibreProduct.isEquivalence_lift_symm`
-/

universe u

open CategoryTheory Limits Simplicial SSet

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} [Quasicategory B] {T X U V : Over B} {a : T ⟶ X} {b : T ⟶ U} {f : X ⟶ V}
  {g : U ⟶ V}

/-- **A strict cone equivalent to the fibre product by paths** is so with the maps exchanged. -/
theorem isEquivalence_lift_symm (hT : leftFibrations T.hom) (hX : leftFibrations X.hom)
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) (w : a ≫ f = b ≫ g)
    (h : IsEquivalence (lift a b w).left) : IsEquivalence (lift b a w.symm).left := by
  have hP := leftFibrations_hom f g hX hU hV
  have hQ := leftFibrations_hom g f hU hX hV
  have := hT.innerFibration
  have := hP.innerFibration
  have := hQ.innerFibration
  have := quasicategory_of_innerFibration T.hom
  have := quasicategory_of_innerFibration (pathFibreProduct g f).hom
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have he := h.isEquivalenceOver hT.isCoCartesianFibration hP.isCoCartesianFibration (Over.w _)
  refine (isEquivalenceOver_of_isWeakEquivalence_fibres hT hQ _ fun s =>
    (isWeakEquivalence_fibre_lift_iff g f hU hX hV b a w.symm s).2
      ((CobordismSingularities.Pullback.isHomotopyPullback_flip_iff _ _ _ _).1
        ((isWeakEquivalence_fibre_lift_iff f g hX hU hV a b w s).1 ?_))).isEquivalence
  exact (he.isEquivalence_baseChange (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).isWeakEquivalence

end InfinityCat.pathFibreProduct

end
