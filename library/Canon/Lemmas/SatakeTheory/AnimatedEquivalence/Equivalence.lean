import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellAlgebraCellular
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MapsToPointsEquivalence
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.Yoneda
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CellPresentation
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.ColimitGenerated
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.PointsColimit
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.ValuesColimit

/-!
# Commutative dg algebras are animated algebras over the rationals

Over a `ℚ`-algebra `k` the functor of points `toAnimated k`, from connective commutative dg
`k`-algebras to animated `k`-algebras, is an equivalence of infinity-categories. It is conservative,
polynomial algebras corepresent the values of both sides at finite sets of variables, and every
animated algebra is the colimit of polynomial algebras that a cell algebra presents, a colimit which
the functor preserves.

See more: Lurie, *Spectral algebraic geometry*, Proposition 25.1.2.2.

## Main results

* `SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

/-- **Over a `ℚ`-algebra, commutative dg algebras are animated algebras.** -/
theorem isEquivalence_toAnimated (k : Type u) [CommRing k] [Algebra ℚ k] :
    IsEquivalence (toAnimated k) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (animatedAlgebras k) := quasicategory_fullSubcomplex _
  have : infinityCategoryOfSpaces.{u}.Quasicategory := quasicategory_infinityCategoryOfSpaces
  refine isEquivalence_of_colimit_generated (E := infinityCategoryOfSpaces.{u}) (toAnimated k)
    isConservative_toAnimated
    (Set.range fun a => CoherentNerve.vertexOf ((polynomialInclusion k).obj a)) ?_ fun F => ?_
  · rintro _ ⟨a, rfl⟩
    obtain ⟨e, he⟩ := FurtherTheory.AnimatedEquivalence.exists_isUniversalArrow_animatedValue a
    exact ⟨FurtherTheory.AnimatedEquivalence.animatedValue k a, _, e, he⟩
  obtain ⟨K, p, hp, e⟩ := exists_edge_toAnimated_cellAlgebra F
  let R : SemifreeObj k := ⟨cellAlgebra p, isSemifree_cellAlgebra⟩
  let c : PointsFamily p (cycleAlgebra R.1) := cellPoints p
  refine ⟨_, pointsCocone c, CoherentNerve.vertexOf R, fun z => ?_,
    isColimitCocone_pointsCocone c fun S =>
      (cellularCellPoints p).isWeakEquivalence_mapsToPoints S.1,
    isColimitCocone_pointsCocone_comp_toAnimated c hp, e⟩
  rw [ι₀_pointsCocone]
  refine ⟨nerveEquiv (p.app _ z.down), Eq.trans ?_
    (CoherentNerve.eq_vertexOf_obj ((polynomialDiagram p).app _ z)).symm⟩
  rfl

end SatakeTheory.AnimatedEquivalence
