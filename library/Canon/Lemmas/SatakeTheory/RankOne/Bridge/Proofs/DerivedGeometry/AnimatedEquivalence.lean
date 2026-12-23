import Canon.Bridge.Proofs.DerivedGeometry.PointsColimit.Colimit
import Canon.Bridge.Proofs.DerivedGeometry.PointsTotalColimit
import Canon.Bridge.Proofs.DerivedGeometry.PolynomialFullyFaithful
import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellAlgebraCellular
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MapsToPointsEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.PolynomialSifted
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.PolynomialSmallDiagram
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AnimatedDG.LinearSuspension.DiagramEquivalence

/-!
# The restricted Yoneda functor from dg algebras to animated algebras is an equivalence

Every animated algebra is the colimit of a small sifted diagram of polynomial algebras.  The cell
algebra of such a diagram is its colimit in dg algebras and, as it has the homotopy of the algebra
of the diagram, the restricted Yoneda functor carries it to a colimit.  As that functor is
conservative and fully faithful at polynomial algebras, it is an equivalence.

See more: Lurie, *Spectral algebraic geometry*, Proposition 25.1.2.2; *Higher topos theory*,
Proposition 5.5.8.22.

## Main results

* `DerivedGeometry.isEquivalence_toAnimated`: the restricted Yoneda functor is an equivalence.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- **Dg algebras are animated algebras.**  Over a `ℚ`-algebra the restricted Yoneda functor from
semifree connective dg algebras to animated algebras is an equivalence of infinity-categories. -/
theorem isEquivalence_toAnimated : IsEquivalence (toAnimated k) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  refine isEquivalence_of_colimit_generated (toAnimated k) isConservative_toAnimated
    (Set.range fun a => CoherentNerve.vertexOf ((polynomialInclusion k).obj a)) ?_ fun F => ?_
  · rintro _ ⟨a, rfl⟩ y
    exact isHomotopyEquivalence_mapSpaceMap_toAnimated a y
  obtain ⟨K, hK, p, h, h₀, hh⟩ :=
    exists_sifted_polynomialDiagram F (isSifted_comma_polynomial k F)
  let R : SemifreeObj k := ⟨cellAlgebra p, isSemifree_cellAlgebra⟩
  let c : PointsFamily p (cycleAlgebra R.1) := cellPoints p
  have hT := isColimitCocone_pointsCocone_comp_toAnimated_of_isSifted c hK
    (isMooreEquivalence_cellPoints p)
  have hc₀ : ι₀ ≫ DerivedGeometry.pointsCocone c ≫ toAnimated k = polynomialDiagram p ≫
    toAnimated k := by
    rw [← Category.assoc, ι₀_pointsCocone]
  obtain ⟨i⟩ := hT.nonempty_iso_of_isIso hh hc₀ h₀ (Iso.refl _)
  refine ⟨_, DerivedGeometry.pointsCocone c, CoherentNerve.vertexOf R, fun z => ?_,
    isColimitCocone_pointsCocone c fun S =>
      (cellularCellPoints p).isWeakEquivalence_mapsToPoints S.1,
    hT, exists_isInvertibleEdge_of_iso i⟩
  rw [ι₀_pointsCocone]
  refine ⟨nerveEquiv (p.app _ z.down), Eq.trans ?_
    (CoherentNerve.eq_vertexOf_obj ((polynomialDiagram p).app _ z)).symm⟩
  rfl

end SatakeTheory.RankOne.DerivedGeometry

end
