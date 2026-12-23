import Canon.Khovanov.RankTwoCube
import Canon.Lemmas.Khovanov.CubeIncidenceOver
import Canon.Lemmas.Khovanov.RankTwoPlanar
import Canon.Lemmas.Khovanov.RankTwoSigns

/-!
# The two incidence matrices of the cube of a rank two Frobenius system

The matrix of the cube of smoothings of a link diagram for `A = R[X]/(X² - hX - t)` is written in
two ways: `KhovanovB.rankTwoIncidence` reads the circles of a smoothing off the darts of the
diagram and takes any sign assignment, and `KhovanovB.CubeFace.cubeIncidenceOver` is the matrix of
an abstract cube of circles on a set of points, with the standard signs.  They agree on the arcs of
the diagram.

## Main results

* `FurtherNotions.rankTwoIncidence_edgeSign`: for the standard signs the two matrices are equal;
* `FurtherNotions.exists_rankTwoIncidence_eq`: for any sign assignment they are conjugate by a diagonal
  matrix of signs.
-/

namespace FurtherNotions

open Diagram KhovanovB

variable {R : Type*} [CommRing R]

/-- The sum of the edge maps of the cube of smoothings of a diagram for `A = R[X]/(X² - hX - t)`,
with the standard signs, is the matrix of the abstract cube whose points are the arcs of the
diagram, with the structure constants of `A`. -/
theorem sum_edgeSign_mul_rankTwoEdgeCoeff (h t : R) (D : PD) (x y : EnhancedState D) :
    ∑ c, (edgeSign x.state c : R) * rankTwoEdgeCoeff h t D c x y =
      CubeFace.cubeIncidenceOver D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        (rankTwoMulCoeff h t) (rankTwoComulCoeff h t) (EnhancedState.equivSigma D x)
        (EnhancedState.equivSigma D y) := by
  rw [RankTwo.edgeSum_eq_abstract D.isPlanar _ _ (rankTwoEdgeCoeff h t D) (fun _ _ _ => rfl) x y,
    CubeFace.cubeIncidenceOver]
  refine Finset.sum_congr rfl fun c _ => Eq.symm ?_
  rw [KhovanovR3.edgeValue, mul_ite, mul_zero, ← ite_and]
  exact if_congr and_assoc rfl rfl

/-- **The two incidence matrices agree.**  For the standard signs of the edges the matrix of the
cube of smoothings of a diagram for `A = R[X]/(X² - hX - t)` is the matrix of the abstract cube
whose points are the arcs of the diagram, with the structure constants of `A`. -/
theorem rankTwoIncidence_edgeSign (h t : R) (D : PD) (hσ : IsSignAssignment D edgeSign)
    (x y : EnhancedState D) :
    rankTwoIncidence h t D edgeSign hσ x y =
      CubeFace.cubeIncidenceOver D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        (rankTwoMulCoeff h t) (rankTwoComulCoeff h t) (EnhancedState.equivSigma D x)
        (EnhancedState.equivSigma D y) :=
  sum_edgeSign_mul_rankTwoEdgeCoeff h t D x y

/-- For every sign assignment of the cube of a diagram there are signs `η` of the smoothings such
that the matrix of the cube is the matrix of the abstract cube on the arcs of the diagram,
conjugated by the diagonal matrix of these signs. -/
theorem exists_rankTwoIncidence_eq (D : PD) {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) :
    ∃ η : D.State → ℤ, (∀ s, η s * η s = 1) ∧ ∀ (h t : R) (x y : EnhancedState D),
      rankTwoIncidence h t D σ hσ x y = (η x.state : R) *
        CubeFace.cubeIncidenceOver D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) (rankTwoMulCoeff h t) (rankTwoComulCoeff h t)
          (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) * (η y.state : R) := by
  obtain ⟨η, hη, hg⟩ := RankTwo.exists_gauge_edgeSum (K := R) hσ
  refine ⟨η, hη, fun h t x y => ?_⟩
  have hedge : ∀ c x y, rankTwoEdgeCoeff h t D c x y ≠ 0 →
      x.state c = false ∧ y.state = Function.update x.state c true := fun c x y hne => by
    by_contra hno
    exact hne (if_neg fun hh => hno ⟨hh.1, hh.2.1⟩)
  rw [← sum_edgeSign_mul_rankTwoEdgeCoeff h t D x y]
  exact hg (rankTwoEdgeCoeff h t D) hedge x y

end FurtherNotions
