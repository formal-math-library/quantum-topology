import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Proofs.PointwiseBijection
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Unit.Proofs.Evaluation

/-!
# The crystals of the shifts of the operators corepresent evaluation

In coordinates, a unit cycle gives a map from the section of the shifted unit to the restricted
crystal of the operators that corepresents restriction to the points under the universal point, and
evaluation there is an equivalence.  Hence precomposition with the unit cycle is bijective on the
classes of maps out of the crystal, as they are evaluated at the universal point.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.corepresentsEvaluation`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.PointModels

open SatakeTheory.RankOne _root_.DerivedGeometry.SmoothCrystals
  _root_.DerivedGeometry.SmoothCrystals.PointModels

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] {σ : Type u} [Finite σ]
  [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R] {Q : PointModels k R}

include σ in
/-- **In coordinates the crystals of the shifts of the operators corepresent evaluation at the
universal point.** -/
theorem corepresentsEvaluation (hQ : Q.IsResolved) : CorepresentsEvaluation hQ := by
  rintro n f ⟨y, hy, hy', hf⟩ b
  obtain ⟨ε, hε⟩ := exists_unitToCrystal hQ y hy
  exact Q.bijective_moduleClass_comp_evalUniversal y hy hQ f hf ε hε b
    (bijective_comp_restrictUnder (σ := σ) hQ n y hy hy' ε hε b)

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.PointModels

end
