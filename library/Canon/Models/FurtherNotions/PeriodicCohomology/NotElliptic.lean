/-
A weakly periodic theory that belongs to no Weierstrass curve.
-/
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.PointCoordinate
import Canon.Models.FurtherNotions.PeriodicCohomology.Coordinates
import Canon.Models.FurtherNotions.PeriodicCohomology.QuillenGroup

/-!
# A theory that belongs to no Weierstrass curve

If weakly periodic singular cohomology is an elliptic cohomology theory for an elliptic curve with a
Weierstrass equation, then it is periodic.  So the theory twisted by the Möbius bundle, which is
even and weakly periodic, is no elliptic cohomology theory for such a curve.

## Main results

* `ComplementaryLemmas.PeriodicCohomology.ne_ellipticCurve_mobius`.
-/

open CategoryTheory TopCat

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

variable {μ : TopCat.of (infiniteComplexProjectiveSpace.{0} × infiniteComplexProjectiveSpace.{0}) ⟶
  infiniteComplexProjectiveSpace.{0}}

/-- Weakly periodic singular cohomology is periodic if it is an elliptic cohomology theory for an
elliptic curve with a Weierstrass equation. -/
theorem RingWeights.isPeriodic_of_ellipticCurve {R : Type} [CommRing R] (p : RingWeights R)
    (hp : (1 : R) ∈
      AddSubgroup.closure {a | ∃ r s, p.part (-1) r = r ∧ p.part 1 s = s ∧ r * s = a})
    (T : EllipticCohomologyTheory μ) (hA : T.A = p.theory) (W : WeierstrassCurve T.R)
    [W.IsElliptic] (hE : T.E = WeierstrassPoints.ellipticCurve W) : p.theory.IsPeriodic := by
  have key (A : MultiplicativeCohomologyTheory.{0}) (hA : A = p.theory)
      (G : A.ClassicalQuillenFormalGroup μ) (F : FormalGroup.FGL (A.coeff 0))
      (h : HasCoordinateLaw (𝟙 (CommRingCat.of (A.coeff 0))) G.toFunctor F) :
      p.theory.IsPeriodic := by
    subst hA
    obtain ⟨e⟩ := p.nonempty_iso hp G
    obtain ⟨c⟩ := h
    exact p.isPeriodic_of_hasCoordinateLaw hp
      ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight e.symm _) ≪≫ c⟩
  obtain ⟨F, hF⟩ := WeierstrassPoints.exists_hasCoordinateLaw T W hE
  exact key T.A hA T.formalGroup F hF

/-- The theory twisted by the Möbius bundle is no elliptic cohomology theory for an elliptic curve
with a Weierstrass equation. -/
theorem ne_ellipticCurve_mobius (T : EllipticCohomologyTheory μ) (hA : T.A = mobius.theory)
    (W : WeierstrassCurve T.R) [W.IsElliptic] : T.E ≠ WeierstrassPoints.ellipticCurve W := fun hE =>
  not_isPeriodic_mobius (mobius.isPeriodic_of_ellipticCurve one_mem_closure_mobius T hA W hE)

end ComplementaryLemmas.PeriodicCohomology
