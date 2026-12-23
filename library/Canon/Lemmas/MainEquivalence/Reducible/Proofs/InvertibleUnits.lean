import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.LanglandsStatement.LanglandsLaws

/-!
# Full faithfulness of the left adjoints of the Langlands functors

The left adjoint of a Langlands functor is fully faithful if its unit is invertible.  This is shown
by induction on the number of simple roots of the group.

## Main definitions

* `SatakeTheory.MainEquivalence.HasInvertibleUnits X P Pd`: the statement for a pair of dual groups.
* `SatakeTheory.MainEquivalence.HasSmallerInvertibleUnits X n`: the statement for the groups with less
  than `n` simple roots.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsStatement HopfAlgebra

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- **The left adjoint of each Langlands functor is fully faithful**, for a pair of dual groups. -/
def HasInvertibleUnits {H Hd Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [CommRing Hd] [HopfAlgebra k Hd] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : Pinning k H Λ) (Pd : Pinning k Hd (Module.Dual ℤ Λ)) : Prop :=
  ∀ (θ : X.left.Modules) (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj)
    (L : StackLine (bunStack X (hopfGroup k H)))
    (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))
    (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k))
    (c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)),
    Scheme.Modules.IsLocallyFreeOfRank 1 θ →
    Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom) →
    IsClassifyingStack k Hd η → IsDetLine L → IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S →
    CoarseFunctor.IsVacuumCoefficient P θ coeff → SSet.PreservesSmallColimits.{u} c →
    HasLanglandsLaws η S coeff c →
    ∀ (e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L))
      (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c), IsIso adj.unit

/-- The same for all connected reductive groups with less than `n` simple roots. -/
def HasSmallerInvertibleUnits (n : ℕ) : Prop :=
  ∀ (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (Λ : Type u) [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] (P : Pinning k H Λ) (Pd : Pinning k Hd (Module.Dual ℤ Λ)),
    IsReductive k H → IsReductive k Hd → P.IsDual Pd → P.simpleRoots.ncard < n →
    HasInvertibleUnits X P Pd

end SatakeTheory.MainEquivalence

end
