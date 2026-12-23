import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.DerivedGeometry.FibreProductMap
import Canon.LanglandsStatement.LanglandsFunctor
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.DerivedHeart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.LanglandsStatement.LanglandsLaws

/-!
# Schemes of frames

Let `M` be a subgroup of a general linear group.  The local systems of `M` map to vector bundles
with connection.  An isomorphism of the vector bundles with connection of two local systems of `M`
is a *frame* of the first one, relative to the second.  For a family of local systems of `M` over an
affine scheme the frames, relative to its members, are an affine scheme over the stack of all local
systems of `M`.

We also name the left adjoints of the Langlands functors of a group.

## Main definitions

* `SatakeTheory.MainEquivalence.IsFrameScheme`: the scheme of frames.
* `SatakeTheory.MainEquivalence.IsLanglandsAdjoint`: left adjoints of Langlands functors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat LanglandsStatement ClassicalLanglands HopfAlgebra
  SatakeTheory.CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

namespace SatakeTheory.MainEquivalence

/-- The map `r` from `Spec Q` to `LS_M` is the scheme of **frames** of a family of local systems of
`M` over an affine scheme of finite type. -/
def IsFrameScheme {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
    {BM BL : Prestack k} (v : BM ⟶ BL) (Q : {Q : CommDGAlgCat.{u} k // IsSemifree Q})
    (r : (dgPoints (localSystems X BM) : SSet.{u + 1}) _⦋0⦌) : Prop :=
  let V := localSystemsMap X v
  ∃ (S : Prestack k) (σ : S ⟶ localSystems X BM) (B : {Q : CommDGAlgCat.{u} k // IsSemifree Q})
    (s : (dgPoints S : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints (fibreProduct V (σ ≫ V)) : SSet.{u + 1}) _⦋0⦌),
    IsStronglyInitial s ∧ (dgPoints.algebra S).app _ s = algebraVertex B ∧
      Algebra.FiniteType k (zeroHomology B.1) ∧
      (∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule B)⟦n⟧ ⟶ freeModule B, f = 0) ∧
      IsStronglyInitial y ∧ (dgPoints.algebra _).app _ y = algebraVertex Q ∧
      (dgPointsMap (fibreProduct.fst V (σ ≫ V))).app _ y = r

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- The functor `e` is the **left adjoint of a Langlands functor**. -/
def IsLanglandsAdjoint (P : Pinning k H Λ) (Pd : Pinning k Hd (Module.Dual ℤ Λ))
    (η : classifyingPoints k Hd ⟶ BG.obj)
    (e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)) : Prop :=
  ∃ (θ : X.left.Modules) (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))
    (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k))
    (c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)),
    Scheme.Modules.IsLocallyFreeOfRank 1 θ ∧
      Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom) ∧ IsDetLine L ∧
      IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S ∧ IsVacuumCoefficient P θ coeff ∧
      SSet.PreservesSmallColimits.{u} c ∧ HasLanglandsLaws η S coeff c ∧
      Nonempty (e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c)

end SatakeTheory.MainEquivalence

end
