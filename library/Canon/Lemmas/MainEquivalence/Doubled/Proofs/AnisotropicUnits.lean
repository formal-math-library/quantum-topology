import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ProportionalValues
import Canon.Lemmas.MainEquivalence.GenusOne.OneMember

/-!
# Anisotropic local systems have an invertible unit

Let `G` be a simply connected group of type `A`.  A local system of the dual group is *anisotropic*
if its class has no reducible members.  The left adjoint of the Langlands functor is bijective on
the maps from the structure sheaf to the sheaf of such a point.  This holds at a member of the class
at which the vacuum object has maps, and goes over to the others: these are joined to it by curves,
or isomorphic to it if the genus is at most one.

## Main results

* `SatakeTheory.MainEquivalence.hasUnitAt_of_isAnisotropic`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] [LieAlgebra.IsKilling k (HopfAlgebra.PointDerivation k Hd)]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd)
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hf

/-- **The unit at anisotropic local systems**: the left adjoint of the Langlands functor is
bijective on the maps from the structure sheaf to the sheaf of such a point. -/
theorem hasUnitAt_of_isAnisotropic
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) {m : ℕ} {α : Fin (m + 1) → Λ}
    (hα : _root_.MainEquivalence.IsTypeA P α)
    (hM : HasSmallerInvertibleUnits X P.toBorelTorus.simpleRoots.ncard)
    {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hA : IsAnisotropic A) :
    HasUnitAt e f A := by
  let D : LanglandsDatum X P Pd :=
    ⟨θ, BG, η, L, S, coeff, c, e, hθ, hθω, hη, hL, hS, hcoeff, hc, hc', adj⟩
  obtain ⟨B, hB, hAB, h⟩ := exists_not_hasNoMapsAt hG hGd hdual D hf hα hP hA hM
  have hB' := hA.of_sameClass hB hAB
  have h₁ := (hasUnitAt_or_hasNoMapsAt hG hGd hdual D hf hα hP hB').resolve_right h
  obtain hX | hX := le_or_gt 2 (curveGenus X)
  · exact hasUnitAt_of_joinedByCurve hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hf
      (LocalSystemPoint.joinedByCurve hGd hX hB hA.1 hB'.isIrreducible hA.isIrreducible hAB.symm) h₁
  · obtain ⟨m⟩ := nonempty_hom_of_curveGenus_le_one hGd (Nat.le_of_lt_succ hX) hB hA.1 hAB.symm
      hB'.isIrreducible hA.isIrreducible
    exact h₁.of_hom hGd hη m

end SatakeTheory.MainEquivalence
