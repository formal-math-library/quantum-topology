import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.LanglandsStatement.LanglandsLaws

/-!
# Langlands functors with their data

A Langlands functor depends on a square root of the canonical bundle, a classifying stack of the
dual group, a determinant line, a Satake functor and a vacuum coefficient.  To compare the functors
of several groups we collect these data.

## Main definitions

* `SatakeTheory.MainEquivalence.LanglandsDatum`: a Langlands functor with its data and its left
  adjoint.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  LanglandsStatement ClassicalLanglands DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]

/-- A Langlands functor `c` of a pinned group and its dual, with all data on which it depends and
its left adjoint `e`. -/
structure LanglandsDatum (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (P : HopfAlgebra.Pinning k H Λ) (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) where
  θ : X.left.Modules
  BG : Prestack k
  η : classifyingPoints k Hd ⟶ BG.obj
  L : StackLine (bunStack X (hopfGroup k H))
  S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})
  coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)
  c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)
  e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)
  isLocallyFreeOfRank : Scheme.Modules.IsLocallyFreeOfRank 1 θ
  nonempty_iso : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom)
  isClassifyingStack : IsClassifyingStack k Hd η
  isDetLine : IsDetLine L
  isSatakeMap : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S
  isVacuumCoefficient : CoarseFunctor.IsVacuumCoefficient P θ coeff
  preservesSmallColimits : PreservesSmallColimits.{u} c
  hasLanglandsLaws : HasLanglandsLaws η S coeff c
  adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c

namespace LanglandsDatum

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (D : LanglandsDatum X P Pd)

/-- The stack of local systems of the dual group. -/
abbrev LS : Prestack k :=
  localSystems X D.BG

/-- Sheaves on the stack of local systems. -/
abbrev Sheaves : Type (u + 1) :=
  StableHomotopy (isStableCategory_qcoh D.LS)

/-- Half-twisted crystals on the stack of bundles. -/
abbrev Crystals : Type (u + 1) :=
  StableHomotopy (isStableCategory_halfTwisted D.L)

/-- The structure sheaf of the stack of local systems. -/
abbrev unit : D.Sheaves :=
  hoObj (structureSheaf D.LS)

/-- **The vacuum object** corepresents the vacuum coefficient. -/
abbrev vacuum : D.Crystals :=
  D.e.obj D.unit

end LanglandsDatum

end SatakeTheory.MainEquivalence

end
