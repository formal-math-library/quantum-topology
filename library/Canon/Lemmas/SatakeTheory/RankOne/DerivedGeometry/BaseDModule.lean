import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.KFlatUnit
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# D-modules on the base

On `Spec k` over itself the differential operators are the functions: an operator is linear over
`k`, hence over every localisation of `k`, so it is multiplication by its value at `1`.  So every
sheaf of modules on `Spec k` carries an action of differential operators, and this gives
D-modules with prescribed underlying sheaves.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.BaseDModule

open _root_.DerivedGeometry

variable (k : Type u) [CommRing k]

attribute [local instance] sectionsAlgebra

instance additive_forgetAction (X : Over (Spec (CommRingCat.of k))) : (forgetAction X).Additive :=
  SheafOfModules.instAdditiveRestrictScalars _

end SatakeTheory.RankOne.DerivedGeometry.BaseDModule

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry.Scheme

/-- Being a K-flat complex of quasi-coherent sheaves is invariant under isomorphism. -/
theorem isKFlatQuasicoherent_of_iso {X : Scheme.{u}} {K L : CochainComplex X.Modules ℤ}
    (e : K ≅ L) (h : isKFlatQuasicoherent X K) : isKFlatQuasicoherent X L :=
  ⟨fun n => (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((HomologicalComplex.eval _ _ n).mapIso e) (h.1 n),
    fun U hU => (h.2 U hU).of_iso
      (((Modules.toPresheafOfModules X ⋙
        PresheafOfModules.evaluation _ (op U)).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e)⟩

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme

end
