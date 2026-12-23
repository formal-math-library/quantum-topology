import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.LanglandsStatement.Satake.IntersectionCohomology
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.Classes

/-!
# Cocharacters whose lowest class reaches

A cocharacter `μ` reaches when from some level on the classes of lowest degree of `IC_μ` reach
the classes with supports in its Schubert variety, with values in the structure sheaf of the
dimension of the level there: composition with them gives every Borel–Moore class of `Gr^{≤μ}`.
When the minimal cocharacters reach and reaching survives the addition of quasi-minuscule ones,
any finite set in one class modulo the coroots is dominated by a cocharacter that reaches.

## Main definitions

* `SatakeTheory.ReachesSchubert`

## Main results
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake HopfAlgebra

namespace SatakePackage.SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : BorelTorus k H X)

/-- From some level on the classes of lowest degree of `IC_μ` reach the classes with supports in
the Schubert variety. -/
def ReachesSchubert (μ : X →+ ℤ) : Prop :=
  ∃ N₀, ∀ N, N₀ ≤ N →
    ∀ (n : ℕ) (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))),
      ρ.IsIntersectionCohomology P N μ A →
      ρ.schubertVariety P N μ ⊆ dimensionLocus (ρ.latticeAmbient N k) n →
      ∀ (s : ℕ) (v : Ext (structureModuleOfDim (ρ.latticeAmbient N k) n) A s),
        (s : ℤ) + μ P.twoRho = n → v ≠ 0 →
        Reaches (isClosed_closure (s := ρ.schubertPoints P N μ)).isLocallyClosed v
          (structureModuleOfDim (ρ.latticeAmbient N k) n)

end SatakePackage.SatakeTheory

end
