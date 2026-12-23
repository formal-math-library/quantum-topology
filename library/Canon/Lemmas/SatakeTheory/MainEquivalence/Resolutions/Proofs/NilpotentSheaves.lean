import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Sheaves on the stack of local systems

## Main definitions

* `SatakeTheory.MainEquivalence.SystemSheaves`: the homotopy category of all sheaves.
* `SatakeTheory.MainEquivalence.nilpotentSheaves`: coherent sheaves with nilpotent singular support.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement Opposite Simplicial
open DerivedGeometry.Prestack (isStableCategory_qcoh)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

/-- Sheaves on the stack of local systems. -/
abbrev SystemSheaves (BG : Prestack k) : Type (u + 1) :=
  StableHomotopy (isStableCategory_qcoh (localSystems X BG))

/-- The coherent sheaves with nilpotent singular support. -/
def nilpotentSheaves {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
    (η : classifyingPoints k Hd ⟶ BG.obj) : ObjectProperty (SystemSheaves X BG) := fun M =>
  M.as.as ∈ (Prestack.supportedCoherent (localSystems X BG) (nilpotentSupport X Hd η)).obj
    (op ⦋0⦌)

end SatakeTheory.MainEquivalence

end
