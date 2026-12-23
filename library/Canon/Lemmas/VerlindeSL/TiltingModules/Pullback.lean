/-
The comodules of `O_q(SL_n)` whose representation is a tilting module.
-/
import Canon.Lemmas.Tilting.General.Retract
import Canon.Lemmas.Tilting.Ribbon.Monoidal
import Canon.Lemmas.VerlindeSL.TiltingModules.Representation
import Canon.Lemmas.VerlindeSL.TiltingModules.Transfer

/-!
# Comodules whose representation is a tilting module

Let `q` be a complex unit, a root of unity of any order included.  The comodules of `O_q(SL_(n+1))`
whose representation of the restricted quantum group of type `A_n` is a tilting module contain the
unit comodule and are closed under tensor products (`VerlindeSL.isMonoidal_inverseImage_isTilting`),
under direct summands (`VerlindeSL.isStableUnderRetracts_inverseImage_isTilting`) and under direct
sums (`VerlindeSL.inverseImage_isTilting_pt`).
-/

open CategoryTheory QuantumGroup Tilting Limits

namespace VerlindeSL

variable (q : ℂˣ) (n : ℕ)

/-- The comodules whose representation is a tilting module are closed under direct summands. -/
theorem isStableUnderRetracts_inverseImage_isTilting :
    ((isTilting (CartanDatum.typeA n) q).inverseImage (toRep q n)).IsStableUnderRetracts :=
  have := isStableUnderRetracts_isTilting _ q (CartanDatum.isFiniteType_typeA n)
  ObjectProperty.isStableUnderRetracts_inverseImage _ _

/-- The comodules whose representation is a tilting module contain the unit comodule and are closed
under tensor products. -/
theorem isMonoidal_inverseImage_isTilting :
    ((isTilting (CartanDatum.typeA n) q).inverseImage (toRep q n)).IsMonoidal :=
  have := isStableUnderRetracts_isTilting _ q (CartanDatum.isFiniteType_typeA n)
  have := isMonoidal_isTilting_of_isFiniteType _ q (CartanDatum.isFiniteType_typeA n)
  ObjectProperty.isMonoidal_inverseImage _ _

variable {q n}

/-- The comodules whose representation is a tilting module are closed under direct sums. -/
theorem inverseImage_isTilting_pt {Y Z : FDComod ℂ (OqSL ℂ q (n + 1)).1} (b : BinaryBicone Y Z)
    (hb : b.IsBilimit) (hY : isTilting (CartanDatum.typeA n) q ((toRep q n).obj Y))
    (hZ : isTilting (CartanDatum.typeA n) q ((toRep q n).obj Z)) :
    isTilting (CartanDatum.typeA n) q ((toRep q n).obj b.pt) :=
  have : PreservesBinaryBiproducts (toRep q n) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  isTilting_pt _ q (CartanDatum.isFiniteType_typeA n) ((toRep q n).mapBinaryBicone b)
    (isBinaryBilimitOfPreserves (toRep q n) hb) hY hZ

end VerlindeSL
