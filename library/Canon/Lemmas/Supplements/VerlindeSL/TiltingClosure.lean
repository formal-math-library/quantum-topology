/-
The tilting comodules of `O_q(SL_n)` are closed under tensor products, direct sums and summands.
-/
import Canon.Lemmas.VerlindeSL.TiltingModules.TiltingComodule
import Canon.Lemmas.VerlindeSL.TiltingModules.TrivialGroup
import Canon.Lemmas.VerlindeSL.TiltingModules.VectorRepresentation

/-!
# Closure properties of the tilting comodules

Let `q` be a complex unit, a root of unity of any order included, and `n` a natural number.

* `Supplements.VerlindeSL.isMonoidal_isTiltingComodule`: the unit comodule of `O_q(SL_n)` and the
  tensor products of its tilting comodules are tilting comodules.
* `Supplements.VerlindeSL.isStableUnderRetracts_isTiltingComodule`: so are their direct summands.
* `Supplements.VerlindeSL.isTiltingComodule_pt`: so are their direct sums.
* `Supplements.VerlindeSL.isTiltingComodule_vectorComodule`: the vector comodule is one.
-/

open CategoryTheory Limits QuantumGroup VerlindeSL

namespace Supplements.VerlindeSL

variable (q : ℂˣ) (n : ℕ)

/-- The tilting comodules of `O_q(SL_(n+1))` are the comodules whose representation of the quantum
group of type `A_n` is a tilting module. -/
theorem isTiltingComodule_eq_inverseImage :
    (IsTiltingComodule : ObjectProperty (FDComod ℂ (OqSL ℂ q (n + 1)).1)) =
      (Tilting.isTilting (CartanDatum.typeA n) q).inverseImage (toRep q n) :=
  funext fun X => propext (isTiltingComodule_iff X)

/-- The unit comodule and the tensor products of tilting comodules are tilting comodules. -/
theorem isMonoidal_isTiltingComodule :
    ObjectProperty.IsMonoidal
      (IsTiltingComodule : ObjectProperty (FDComod ℂ (OqSL ℂ q n).1)) := by
  cases n with
  | zero =>
    exact { prop_unit := isTiltingComodule_of_subsingleton _
            prop_tensor _ _ _ _ := isTiltingComodule_of_subsingleton _ }
  | succ n =>
    rw [isTiltingComodule_eq_inverseImage]
    exact isMonoidal_inverseImage_isTilting q n

/-- The direct summands of tilting comodules are tilting comodules. -/
theorem isStableUnderRetracts_isTiltingComodule :
    ObjectProperty.IsStableUnderRetracts
      (IsTiltingComodule : ObjectProperty (FDComod ℂ (OqSL ℂ q n).1)) := by
  cases n with
  | zero => exact ⟨fun _ _ => isTiltingComodule_of_subsingleton _⟩
  | succ n =>
    rw [isTiltingComodule_eq_inverseImage]
    exact isStableUnderRetracts_inverseImage_isTilting q n

/-- The vector comodule is a tilting comodule. -/
theorem isTiltingComodule_vectorComodule : IsTiltingComodule (OqSL.vectorComodule q n) := by
  cases n with
  | zero => exact isTiltingComodule_of_subsingleton _
  | succ n => exact (isTiltingComodule_iff _).2 (isTilting_toRep_vectorComodule q n)

variable {q n}

/-- The direct sum of two tilting comodules is a tilting comodule. -/
theorem isTiltingComodule_pt {X Y : FDComod ℂ (OqSL ℂ q n).1} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) (hX : IsTiltingComodule X) (hY : IsTiltingComodule Y) :
    IsTiltingComodule b.pt := by
  cases n with
  | zero => exact isTiltingComodule_of_subsingleton _
  | succ n =>
    exact (isTiltingComodule_iff _).2 (inverseImage_isTilting_pt b hb
      ((isTiltingComodule_iff X).1 hX) ((isTiltingComodule_iff Y).1 hY))

end Supplements.VerlindeSL
