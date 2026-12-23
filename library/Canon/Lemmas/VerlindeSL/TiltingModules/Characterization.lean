/-
The tilting comodules of `O_q(SL_n)`, for every `q` and `n`.
-/
import Canon.Lemmas.VerlindeSL.TiltingModules.TiltingComodule
import Canon.VerlindeSL.Category

/-!
# The category of the tilting comodules

* `VerlindeSL.tilting_iff_isTilting`: a comodule belongs to `VerlindeSL.tilting q (n + 1)` exactly
  when its representation of the restricted quantum group is a tilting module.
* `VerlindeSL.tilting_biprod`: a direct sum of two tilting comodules is tilting.
-/

open CategoryTheory QuantumGroup Tilting

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The tilting comodules of `O_q(SL_(n+1))` are the comodules whose representation of the quantum
group of type `A_n` is a tilting module. -/
theorem tilting_iff_isTilting (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) :
    tilting q (n + 1) X ↔ isTilting (CartanDatum.typeA n) q ((toRep q n).obj X) :=
  (tilting_iff_isTiltingComodule q (n + 1) X).trans (isTiltingComodule_iff X)

/-- A direct sum of two tilting comodules is tilting. -/
theorem tilting_biprod {X Y : FDComod ℂ (OqSL ℂ q n).1} (b : Limits.BinaryBicone X Y)
    (hb : b.IsBilimit) (hX : tilting q n X) (hY : tilting q n Y) : tilting q n b.pt :=
  fun P hM hR hB hV => hB.2 X Y b hb (hX P hM hR hB hV) (hY P hM hR hB hV)

end VerlindeSL
