/-
Functions from lists of natural numbers to lists of integers, in polynomial time.
-/
import Canon.Lemmas.Complexity.NatListCode
import Canon.Lemmas.JonesCounting.ReadWord
import Canon.Lemmas.JonesCounting.WordFP
import Canon.Lemmas.JonesCounting.WriteWord

/-!
# Problems with lists of numbers in and lists of integers out

A functional problem whose instances are written as lists of natural numbers and whose values as
lists of integers, both in binary, is in FP as soon as the typed layer computes the absolute
values and the signs of the integers from the list of an instance.

## Main results

* `NormalSurfaces.inFP_intListCode_of_polyTime`: from the typed layer to FP.
-/

namespace NormalSurfaces

open Complexity Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- A function on instances written as lists of natural numbers, with values written as lists of
integers, is in FP when a function of the typed layer sends the list of an instance to the absolute
values and the signs of the integers of its value. -/
theorem inFP_intListCode_of_polyTime {α β : Type} {enc : α → List ℕ} {out : β → List ℤ}
    {f : α → β} (henc : Function.Injective enc) (hout : Function.Injective out)
    {F : List ℕ → List (ℕ × Bool)} (hF : PolyTime F)
    (h : ∀ a, F (enc a) = (out (f a)).map fun z : ℤ => (z.natAbs, decide (z < 0))) :
    InFP (fun a => natListCode (enc a)) (fun b => intListCode (out b)) f :=
  have hinj : Function.Injective intListCode := fun l l' h => by
    have e := congrArg intPairs h
    rw [intPairs_intListCode, intPairs_intListCode] at e
    refine List.map_injective_iff.2 (fun a b hab => ?_) e
    simp only [Prod.mk.injEq, decide_eq_decide] at hab
    omega
  inFP_of_polyTime_word (fun _ _ e => henc (natListCode_inj.1 e))
    (fun _ _ e => hout (hinj e))
    (polyTime_flatMap_binaryInt.comp (hF.comp polyTime_readNatsBits.fst)) fun a => by
      simp only [readNatsBits_natListCode, h,
        flatMap_map_natAbs_eq_intListCode]

end NormalSurfaces
