/-
The round link of the grid diagram of the Hopf link and the key chain with one key.
-/
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Knot.KeyChainLinking

/-!
# The Hopf link as a round grid link and as a key chain

The round link of the grid diagram of the Hopf link, `Grid.Diagram.hopfRound`, is the key chain
with one key, `Knot.keyChain 1`, with the key run backwards.  Without the reversal the two links
are different: their linking numbers are `-1` and `1`.

## Main results

* `SharedLemmasB.isotopicB_keyChain_reorient_hopfRound`: the two agree up to the direction of one
  component.
* `SharedLemmasB.not_isotopicB_keyChain_hopfRound`: as oriented links they differ.
-/

open Knot Grid.Diagram

namespace SharedLemmasB

/-- The round link of the grid diagram of the Hopf link is isotopic to the standard Hopf link. -/
theorem isotopicB_hopfLink_hopfRound : hopfLink.IsotopicB hopfRound :=
  isotopic_hopfLink_hopfFlat.trans isotopic_hopfRound_hopfFlat.symm

/-- The key chain with one key is the round link of the grid diagram of the Hopf link, one of
whose components is run backwards. -/
theorem isotopicB_keyChain_reorient_hopfRound :
    (keyChain 1).IsotopicB (hopfRound.reorient ![false, true]) := by
  have h : keyChain 1 =
      (HopfChainWitness.pair 0 (1 / 2) (by norm_num) (by norm_num)).reorient ![false, true] := by
    ext i t : 2
    fin_cases i
    · simp [keyChain, keyChainCurve, HopfChainWitness.pair, HopfChainWitness.pairCurve, Link.flip]
    · change HopfChainWitness.meridian (2 * Real.pi * (0 : ℕ) / (1 : ℕ)) (1 / 2) (-t) _ =
        HopfChainWitness.meridian 0 (1 / 2) (-t) _
      simp
  rw [h]
  exact ((HopfChainWitness.pair_isotopic_hopfLink _ _ _).trans
    isotopicB_hopfLink_hopfRound).reorient _

/-- As oriented links the key chain with one key and the round link of the grid diagram of the
Hopf link differ: the linking numbers are `1` and `-1`. -/
theorem not_isotopicB_keyChain_hopfRound : ¬ (keyChain 1).IsotopicB hopfRound := fun h => by
  have e := (h.trans isotopicB_hopfLink_hopfRound.symm).linkingNumber_eq 0 1
  rw [show (1 : Fin 2) = Fin.succ 0 from rfl, linkingNumber_keyChain_zero_succ,
    Link.linkingNumber_hopfLink (by decide)] at e
  norm_num at e

end SharedLemmasB
