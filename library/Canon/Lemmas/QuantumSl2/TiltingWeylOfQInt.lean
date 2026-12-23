/-
The Weyl modules of quantum `sl₂` whose quantum integers up to the highest weight do not vanish
are tilting modules.
-/
import Canon.Lemmas.QuantumSl2.TiltingWeyl

/-!
# The Weyl modules as tilting modules, for any parameter

For any unit `q` of a field, the Weyl module `V_n` of quantum `sl₂` with its divided powers is a
tilting module as soon as the quantum integers `[1], …, [n]` do not vanish at `q`. No root of
unity is assumed. This file declares nothing itself: the lemmas come from its import.

* `QuantumSl2.qFactorial_ne_zero_of_qInt_ne_zero`: `[r]! ≠ 0` when `[1], …, [r]` do not vanish.
* `QuantumSl2.LusztigModule.IsGenuine.isSmall_of_qInt_ne_zero`: genuine divided powers on a
  module with weights of absolute value at most `N` are the powers divided by the quantum
  factorials when `[1], …, [N]` do not vanish.
* `QuantumSl2.isTilting_weyl_of_qInt_ne_zero`: `V_n` is tilting when `[1], …, [n]` do not vanish.
-/
