import Canon.Other.Proofs.Complexity.Encoding
import Mathlib.Computability.TuringMachine.Computable

/-!
# Verifiers and their running time

A verifier is a machine that reads an instance together with a certificate and answers with one
bit. Mathlib's `Turing.TM2OutputsInTime` asks a machine to empty all its stacks but the output
before it halts, which takes at least as long as the input is; here the steps up to halting alone
are counted, so they may be bounded by another measure of the instance.
-/

namespace Canon.Complexity

open StateTransition Turing

/-- The verifier `M`, given the instance `x` and the certificate `y`, halts after at most `t`
steps with the verdict `b` on its output stack, `true` meaning that it accepts.

-/
def GivesVerdictWithin (M : TM2ComputableAux Bool Bool) (x y : List Bool) (b : Bool) (t : ℕ) :
    Prop :=
  ∃ c : M.tm.Cfg, c.l = none ∧ (c.stk M.tm.k₁).map M.outputAlphabet = [b] ∧
    Nonempty (EvalsToInTime M.tm.step
      (initList M.tm ((pairCode x y).map M.inputAlphabet.symm)) (some c) t)

end Canon.Complexity
