import Canon.Bridge.Proofs.CharacterVariety.CharRing

/-!
# The two definitions of a trace function agree

`CharacterVariety.traceFunction` and `Canon.CharacterVariety.traceFunction` are the evaluations of
the characters of a group in `SL₂(ℂ)` at an element. The sets of characters are the same, and so are
the functions and the rings that they generate.

## Main results

* `SharedLemmasB.traceFunction_eq`: the equality of the functions.
-/

open scoped MatrixGroups

namespace SharedLemmasB

variable (G : Type*) [Group G]

/-- The two sets of characters of a group are equal. -/
theorem characterVariety_eq_characterSet :
    Canon.CharacterVariety.characterVariety G = CharacterVariety.characterSet G :=
  rfl

variable {G}

/-- The two trace functions of an element of a group are equal. -/
theorem traceFunction_eq (g : G) :
    Canon.CharacterVariety.traceFunction G g = CharacterVariety.traceFunction g :=
  rfl

end SharedLemmasB
