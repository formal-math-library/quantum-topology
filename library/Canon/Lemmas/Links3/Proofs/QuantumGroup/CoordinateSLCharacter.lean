import Canon.Lemmas.Links3.Comodule.Character
import Canon.Lemmas.Links3.Proofs.QuantumGroup.CoordinateSLWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.CoordinateSL.TorusCharacter
import Canon.Published3.QuantumGroup.OqSLCharacter

/-!
# Formal characters of comodules of the quantum `SL(n)`

The restriction of the character of a comodule to the diagonal torus is the official formal
character, under the equivalence of the comodules over the two presentations of the quantum
coordinate algebra of `SL(n)`.

## Main result

* `Published3.Links.CoordinateSLCharacter.torusTrace_eq`.
-/

noncomputable section

universe u

namespace Published3.Links.CoordinateSLCharacter

open CoordinateSL (toFDComod bialgHom)

variable {k : Type u} [Field k] {n : ℕ} {q : kˣ}

/-- **The formal characters agree.** -/
theorem torusTrace_eq (V : Canon.QuantumSLComodule n q) :
    Canon.CoordinateSL.torusTrace V =
      Published3.OqSL.torusCharacter ((toFDComod n q).obj V) := by
  have h : comoduleCharacter ((toFDComod n q).obj V) =
      bialgHom n q (Canon.FDComodule.character V) :=
    comoduleCharacter_restrict ((FiniteComodules.toFDComod k (Canon.CoordinateSL n q)).obj V)
      (bialgHom n q).toCoalgHom
  rw [Published3.OqSL.torusCharacter, h]
  exact (CoordinateSLWeight.torusRestriction_equiv _).symm

end Published3.Links.CoordinateSLCharacter
