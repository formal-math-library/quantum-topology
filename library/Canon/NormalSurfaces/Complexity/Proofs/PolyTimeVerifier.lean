import Canon.Bridge.Proofs.Complexity.Verifier
import Canon.Lemmas.NormalSurfaces.Verifier.BlockLetters
import Canon.Other.Proofs.Lemmas.Complexity.Program.OfMachine

/-!
# Verifiers and algorithms given in the typed layer

A problem on words over the machine alphabet is in NP when a function of the typed layer
`Complexity.PolyTime`, applied to the instance and a certificate, decides it.

## Main results

* `NormalSurfaces.inNP_of_polyTime`: a verifier on a word and a certificate.
-/

namespace NormalSurfaces

open Complexity Computability
open Canon.Complexity (ProgramComputable pairFst pairSnd pairCode)

attribute [local instance] Complexity.instPCodeMachineLetter

/-- A word function of the typed layer is computed by a program at polynomial cost. -/
theorem programComputable_of_polyTime {f : List Bool → List Bool} (hf : PolyTime f) :
    ProgramComputable f := by
  obtain ⟨M, p, hM⟩ := hf.polyFun
  exact ProgramComputable.of_polyTimeComputable ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := p
    outputsFun := fun w => Classical.choice (hM w trivial) }⟩

/-- A program at polynomial cost computes a word function of the typed layer. -/
theorem polyTime_of_programComputable {f : List Bool → List Bool} (hf : ProgramComputable f) :
    PolyTime f := by
  obtain ⟨T⟩ := hf.polyTimeComputable
  exact PolyFun.polyTime ⟨T.toTM2ComputableAux, T.time, fun w _ => ⟨T.outputsFun w⟩⟩

/-- A problem on words over the machine alphabet is in NP when a function of the typed layer,
applied to the word of an instance and a certificate of polynomial length, decides it. -/
theorem inNP_of_polyTime {α : Type} {enc : α → List Γ'} {size : α → ℕ} {Y : Set α}
    (hsize : ∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length)
    (hlen : ∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a))
    {V : List Γ' × List Bool → Bool} (hV : PolyTime V) (B : Polynomial ℕ)
    (hY : ∀ a, a ∈ Y ↔ ∃ c : List Bool, c.length ≤ B.eval (enc a).length ∧ V (enc a, c) = true) :
    InNP enc size Y := by
  have hfst := polyTime_of_programComputable Canon.Complexity.programComputable_pairFst
  have hsnd := polyTime_of_programComputable Canon.Complexity.programComputable_pairSnd
  have hB : PolyTime fun x : List Γ' =>
      List.replicate (B.eval x.length) () :=
    ((polyTime_unary_eval B).comp polyTime_length).congr fun x => by simp
  let f : List Bool → Bool := fun z =>
    decide ((pairSnd z).length ≤ B.eval (unblock (pairFst z)).length) &&
      V (unblock (pairFst z), pairSnd z)
  have hf : PolyTime f :=
    PolyTime.band (PolyTime.natLE hsnd.natLength
      (PolyTime.of_unary (hB.comp (polyTime_unblock.comp hfst))))
      (hV.comp ((polyTime_unblock.comp hfst).prodMk hsnd))
  obtain ⟨qs, hqs⟩ := hsize
  refine InNP.of_verifier letterBlock ⟨qs, hqs⟩ hlen f
    ⟨_, programComputable_of_polyTime (hf.cons (polyTime_const [])), fun _ => rfl⟩ B fun a => ?_
  have hl : (enc a).length ≤ ((enc a).flatMap letterBlock).length := by
    rw [length_flatMap_letterBlock]
    omega
  simp only [hY, f, Canon.Complexity.pairFst_pairCode, Canon.Complexity.pairSnd_pairCode,
    unblock_flatMap, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨c, hc, hVc⟩ => ⟨c, hc.trans (Polynomial.eval_mono_nat B hl), hc, hVc⟩,
    fun ⟨c, _, hc, hVc⟩ => ⟨c, hc, hVc⟩⟩

end NormalSurfaces
