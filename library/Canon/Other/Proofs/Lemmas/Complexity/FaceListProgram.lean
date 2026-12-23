import Canon.Other.Proofs.Complexity.TriangulationEncoding
import Canon.Other.Proofs.Lemmas.Complexity.Program.CodedList

/-!
# Writing out the faces of a complex

A polynomial-time function whose values are a number of vertices and a list of faces, numbers
being in unary, writes `faceListCode` of its values, in binary, in polynomial time.

## Main results

* `Canon.Complexity.IsPolyTimeFun.polyTimeComputableOn_faceListCode`.
-/

namespace Canon.Complexity

open Computability

variable {α : Type}

/-- A computed number of vertices and list of faces, rewritten in binary. -/
theorem ProgramComputableOn.faceListCode {ea : α → List Bool} {f : α → ℕ × List (List ℕ)}
    (hf : ProgramComputableOn ea
      (prodCode unaryEncodeNat (listCode (listCode unaryEncodeNat))) f) :
    ProgramComputableOn ea Complexity.faceListCode f :=
  ((fst.comp hf).unaryToBinary).prod
    ((snd.comp hf).map (f := fun _ (l : List ℕ) => l.map fun n => n)
      ((snd.map (f := fun _ (n : ℕ) => n) (snd.unaryToBinary)))) |>.congr fun a => by simp

/-- A polynomial-time function into numbers of vertices and lists of faces writes their codes in
polynomial time. -/
theorem IsPolyTimeFun.polyTimeComputableOn_faceListCode [BitCoded α] {f : α → ℕ × List (List ℕ)}
    (hf : IsPolyTimeFun f) {γ : Type} (i : γ → α) :
    PolyTimeComputableOn (fun c => code (i c)) Complexity.faceListCode fun c => f (i c) :=
  have ⟨g, hg, hgf⟩ := ProgramComputableOn.faceListCode hf
  ProgramComputableOn.polyTimeComputableOn ⟨g, hg, fun c => hgf (i c)⟩

end Canon.Complexity
