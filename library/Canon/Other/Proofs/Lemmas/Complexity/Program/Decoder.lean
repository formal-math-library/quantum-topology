import Canon.Other.Proofs.Lemmas.Complexity.DiagramRecognition
import Canon.Other.Proofs.Lemmas.Complexity.Program.Binary

/-!
# Reading codes back

A coded type is readable when some polynomial-time function on strings inverts its code. Words,
bits, numbers, integers, pairs and lists of readable types are readable, so a certificate of such a
type can be taken from any string.

## Main definitions

* `Canon.Complexity.IsReadable`.
-/

namespace Canon.Complexity

open Computability IsPolyTimeFun

/-- Some polynomial-time function on strings inverts the code. -/
def IsReadable (α : Type) [BitCoded α] : Prop :=
  ∃ d : Word → α, IsPolyTimeFun d ∧ ∀ a : α, d ⟨code a⟩ = a

/-- Numbers in unary are read by the length. -/
theorem isReadable_nat : IsReadable ℕ :=
  ⟨fun w => w.bits.length, length_code IsPolyTimeFun.id, fun n => by simp [code_nat]⟩

/-- Integers are read by the sign bit and the value of the other bits. -/
theorem isReadable_int : IsReadable ℤ := by
  have hval : ProgramComputableOn (code (α := Word)) encodeNat fun w => binaryValue w.bits.tail :=
    ProgramComputableOn.ofCode ((programComputableOn_trimBits.comp (programComputableOn_tail.comp
      (ProgramComputableOn.code IsPolyTimeFun.id))).congr fun w => trimBits_eq _)
  refine ⟨fun w => if w.bits.headD false then -(binaryValue w.bits.tail : ℤ)
    else (binaryValue w.bits.tail : ℤ), ProgramComputableOn.binIntMk
      (programComputableOn_headD.comp (ProgramComputableOn.code IsPolyTimeFun.id)) hval,
    fun z => ?_⟩
  simp only [code_int, intCode, List.headD_cons, List.tail_cons, binaryValue_encodeNat]
  conv_rhs => rw [eq_signed z]

variable {α β : Type} [BitCoded α] [BitCoded β]

/-- Pairs are read part by part. -/
theorem IsReadable.prod (ha : IsReadable α) (hb : IsReadable β) : IsReadable (α × β) := by
  obtain ⟨d, hd, hd'⟩ := ha
  obtain ⟨e, he, he'⟩ := hb
  refine ⟨fun w => (d ⟨pairFst w.bits⟩, e ⟨pairSnd w.bits⟩),
    (hd.comp (of_code programComputable_pairFst fun _ => rfl)).pair
      (he.comp (of_code programComputable_pairSnd fun _ => rfl)), fun p => ?_⟩
  obtain ⟨a, b⟩ := p
  simp [code_prod, hd', he']

/-- Lists are read entry by entry. -/
theorem IsReadable.list (ha : IsReadable α) : IsReadable (List α) := by
  obtain ⟨d, hd, hd'⟩ := ha
  refine ⟨fun w => (splitWords w).map d,
    isPolyTimeFun_splitWords.map (g := fun (_ : Word) x => d x) (hd.comp IsPolyTimeFun.id.snd),
    fun l => ?_⟩
  have : code l = listCode code (l.map fun a => (⟨code a⟩ : Word)) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [code_cons, ih]; rfl
  simp only [this, splitWords_listCode, List.map_map]
  exact (List.map_congr_left fun a _ => hd' a).trans l.map_id

/-- A type in lexicographic order is read as the type itself. -/
theorem IsReadable.lex (ha : IsReadable α) : IsReadable (Lex α) := by
  obtain ⟨d, hd, hd'⟩ := ha
  exact ⟨fun w => _root_.toLex (d w), hd, fun a => congrArg _root_.toLex (hd' (_root_.ofLex a))⟩

end Canon.Complexity
