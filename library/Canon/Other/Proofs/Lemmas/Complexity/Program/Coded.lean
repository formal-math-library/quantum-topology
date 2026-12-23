import Canon.Other.Proofs.Lemmas.Complexity.DiagramEncoding
import Canon.Other.Proofs.Lemmas.Complexity.Program.Data
import Canon.Other.Proofs.Lemmas.Complexity.Program.ListFold

/-!
# Polynomial-time functions between types with standard codes

`BitCoded α` fixes a code of a type, numbers being written in unary, so that the code of a
composite type need not be named. `IsPolyTimeFun f` says that `f` is program computable for these
codes; its closure properties are those of `ProgramComputableOn`.

## Main results

* `Canon.Complexity.IsPolyTimeFun.comp`, `pair`, `bite`, `beq`, `iterate`, `iterateFrom`.
* `Canon.Complexity.IsPolyTimeFun.polyTimeComputableOn`, `mem_P`.
-/

namespace Canon.Complexity

open Computability Function

/-- A code of the elements of a type by bit strings. -/
class BitCoded (α : Type) where
  /-- The code of an element. -/
  encode : α → List Bool
  /-- Different elements have different codes. -/
  encode_injective : Function.Injective encode

/-- The standard code of an element. -/
abbrev code {α : Type} [BitCoded α] : α → List Bool :=
  BitCoded.encode

theorem code_injective {α : Type} [BitCoded α] : Function.Injective (code (α := α)) :=
  BitCoded.encode_injective

/-- A bit string, coded by itself. -/
@[ext]
structure Word : Type where
  /-- The bits. -/
  bits : List Bool
  deriving DecidableEq

instance : BitCoded Word :=
  ⟨Word.bits, fun _ _ h => Word.ext h⟩

instance : BitCoded Unit :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

instance : BitCoded Bool :=
  ⟨encodeBool, fun a b h => by simpa [encodeBool] using h⟩

/-- Numbers in unary. -/
instance : BitCoded ℕ :=
  ⟨unaryEncodeNat, unaryEncodeNat_injective⟩

instance {α β : Type} [BitCoded α] [BitCoded β] : BitCoded (α × β) :=
  ⟨prodCode code code, fun _ _ h => by
    obtain ⟨h₁, h₂⟩ := pairCode_inj.1 h
    exact Prod.ext (code_injective h₁) (code_injective h₂)⟩

instance {α : Type} [BitCoded α] : BitCoded (List α) :=
  ⟨listCode code, listCode_injective code_injective⟩

/-- An option: nothing is the empty string, a value is marked by one bit. -/
instance {α : Type} [BitCoded α] : BitCoded (Option α) :=
  ⟨fun o => o.elim [] fun a => true :: code a, fun a b h => by
    rcases a with _ | a <;> rcases b with _ | b <;> simp_all [code_injective.eq_iff]⟩

variable {α β γ δ : Type} [BitCoded α] [BitCoded β] [BitCoded γ] [BitCoded δ]

theorem code_unit (u : Unit) : code u = [] := rfl

theorem code_bool (b : Bool) : code b = [b] := rfl

theorem code_word (w : Word) : code w = w.bits := rfl

theorem code_nat (n : ℕ) : code n = List.replicate n true :=
  unaryEncodeNat_eq_replicate n

theorem code_prod (a : α) (b : β) : code (a, b) = pairCode (code a) (code b) := rfl

theorem code_nil : code ([] : List α) = [] := rfl

theorem code_cons (a : α) (l : List α) : code (a :: l) = pairCode (code a) (code l) := rfl

theorem code_none : code (none : Option α) = [] := rfl

theorem code_some (a : α) : code (some a) = true :: code a := rfl

/-- A function that is program computable for the standard codes. -/
def IsPolyTimeFun (f : α → β) : Prop :=
  ProgramComputableOn code code f

namespace IsPolyTimeFun

theorem congr {f g : α → β} (hf : IsPolyTimeFun f) (h : ∀ a, f a = g a) : IsPolyTimeFun g :=
  funext h ▸ hf

/-- A function that is computed on all strings and agrees with `f` on codes. -/
theorem of_code {f : α → β} {g : List Bool → List Bool} (hg : ProgramComputable g)
    (h : ∀ a, g (code a) = code (f a)) : IsPolyTimeFun f :=
  ⟨g, hg, h⟩

/-- A function with polynomial-time behaviour on codes is computable in polynomial time. -/
theorem polyTimeComputableOn {f : α → β} (hf : IsPolyTimeFun f) :
    PolyTimeComputableOn code code f :=
  ProgramComputableOn.polyTimeComputableOn hf

/-- A decidable set of strings is in P. -/
theorem mem_P {f : Word → Bool} (hf : IsPolyTimeFun f) {L : Language Bool}
    (h : ∀ x, x ∈ L ↔ f ⟨x⟩ = true) : L ∈ P := by
  obtain ⟨g, hg, hgf⟩ := hf
  exact ⟨fun x => f ⟨x⟩, (ProgramComputableOn.polyTimeComputableOn ⟨g, hg, fun x => hgf ⟨x⟩⟩ :
    PolyTimeComputableOn _root_.id encodeBool fun x => f ⟨x⟩), h⟩

theorem exists_length_le {f : α → β} (hf : IsPolyTimeFun f) :
    ∃ c : Polynomial ℕ, ∀ a, (code (f a)).length ≤ c.eval (code a).length :=
  ProgramComputableOn.exists_length_le hf

theorem id : IsPolyTimeFun fun a : α => a :=
  ProgramComputableOn.id

theorem const (b : β) : IsPolyTimeFun fun _ : α => b :=
  ProgramComputableOn.const b

theorem comp {f : α → β} {g : β → γ} (hg : IsPolyTimeFun g) (hf : IsPolyTimeFun f) :
    IsPolyTimeFun fun a => g (f a) :=
  ProgramComputableOn.comp hg hf

theorem pair {f : α → β} {g : α → γ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => (f a, g a) :=
  ProgramComputableOn.prod hf hg

theorem fst {f : α → β × γ} (hf : IsPolyTimeFun f) : IsPolyTimeFun fun a => (f a).1 :=
  comp (g := Prod.fst) ProgramComputableOn.fst hf

theorem snd {f : α → β × γ} (hf : IsPolyTimeFun f) : IsPolyTimeFun fun a => (f a).2 :=
  comp (g := Prod.snd) ProgramComputableOn.snd hf

theorem bite {c : α → Bool} {f g : α → β} (hc : IsPolyTimeFun c) (hf : IsPolyTimeFun f)
    (hg : IsPolyTimeFun g) : IsPolyTimeFun fun a => bif c a then f a else g a :=
  (ProgramComputableOn.ite hc hf hg).congr fun a => by cases c a <;> rfl

theorem not {c : α → Bool} (hc : IsPolyTimeFun c) : IsPolyTimeFun fun a => !c a :=
  ProgramComputableOn.not hc

theorem and {c d : α → Bool} (hc : IsPolyTimeFun c) (hd : IsPolyTimeFun d) :
    IsPolyTimeFun fun a => c a && d a :=
  ProgramComputableOn.and hc hd

theorem or {c d : α → Bool} (hc : IsPolyTimeFun c) (hd : IsPolyTimeFun d) :
    IsPolyTimeFun fun a => c a || d a :=
  ProgramComputableOn.or hc hd

/-- Equality of two values. -/
theorem beq [DecidableEq β] {f g : α → β} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => decide (f a = g a) :=
  ProgramComputableOn.decideEq code_injective hf hg

theorem succ {f : α → ℕ} (hf : IsPolyTimeFun f) : IsPolyTimeFun fun a => f a + 1 :=
  ProgramComputableOn.unarySucc hf

theorem pred {f : α → ℕ} (hf : IsPolyTimeFun f) : IsPolyTimeFun fun a => f a - 1 :=
  ProgramComputableOn.unaryPred hf

theorem add {f g : α → ℕ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => f a + g a :=
  ProgramComputableOn.unaryAdd hf hg

/-- A value, marked as present. -/
theorem some {f : α → β} (hf : IsPolyTimeFun f) : IsPolyTimeFun fun a => Option.some (f a) :=
  comp (g := Option.some) (of_code (.cons true) fun _ => rfl) hf

theorem isSome {f : α → Option β} (hf : IsPolyTimeFun f) :
    IsPolyTimeFun fun a => (f a).isSome :=
  ((programComputableOn_isEmpty.comp (ProgramComputableOn.code hf)).not).congr fun a => by
    cases f a <;> simp [code_none, code_some]

theorem getD {f : α → Option β} {g : α → β} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => (f a).getD (g a) := by
  obtain ⟨S, hS, hS'⟩ := hf.isSome
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  refine ⟨_, hS.ite (ProgramComputable.tail.comp hF) hG, fun a => ?_⟩
  rw [hS', hF', hG']
  cases h : f a <;> simp [code_bool, code_some, h]

/-- The length of a code, as a number. -/
theorem length_code {f : α → β} (hf : IsPolyTimeFun f) :
    IsPolyTimeFun fun a => (code (f a)).length :=
  ProgramComputableOn.unaryLength (ProgramComputableOn.code hf)

/-- Iteration from a starting value, bounded on the states that arise. -/
theorem iterateFrom {f : β → β} {z : α → β} {n : α → ℕ} (hf : IsPolyTimeFun f)
    (hz : IsPolyTimeFun z) (hn : IsPolyTimeFun n) (B : Polynomial ℕ)
    (hB : ∀ a i, i ≤ n a → (code (f^[i] (z a))).length ≤ B.eval (code a).length) :
    IsPolyTimeFun fun a => f^[n a] (z a) :=
  (ProgramComputableOn.iterateFrom hf hz (ProgramComputableOn.code hn) B fun a i h =>
    hB a i (by simpa [code_nat] using h)).congr fun a => by simp [code_nat]

/-- Iteration, as often as a number says, when the iterates stay polynomially long. -/
theorem iterate {f : α → α} {n : α → ℕ} (hf : IsPolyTimeFun f) (hn : IsPolyTimeFun n)
    (B : Polynomial ℕ)
    (hB : ∀ a i, i ≤ n a → (code (f^[i] a)).length ≤ B.eval (code a).length) :
    IsPolyTimeFun fun a => f^[n a] a :=
  iterateFrom hf id hn B hB

end IsPolyTimeFun

end Canon.Complexity
