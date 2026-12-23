/-
Words over the machine alphabet written in blocks of three bits.
-/
import Canon.Lemmas.JonesCounting.ReadWord
import Canon.Lemmas.JonesCounting.WordFP

/-!
# Letters as blocks of three bits

A letter of the machine alphabet is written as three bits, and a reader takes the blocks back.

## Main results

* `NormalSurfaces.unblock_flatMap`: the reader inverts the writer.
* `NormalSurfaces.polyTime_unblock`: it runs in polynomial time.
-/

namespace NormalSurfaces

open Complexity Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The block of three bits that writes a letter of the machine alphabet. -/
def letterBlock : Γ' → List Bool
  | .blank => [false, false, false]
  | .bit b => [false, true, b]
  | .bra => [true, false, false]
  | .ket => [true, false, true]
  | .comma => [true, true, false]

/-- The letter that three bits write. -/
def blockLetter : Bool → Bool → Bool → Γ'
  | false, true, b => .bit b
  | true, false, false => .bra
  | true, false, true => .ket
  | true, true, _ => .comma
  | _, _, _ => .blank

/-- The bits read since the last complete block; `none` stands for no bit. -/
abbrev BlockState : Type := Option (Bool × Option Bool)

/-- One bit read: the new state and the letters completed. -/
def blockRead : BlockState × Bool → BlockState × List Γ'
  | (none, b) => (some (b, none), [])
  | (some (a, none), b) => (some (a, some b), [])
  | (some (a, some c), b) => (none, [blockLetter a c b])

/-- One step of the reader of blocks of three bits. -/
def blockStep (s : BlockState × List Γ') (b : Bool) : BlockState × List Γ' :=
  ((blockRead (s.1, b)).1, s.2 ++ (blockRead (s.1, b)).2)

/-- The word that blocks of three bits write. -/
def unblock (u : List Bool) : List Γ' :=
  (u.foldl blockStep (none, [])).2

/-- Reading the blocks of a word gives the word back. -/
theorem unblock_flatMap (x : List Γ') : unblock (x.flatMap letterBlock) = x := by
  have key : ∀ (x : List Γ') (acc : List Γ'),
      (x.flatMap letterBlock).foldl blockStep (none, acc) = (none, acc ++ x) := by
    intro x
    induction x with
    | nil => intro acc; simp
    | cons a x ih =>
      intro acc
      rw [List.flatMap_cons, List.foldl_append]
      have h : (letterBlock a).foldl blockStep (none, acc) = (none, acc ++ [a]) := by
        rcases a with _ | b | _ | _ | _ <;> simp [letterBlock, blockStep, blockRead, blockLetter]
      rw [h, ih, List.append_assoc]
      rfl
  rw [unblock, key]
  rfl

/-- A word takes three bits for every letter. -/
theorem length_flatMap_letterBlock (x : List Γ') :
    (x.flatMap letterBlock).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have : (letterBlock a).length = 3 := by rcases a with _ | b | _ | _ | _ <;> rfl
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih, this]
    omega

/-- The reader of blocks is computed in polynomial time. -/
theorem polyTime_unblock : PolyTime unblock := by
  have hread : PolyTime fun p : List Bool × (BlockState × List Γ') × Bool =>
      blockRead (p.2.1.1, p.2.2) :=
    (PolyTime.of_finite blockRead).comp (by fun_prop)
  have hstep : PolyTime fun p : List Bool × (BlockState × List Γ') × Bool =>
      blockStep p.2.1 p.2.2 :=
    hread.fst.prodMk ((PolyTime.snd'.comp (PolyTime.fst'.comp PolyTime.snd')).append hread.snd)
  obtain ⟨s, hs⟩ := PCode.exists_size_le (BlockState × Bool)
  have hbound : ∀ x : BlockState × Bool, PCode.size (blockRead x) ≤ 20 := by decide
  exact (PolyTime.foldl_of_size_le_add (f := fun _ : List Bool => blockStep) (init := fun _ =>
    (none, [])) (l := fun u => u) hstep (polyTime_const _) polyTime_id (Polynomial.C 20)
      fun c b a _ => by
        rw [Polynomial.eval_C]
        have h := hbound (b.1, a)
        simp only [blockStep, size_prod, size_append] at h ⊢
        omega).snd

end NormalSurfaces
