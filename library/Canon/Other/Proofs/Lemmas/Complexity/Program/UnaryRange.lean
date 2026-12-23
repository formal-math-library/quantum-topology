import Canon.Other.Proofs.Lemmas.Complexity.Program.Data
import Canon.Other.Proofs.Lemmas.Complexity.Program.ListFold
import Mathlib.Data.List.Range

/-!
# Lists of numbers on programs

Flattening, the list of the numbers below a unary bound, and the passage from unary to binary.

## Main results

* `Canon.Complexity.ProgramComputableOn.flatMap`: a list-valued function on the entries of a list.
* `Canon.Complexity.ProgramComputableOn.unaryRange`: the numbers below a bound.
* `Canon.Complexity.ProgramComputableOn.unaryToBinary`: a unary number in binary.
-/

namespace Canon.Complexity

open Computability

variable {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {eg : γ → List Bool}

/-- The code of a flattened list is no longer than the code of the list of lists. -/
theorem length_listCode_flatten_le (eb : β → List Bool) : ∀ l : List (List β),
    (listCode eb l.flatten).length ≤ (listCode (listCode eb) l).length
  | [] => le_rfl
  | x :: l => by
    rw [List.flatten_cons, length_listCode_append, listCode, length_pairCode]
    have := length_listCode_flatten_le eb l
    omega

/-- The successor on binary codes, least digit first. -/
def binarySucc : List Bool → List Bool
  | [] => [true]
  | false :: l => true :: l
  | true :: l => false :: binarySucc l

/-- The successor on binary codes is the successor of numbers. -/
theorem binarySucc_encodeNat (n : ℕ) : binarySucc (encodeNat n) = encodeNat (n + 1) := by
  have h : ∀ p : PosNum, binarySucc (encodePosNum p) = encodePosNum p.succ := by
    intro p
    induction p with
    | one => rfl
    | bit1 p ih => simp [encodePosNum, binarySucc, PosNum.succ, ih]
    | bit0 p ih => simp [encodePosNum, binarySucc, PosNum.succ]
  unfold encodeNat
  rw [Nat.cast_succ, Num.add_one]
  cases (n : Num) with
  | zero => rfl
  | pos p => exact h p

/-- The successor adds at most one digit. -/
theorem length_binarySucc_le : ∀ l : List Bool, (binarySucc l).length ≤ l.length + 1
  | [] => le_rfl
  | false :: l => by simp [binarySucc]
  | true :: l => by simpa [binarySucc] using length_binarySucc_le l

/-- The successor as a fold over the digits that carries a bit. -/
theorem binarySucc_eq_foldl (l : List Bool) :
    binarySucc l =
      (let r := l.foldl (fun (s : Bool × List Bool) b => (s.1 && b, (s.1 ^^ b) :: s.2)) (true, [])
       (if r.1 then true :: r.2 else r.2).reverse) := by
  have h0 : ∀ (l acc : List Bool),
      l.foldl (fun (s : Bool × List Bool) b => (s.1 && b, (s.1 ^^ b) :: s.2)) (false, acc) =
        (false, l.reverse ++ acc) := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => simp [ih]
  have h1 : ∀ (l acc : List Bool),
      (let r := l.foldl (fun (s : Bool × List Bool) b => (s.1 && b, (s.1 ^^ b) :: s.2)) (true, acc)
       (if r.1 then true :: r.2 else r.2).reverse) = acc.reverse ++ binarySucc l := by
    intro l
    induction l with
    | nil => simp [binarySucc]
    | cons b l ih =>
      intro acc
      cases b
      · simp [h0, binarySucc]
      · simpa [binarySucc] using ih (false :: acc)
  simpa using (h1 l []).symm

/-- The binary successor of a word is program computable. -/
theorem programComputableOn_binarySucc : ProgramComputableOn id id binarySucc := by
  have hcarry : ProgramComputableOn (prodCode id (prodCode (prodCode encodeBool id) encodeBool))
      encodeBool fun x : List Bool × ((Bool × List Bool) × Bool) => x.2.1.1 :=
    ProgramComputableOn.fst.comp (ProgramComputableOn.fst.comp ProgramComputableOn.snd)
  have hbit : ProgramComputableOn (prodCode id (prodCode (prodCode encodeBool id) encodeBool))
      encodeBool fun x : List Bool × ((Bool × List Bool) × Bool) => x.2.2 :=
    ProgramComputableOn.snd.comp ProgramComputableOn.snd
  have h := ProgramComputableOn.foldlBits (start := fun _ : List Bool => (true, ([] : List Bool)))
    (step := fun _ (s : Bool × List Bool) b => (s.1 && b, (s.1 ^^ b) :: s.2))
    ProgramComputableOn.id (ProgramComputableOn.const _)
    ((hcarry.and hbit).prod ((hcarry.xor hbit).consBit (ProgramComputableOn.snd.comp
      (ProgramComputableOn.fst.comp ProgramComputableOn.snd))))
    (Polynomial.X + 8) fun l i => by
      have hlen : ∀ (m : List Bool) (s : Bool × List Bool),
          (m.foldl (fun (s : Bool × List Bool) b => (s.1 && b, (s.1 ^^ b) :: s.2)) s).2.length =
            m.length + s.2.length := by
        intro m
        induction m with
        | nil => simp
        | cons b m ih => intro s; simp [ih]; omega
      have hl := hlen (l.take i) (true, [])
      simp only [List.length_nil, List.length_take] at hl
      rw [prodCode, length_pairCode]
      simp only [id_eq, encodeBool, List.pure_def, List.length_singleton, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      omega
  refine (((ProgramComputableOn.fst.comp h).ite
    ((ProgramComputableOn.const true).consBit (ProgramComputableOn.snd.comp h))
    (ProgramComputableOn.snd.comp h)).reverseBits).congr fun l => ?_
  rw [binarySucc_eq_foldl]

namespace ProgramComputableOn

/-- The concatenation of a computed list of lists. -/
theorem flatten {l : α → List (List β)}
    (hl : ProgramComputableOn ea (listCode (listCode eb)) l) :
    ProgramComputableOn ea (listCode eb) fun a => (l a).flatten := by
  obtain ⟨Bl, hBl⟩ := hl.exists_length_le
  have key : ∀ (m : List (List β)) (acc : List β),
      m.foldl (fun s x => s ++ x) acc = acc ++ m.flatten := by
    intro m
    induction m with
    | nil => simp
    | cons x m ih => simp [ih]
  refine (hl.foldl (init := fun _ => []) (step := fun _ s x => s ++ x) (const [])
    ((fst.comp snd).append (snd.comp snd)) Bl fun a i => ?_).congr fun a => by simp [key]
  rw [key, List.nil_append]
  refine ((length_listCode_flatten_le eb _).trans ?_).trans (hBl a)
  conv_rhs => rw [← List.take_append_drop i (l a), length_listCode_append]
  omega

/-- A list-valued function applied to each entry of a computed list, the results concatenated. -/
theorem flatMap {f : α → β → List γ} {l : α → List β}
    (hl : ProgramComputableOn ea (listCode eb) l)
    (hf : ProgramComputableOn (prodCode ea eb) (listCode eg) fun x => f x.1 x.2) :
    ProgramComputableOn ea (listCode eg) fun a => (l a).flatMap (f a) :=
  (hl.map hf).flatten.congr fun _ => rfl

/-- The list of the numbers below a number in unary. -/
theorem unaryRange {f : α → ℕ} (hf : ProgramComputableOn ea unaryEncodeNat f) :
    ProgramComputableOn ea (listCode unaryEncodeNat) fun a => List.range (f a) := by
  obtain ⟨Bf, hBf⟩ := exists_length_le hf
  have key : ∀ (w : List Bool),
      w.foldl (fun (s : ℕ × List ℕ) _ => (s.1 + 1, s.2 ++ [s.1])) (0, []) =
        (w.length, List.range w.length) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w b ih => simp [ih, List.range_succ]
  have hcnt : ProgramComputableOn (prodCode ea (prodCode (prodCode unaryEncodeNat
      (listCode unaryEncodeNat)) encodeBool)) unaryEncodeNat
      fun x : α × ((ℕ × List ℕ) × Bool) => x.2.1.1 := fst.comp (fst.comp snd)
  have h := foldlBits (start := fun _ => ((0 : ℕ), ([] : List ℕ)))
    (step := fun _ (s : ℕ × List ℕ) _ => (s.1 + 1, s.2 ++ [s.1]))
    hf.code (const _) (hcnt.unarySucc.prod ((snd.comp (fst.comp snd)).append hcnt.singleton))
    (2 * Bf + 1 + Bf * (2 * Bf + 1)) fun a i => by
      have hlen : ∀ n K, n ≤ K → (listCode unaryEncodeNat (List.range n)).length ≤ n *
          (2 * K + 1) := by
        intro n
        induction n with
        | zero => simp [listCode]
        | succ n ih =>
          intro K hK
          rw [List.range_succ, length_listCode_append, listCode, listCode, length_pairCode,
            Nat.add_mul]
          have := ih K (by omega)
          simp [unaryEncodeNat_eq_replicate]
          omega
      have hn := hBf a
      rw [key, prodCode, length_pairCode]
      generalize hm : (List.take i (unaryEncodeNat (f a))).length = m
      have hmle : m ≤ Bf.eval (ea a).length := by
        subst hm; simp [List.length_take]; omega
      have := hlen m _ hmle
      have := Nat.mul_le_mul_right (2 * Bf.eval (ea a).length + 1) hmle
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      simp [unaryEncodeNat_eq_replicate]
      omega
  refine (snd.comp h).congr fun a => ?_
  simp [key, unaryEncodeNat_eq_replicate]

/-- A number in unary, rewritten in binary. -/
theorem unaryToBinary {f : α → ℕ} (hf : ProgramComputableOn ea unaryEncodeNat f) :
    ProgramComputableOn ea encodeNat f := by
  obtain ⟨Bf, hBf⟩ := exists_length_le hf
  have key : ∀ w : List Bool,
      w.foldl (fun (s : List Bool) _ => binarySucc s) [] = encodeNat w.length := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w b ih => simp [ih, binarySucc_encodeNat]
  have hlen : ∀ w : List Bool,
      (w.foldl (fun (s : List Bool) _ => binarySucc s) []).length ≤ w.length := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w b ih =>
      have := length_binarySucc_le (w.foldl (fun (s : List Bool) _ => binarySucc s) [])
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      omega
  refine ofCode ((foldlBits (start := fun _ => ([] : List Bool))
    (step := fun _ s _ => binarySucc s) hf.code (const _)
    (programComputableOn_binarySucc.comp (fst.comp snd)) Bf fun a i => ?_).congr fun a => ?_)
  · have h₁ := hlen (List.take i (unaryEncodeNat (f a)))
    have h₂ := hBf a
    simp only [id_eq, List.length_take] at h₁ ⊢
    omega
  · simp [key, unaryEncodeNat_eq_replicate]

end ProgramComputableOn

end Canon.Complexity
