/-
Tables composed by structural recursors, for evaluation in the kernel.
-/
import Canon.Lemmas.StableMappingClass.Torelli.WordTable

/-!
# Tables in the kernel

The kernel evaluates the recursor `List.rec` several times faster than definitions by structural
recursion.  Here substitution, composition, products and the test of equality of tables are given
by recursors and are shown equal to those of `WordTable`.

## Main results

* `StableMappingClass.WordTable.composeRec_eq`, `programRec_eq`, `blockEntry_eq`, `tableEq_iff`
-/

noncomputable section

namespace StableMappingClass.WordTable

/-- The table with the image of each letter: of the generator, then of its inverse. -/
def letterImages (t : List (List ℕ)) : List (List ℕ) :=
  List.rec [] (fun a _ r => a :: invWord a :: r) t

/-- The entry at a place, `d` beyond the end. -/
def walkRec {α : Type*} (d : α) (l : List α) : ℕ → α :=
  List.rec (fun _ => d) (fun a _ r i => Bool.rec (r (i - 1)) a (Nat.beq i 0)) l

/-- The entry at a place of a list that is cut into blocks of sixteen. -/
def blockEntry {α : Type*} (d : α) (bs : List (List α)) (i : ℕ) : α :=
  walkRec d (walkRec [] bs (i / 16)) (i % 16)

/-- Puts a letter before a word, cancelling if possible. -/
def consRec (c : ℕ) (w : List ℕ) : List ℕ :=
  List.rec [c] (fun d v _ =>
    Bool.rec (c :: d :: v) v (Nat.beq (Bool.rec (c - 1) (c + 1) (Nat.beq (c % 2) 0)) d)) w

/-- The reduced product of two words. -/
def catRec (u v : List ℕ) : List ℕ := List.rec v (fun a _ r => consRec a r) u

/-- Substitution into a word of the images of the letters. -/
def substRec (d : List (List ℕ)) (w : List ℕ) : List ℕ :=
  List.rec [] (fun c _ r => catRec (walkRec [] d c) r) w

/-- The table of a composition. -/
def composeRec (t s : List (List ℕ)) : List (List ℕ) :=
  List.rec [] (fun a _ r => substRec (letterImages t) a :: r) s

/-- The table of a product of tabled automorphisms given by their places. -/
def programRec (n : ℕ) (ts : List (List (List ℕ))) (l : List ℕ) : List (List ℕ) :=
  List.rec (idTable n) (fun i _ r => composeRec (walkRec (idTable n) ts i) r) l

/-- Equality of words. -/
def wordEq : List ℕ → List ℕ → Bool := fun u =>
  List.rec (fun v => List.rec true (fun _ _ _ => false) v)
    (fun a _ r v => List.rec false (fun b v' _ => Bool.rec false (r v') (Nat.beq a b)) v) u

/-- Equality of tables. -/
def tableEq : List (List ℕ) → List (List ℕ) → Bool := fun u =>
  List.rec (fun v => List.rec true (fun _ _ _ => false) v)
    (fun a _ r v => List.rec false (fun b v' _ => Bool.rec false (r v') (wordEq a b)) v) u

/-- The entry is the entry. -/
theorem walkRec_eq {α : Type*} (d : α) (l : List α) (i : ℕ) : walkRec d l i = l.getD i d := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- In blocks of sixteen, the last perhaps shorter, the entry is that of the joined list. -/
theorem blockEntry_eq {α : Type*} (d : α) :
    ∀ (bs : List (List α)), (∀ b ∈ bs.dropLast, b.length = 16) → (∀ b ∈ bs, b.length ≤ 16) →
      ∀ i, blockEntry d bs i = bs.flatten.getD i d
  | [], _, _, i => by simp [blockEntry, walkRec_eq]
  | b :: bs, h, h', i => by
    have hb := h' b List.mem_cons_self
    by_cases hi : i < 16
    · simp only [blockEntry, walkRec_eq, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      by_cases hi' : i < b.length
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi', hi']
      · rcases bs with - | ⟨c, bs⟩
        · simp [List.getD_eq_getElem?_getD]
        · exact absurd (h b (by simp)) (by omega)
    · rcases bs with - | ⟨c, bs⟩
      · simp [blockEntry, walkRec_eq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show b.length ≤ i by omega),
          List.getElem?_eq_none (show [b].length ≤ i / 16 by simp; omega)]
      · have hlen := h b (by simp)
        have ih := blockEntry_eq d (c :: bs) (fun x hx => h x (by simp [hx]))
          (fun x hx => h' x (List.mem_cons_of_mem _ hx)) (i - 16)
        obtain ⟨q, rfl⟩ : ∃ q, i = q + 16 := ⟨i - 16, by omega⟩
        simp only [Nat.add_sub_cancel] at ih
        have e₁ : (q + 16) / 16 = q / 16 + 1 := by omega
        have e₂ : (q + 16) % 16 = q % 16 := by omega
        rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by omega), hlen,
          Nat.add_sub_cancel, ← ih]
        simp only [blockEntry, e₁, e₂, walkRec_eq, List.getD_cons_succ]

/-- The images of the letters are the images. -/
theorem walkRec_letterImages (t : List (List ℕ)) (c : ℕ) :
    walkRec [] (letterImages t) c = image t c := by
  rw [walkRec_eq]
  induction t generalizing c with
  | nil => simp [letterImages, image, invWord]
  | cons a t ih =>
    rcases c with - | _ | c
    · simp [letterImages, image]
    · simp [letterImages, image]
    · have h : image (a :: t) (c + 2) = image t c := by
        simp [image, List.getD_eq_getElem?_getD]
      rw [h, ← ih]
      simp [letterImages, List.getD_eq_getElem?_getD]

/-- The two ways of putting a letter before a word agree. -/
theorem consRec_eq (c : ℕ) (w : List ℕ) : consRec c w = consReduced c w := by
  cases w with
  | nil => rfl
  | cons d w =>
    have hf : (Bool.rec (c - 1) (c + 1) (Nat.beq (c % 2) 0) : ℕ) = flip c := by
      unfold flip
      rcases Nat.mod_two_eq_zero_or_one c with h | h
      · simp [h]
      · rw [h, if_neg (by omega)]
        rfl
    simp only [consRec, consReduced, hf]
    by_cases h : flip c = d
    · simp [h]
    · simp [h, Bool.eq_false_iff.2 (mt Nat.eq_of_beq_eq_true h)]

/-- The two products of words agree. -/
theorem catRec_eq (u v : List ℕ) : catRec u v = cat u v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [cat, List.foldr_cons, ← cat, ← ih, ← consRec_eq]
    rfl

/-- Substitution is substitution. -/
theorem substRec_eq (t : List (List ℕ)) (w : List ℕ) :
    substRec (letterImages t) w = subst t w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [subst, List.foldr_cons, ← subst, ← ih, ← catRec_eq, ← walkRec_letterImages]
    rfl

/-- Composition is composition. -/
theorem composeRec_eq (t s : List (List ℕ)) : composeRec t s = comp t s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [comp, List.map_cons, ← comp, ← ih, ← substRec_eq]
    rfl

/-- The table of a product is that table. -/
theorem programRec_eq (n : ℕ) (ts : List (List (List ℕ))) (l : List ℕ) :
    programRec n ts l = programTable n ts l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [programTable, ← ih, ← composeRec_eq, ← walkRec_eq]
    rfl

/-- Equal words and no others pass the test. -/
theorem wordEq_iff (u v : List ℕ) : wordEq u v = true ↔ u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [wordEq]
  | cons a u ih =>
    cases v with
    | nil => simp [wordEq]
    | cons b v =>
      have h : wordEq (a :: u) (b :: v) = (Nat.beq a b && wordEq u v) := by
        show (Bool.rec false (wordEq u v) (Nat.beq a b) : Bool) = _
        cases Nat.beq a b <;> rfl
      simp [h, ih, Nat.beq_eq]

/-- Equal tables and no others pass the test. -/
theorem tableEq_iff (u v : List (List ℕ)) : tableEq u v = true ↔ u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [tableEq]
  | cons a u ih =>
    cases v with
    | nil => simp [tableEq]
    | cons b v =>
      have h : tableEq (a :: u) (b :: v) = (wordEq a b && tableEq u v) := by
        show (Bool.rec false (tableEq u v) (wordEq a b) : Bool) = _
        cases wordEq a b <;> rfl
      simp [h, ih, wordEq_iff]

end StableMappingClass.WordTable
