import Canon.Other.Proofs.Lemmas.Complexity.Program.Typed

/-!
# Programs on Booleans, words and unary numbers

Boolean operations, tests for equality of codes, a fold over the bits of a word, and the arithmetic
of numbers written in unary.

## Main results

* `Canon.Complexity.ProgramComputableOn.foldlBits`: a fold over the bits of a computed word.
* `Canon.Complexity.ProgramComputableOn.decideEq`: equality of two computed values.
* `Canon.Complexity.ProgramComputableOn.unaryAdd`, `unarySub`, `unaryMul`, `unaryLE`.
-/

namespace Canon.Complexity

open Computability

variable {α β γ δ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}

/-- Whether a word is empty is program computable. -/
theorem programComputableOn_isEmpty :
    ProgramComputableOn id encodeBool (List.isEmpty : List Bool → Bool) :=
  ⟨_, (ProgramComputable.id.pair (.const [])).ite (.const [false]) (.const [true]), fun l => by
    cases l <;> simp [pairCode, encodeBool, List.isEmpty]⟩

/-- The first bit of a word, with a default, is program computable. -/
theorem programComputableOn_headD :
    ProgramComputableOn id encodeBool (fun l : List Bool => l.headD false) :=
  ⟨_, ProgramComputable.id.ite (.const [true]) (.const [false]), fun l => by
    rcases l with _ | ⟨_ | _, l⟩ <;> simp [encodeBool]⟩

/-- Dropping the first bit is program computable. -/
theorem programComputableOn_tail : ProgramComputableOn id id (List.tail : List Bool → List Bool) :=
  ProgramComputable.tail.on

namespace ProgramComputableOn

/-- The code of a computed value, as a word. -/
theorem code {f : α → β} (hf : ProgramComputableOn ea eb f) :
    ProgramComputableOn ea id fun a => eb (f a) :=
  hf

/-- A value whose code is computed as a word. -/
theorem ofCode {f : α → β} (hf : ProgramComputableOn ea id fun a => eb (f a)) :
    ProgramComputableOn ea eb f :=
  hf

/-- Negation. -/
theorem not {f : α → Bool} (hf : ProgramComputableOn ea encodeBool f) :
    ProgramComputableOn ea encodeBool fun a => !(f a) :=
  (hf.ite (const false) (const true)).congr fun a => by cases f a <;> rfl

/-- Conjunction. -/
theorem and {f g : α → Bool} (hf : ProgramComputableOn ea encodeBool f)
    (hg : ProgramComputableOn ea encodeBool g) :
    ProgramComputableOn ea encodeBool fun a => f a && g a :=
  (hf.ite hg (const false)).congr fun a => by cases f a <;> rfl

/-- Disjunction. -/
theorem or {f g : α → Bool} (hf : ProgramComputableOn ea encodeBool f)
    (hg : ProgramComputableOn ea encodeBool g) :
    ProgramComputableOn ea encodeBool fun a => f a || g a :=
  (hf.ite (const true) hg).congr fun a => by cases f a <;> rfl

/-- Exclusive or. -/
theorem xor {f g : α → Bool} (hf : ProgramComputableOn ea encodeBool f)
    (hg : ProgramComputableOn ea encodeBool g) :
    ProgramComputableOn ea encodeBool fun a => f a ^^ g a :=
  (hf.ite hg.not hg).congr fun a => by cases f a <;> simp

/-- A bit in front of a computed word. -/
theorem consBit {f : α → Bool} {g : α → List Bool} (hf : ProgramComputableOn ea encodeBool f)
    (hg : ProgramComputableOn ea id g) : ProgramComputableOn ea id fun a => f a :: g a :=
  (hf.ite ((ProgramComputable.cons true).on.comp hg)
    ((ProgramComputable.cons false).on.comp hg)).congr fun a => by cases f a <;> rfl

/-- The concatenation of two computed words. -/
theorem appendBits {f g : α → List Bool} (hf : ProgramComputableOn ea id f)
    (hg : ProgramComputableOn ea id g) : ProgramComputableOn ea id fun a => f a ++ g a :=
  let ⟨F, hF, hF'⟩ := hf
  let ⟨G, hG, hG'⟩ := hg
  ⟨_, hF.append hG, fun a => by rw [hF', hG']; rfl⟩

/-- A fold over the bits of a computed word, in a context, when the accumulator stays polynomially
long along the word. -/
theorem foldlBits {word : α → List Bool} {start : α → β} {step : α → β → Bool → β}
    (hword : ProgramComputableOn ea id word) (hstart : ProgramComputableOn ea eb start)
    (hstep : ProgramComputableOn (prodCode ea (prodCode eb encodeBool)) eb
      fun x => step x.1 x.2.1 x.2.2)
    (B : Polynomial ℕ)
    (hB : ∀ a i, (eb (((word a).take i).foldl (step a) (start a))).length ≤
      B.eval (ea a).length) :
    ProgramComputableOn ea eb fun a => (word a).foldl (step a) (start a) := by
  let f : α × (List Bool × β) → α × (List Bool × β) := fun s =>
    if s.2.1.isEmpty then s else (s.1, (s.2.1.tail, step s.1 s.2.2 (s.2.1.headD false)))
  have hrest : ProgramComputableOn (prodCode ea (prodCode id eb)) id
      fun s : α × (List Bool × β) => s.2.1 := fst.comp snd
  have hf : ProgramComputableOn (prodCode ea (prodCode id eb)) (prodCode ea (prodCode id eb)) f :=
    (programComputableOn_isEmpty.comp hrest).ite .id
      (fst.prod ((programComputableOn_tail.comp hrest).prod (hstep.comp
        (fst.prod ((snd.comp snd).prod (programComputableOn_headD.comp hrest))))))
  obtain ⟨m, hm⟩ : ∃ m : Polynomial ℕ, ∀ a, (word a).length ≤ m.eval (ea a).length := by
    obtain ⟨W, hW, hW'⟩ := hword
    obtain ⟨m, hm⟩ := hW.exists_length_le
    exact ⟨m, fun a => by
      have := hm (ea a)
      rw [hW' a] at this
      simpa using this⟩
  have key : ∀ a i, f^[i] (a, (word a, start a)) =
      (a, ((word a).drop i, ((word a).take i).foldl (step a) (start a))) := by
    intro a i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      rcases Nat.lt_or_ge i (word a).length with h | h
      · rw [List.take_succ_eq_append_getElem h, List.foldl_append, List.drop_eq_getElem_cons h]
        simp [f, Nat.not_le.2 h, List.getElem?_eq_getElem h]
      · simp [f, List.drop_eq_nil_of_le h, List.take_of_length_le h,
          List.take_of_length_le (show (word a).length ≤ i + 1 by omega),
          List.drop_eq_nil_of_le (show (word a).length ≤ i + 1 by omega)]
  refine ((snd.comp snd).comp (iterateFrom hf (ProgramComputableOn.id.prod (hword.prod hstart))
    hword (2 * Polynomial.X + 2 * m + B + 2) fun a i _ => ?_)).congr fun a => ?_
  · rw [key]
    simp only [prodCode, length_pairCode, id_eq, List.length_drop, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    have := hB a i
    have := hm a
    omega
  · simp [key]

/-- The reversal of a computed word. -/
theorem reverseBits {word : α → List Bool} (hword : ProgramComputableOn ea id word) :
    ProgramComputableOn ea id fun a => (word a).reverse := by
  obtain ⟨W, hW, hW'⟩ := hword
  obtain ⟨m, hm⟩ := hW.exists_length_le
  have key : ∀ (l acc : List Bool), l.foldl (fun acc b => b :: acc) acc = l.reverse ++ acc := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => simp [ih]
  refine (foldlBits (eb := _root_.id) (start := fun _ => ([] : List Bool))
    (step := fun _ acc b => b :: acc) ⟨W, hW, hW'⟩ (const [])
    (consBit (snd.comp snd) (fst.comp snd)) m fun a i => ?_).congr fun a => ?_
  · have := hm (ea a)
    rw [hW' a] at this
    rw [key]
    simp at this ⊢
    omega
  · rw [key]
    simp

/-- Whether two computed values are equal, for an injective code. -/
theorem decideEq [DecidableEq β] {f g : α → β} (hb : Function.Injective eb)
    (hf : ProgramComputableOn ea eb f) (hg : ProgramComputableOn ea eb g) :
    ProgramComputableOn ea encodeBool fun a => decide (f a = g a) := by
  obtain ⟨G, hG, hG'⟩ := hg
  obtain ⟨m, hm⟩ := hG.exists_length_le
  let step : List Bool × Bool → Bool → List Bool × Bool := fun s b =>
    (s.1.tail, s.2 && !s.1.isEmpty && !(s.1.headD false ^^ b))
  have hlen : ∀ (u v : List Bool) (ok : Bool), (u.foldl step (v, ok)).1 = v.drop u.length ∧
      ((u.foldl step (v, ok)).2 = true ↔ ok = true ∧ u <+: v) := by
    intro u
    induction u with
    | nil => simp
    | cons b u ih =>
      intro v ok
      obtain ⟨h₁, h₂⟩ := ih v.tail (ok && !v.isEmpty && !(v.headD false ^^ b))
      refine ⟨?_, ?_⟩
      · rw [List.foldl_cons, List.length_cons, ← List.drop_tail]
        exact h₁
      · rw [List.foldl_cons, h₂]
        rcases v with _ | ⟨c, v⟩
        · simp
        · cases b <;> cases c <;> simp [List.cons_prefix_cons]
  have h : ProgramComputableOn ea encodeBool fun a =>
      ((eb (f a)).foldl step (eb (g a), true)).2 &&
        ((eb (f a)).foldl step (eb (g a), true)).1.isEmpty := by
    have hfold := foldlBits (ea := ea) (eb := prodCode _root_.id encodeBool)
      (word := fun a => eb (f a)) (start := fun a => (eb (g a), true))
      (step := fun _ => step) hf.code ((code ⟨G, hG, hG'⟩).prod (const true))
      (((programComputableOn_tail.comp (fst.comp (fst.comp snd))).prod
        (((snd.comp (fst.comp snd)).and
          (programComputableOn_isEmpty.comp (fst.comp (fst.comp snd))).not).and
          ((programComputableOn_headD.comp (fst.comp (fst.comp snd))).xor (snd.comp snd)).not)))
      (2 * m + 2) fun a i => by
        have := hm (ea a)
        rw [hG' a] at this
        simp only [prodCode, length_pairCode, (hlen _ _ _).1, id_eq, List.length_drop,
          encodeBool, List.pure_def, List.length_singleton, Polynomial.eval_add,
              Polynomial.eval_mul,
          Polynomial.eval_ofNat]
        omega
    exact (snd.comp hfold).and (programComputableOn_isEmpty.comp (fst.comp hfold))
  refine h.congr fun a => Bool.eq_iff_iff.2 ?_
  obtain ⟨h₁, h₂⟩ := hlen (eb (f a)) (eb (g a)) true
  rw [Bool.and_eq_true, h₂, h₁, List.isEmpty_iff, List.drop_eq_nil_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨-, hp⟩, hle⟩
    exact hb (hp.eq_of_length (le_antisymm hp.length_le hle))
  · rintro e
    rw [e]
    exact ⟨⟨rfl, List.prefix_refl _⟩, le_rfl⟩

end ProgramComputableOn

/-- Dropping the first bit again and again drops the first bits. -/
theorem iterate_tail (n : ℕ) (l : List Bool) : List.tail^[n] l = l.drop n := by
  induction n generalizing l with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, List.drop_tail]

namespace ProgramComputableOn

/-- The successor of a unary number. -/
theorem unarySucc {f : α → ℕ} (hf : ProgramComputableOn ea unaryEncodeNat f) :
    ProgramComputableOn ea unaryEncodeNat fun a => f a + 1 :=
  (ProgramComputable.cons true).on.comp hf.code

/-- The predecessor of a unary number. -/
theorem unaryPred {f : α → ℕ} (hf : ProgramComputableOn ea unaryEncodeNat f) :
    ProgramComputableOn ea unaryEncodeNat fun a => f a - 1 := by
  obtain ⟨F, hF, hF'⟩ := hf
  refine ⟨_, ProgramComputable.tail.comp hF, fun a => ?_⟩
  change (F (ea a)).tail = unaryEncodeNat (f a - 1)
  rw [hF']
  cases f a <;> rfl

/-- The sum of two unary numbers. -/
theorem unaryAdd {f g : α → ℕ} (hf : ProgramComputableOn ea unaryEncodeNat f)
    (hg : ProgramComputableOn ea unaryEncodeNat g) :
    ProgramComputableOn ea unaryEncodeNat fun a => f a + g a :=
  ofCode ((hf.code.appendBits hg.code).congr fun a => by
    simp only [unaryEncodeNat_eq_replicate, List.replicate_append_replicate])

/-- The number of bits of a computed word, in unary. -/
theorem unaryLength {word : α → List Bool} (hword : ProgramComputableOn ea id word) :
    ProgramComputableOn ea unaryEncodeNat fun a => (word a).length := by
  obtain ⟨W, hW, hW'⟩ := hword
  obtain ⟨m, hm⟩ := hW.exists_length_le
  have key : ∀ (l : List Bool) (c : ℕ), l.foldl (fun c _ => c + 1) c = c + l.length := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => simp [ih]; omega
  refine (foldlBits (eb := unaryEncodeNat) (step := fun _ c _ => c + 1) (start := fun _ => 0)
    ⟨W, hW, hW'⟩ (const 0) (unarySucc (fst.comp snd)) m fun a i => ?_).congr fun a => ?_
  · have := hm (ea a)
    rw [hW' a] at this
    rw [key]
    simp [unaryEncodeNat_eq_replicate] at this ⊢
    omega
  · rw [key]
    simp

/-- A computed word without its first bits, their number given in unary. -/
theorem dropBits {f : α → ℕ} {word : α → List Bool} (hword : ProgramComputableOn ea id word)
    (hf : ProgramComputableOn ea unaryEncodeNat f) :
    ProgramComputableOn ea id fun a => (word a).drop (f a) := by
  obtain ⟨W, hW, hW'⟩ := hword
  obtain ⟨m, hm⟩ := hW.exists_length_le
  refine (iterateFrom programComputableOn_tail ⟨W, hW, hW'⟩ hf.code m fun a i _ => ?_).congr
    fun a => ?_
  · have := hm (ea a)
    rw [hW' a] at this
    rw [iterate_tail]
    simp at this ⊢
    omega
  · simp [unaryEncodeNat_eq_replicate, iterate_tail]

/-- The truncated difference of two unary numbers. -/
theorem unarySub {f g : α → ℕ} (hf : ProgramComputableOn ea unaryEncodeNat f)
    (hg : ProgramComputableOn ea unaryEncodeNat g) :
    ProgramComputableOn ea unaryEncodeNat fun a => f a - g a :=
  ofCode ((hf.code.dropBits hg).congr fun a => by simp [unaryEncodeNat_eq_replicate])

/-- The comparison of two unary numbers. -/
theorem unaryLE {f g : α → ℕ} (hf : ProgramComputableOn ea unaryEncodeNat f)
    (hg : ProgramComputableOn ea unaryEncodeNat g) :
    ProgramComputableOn ea encodeBool fun a => decide (f a ≤ g a) :=
  (programComputableOn_isEmpty.comp (hf.unarySub hg).code).congr fun a => by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, unaryEncodeNat_eq_replicate]
    simp
    omega

/-- The strict comparison of two unary numbers. -/
theorem unaryLT {f g : α → ℕ} (hf : ProgramComputableOn ea unaryEncodeNat f)
    (hg : ProgramComputableOn ea unaryEncodeNat g) :
    ProgramComputableOn ea encodeBool fun a => decide (f a < g a) :=
  (hg.unaryLE hf).not.congr fun a => by
    rw [Bool.eq_iff_iff]
    simp

/-- The product of two unary numbers. -/
theorem unaryMul {f g : α → ℕ} (hf : ProgramComputableOn ea unaryEncodeNat f)
    (hg : ProgramComputableOn ea unaryEncodeNat g) :
    ProgramComputableOn ea unaryEncodeNat fun a => f a * g a := by
  obtain ⟨G, hG, hG'⟩ := hg
  obtain ⟨m, hm⟩ := hG.exists_length_le
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨m', hm'⟩ := hF.exists_length_le
  have key : ∀ (l : List Bool) (c d : ℕ), l.foldl (fun c _ => c + d) c = c + l.length * d := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => intro c d; simp [ih, Nat.add_mul]; omega
  refine (foldlBits (eb := unaryEncodeNat) (start := fun _ => 0) (step := fun a c _ => c + g a)
    (code ⟨F, hF, hF'⟩) (const 0) (unaryAdd (fst.comp snd) (comp ⟨G, hG, hG'⟩ fst))
    (m' * m) fun a i => ?_).congr fun a => ?_
  · have h := hm (ea a)
    rw [hG' a] at h
    have h' := hm' (ea a)
    rw [hF' a] at h'
    simp only [key, Polynomial.eval_mul]
    simp [unaryEncodeNat_eq_replicate] at h h' ⊢
    exact Nat.mul_le_mul (le_trans (min_le_right _ _) h') h
  · rw [key]
    simp [unaryEncodeNat_eq_replicate]

end ProgramComputableOn

end Canon.Complexity
