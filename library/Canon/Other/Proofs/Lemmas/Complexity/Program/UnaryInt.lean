import Canon.Other.Proofs.Lemmas.Complexity.Program.Data

/-!
# Programs on integers written in unary

An integer is written as its sign followed by its absolute value in unary. Sums, products, signs
and quotients of such integers are computed by programs; this is polynomial in the absolute values,
which is enough when those are polynomial in the size of an instance.

## Main results

* `Canon.Complexity.ProgramComputableOn.intAdd`, `intMul`, `intDiv`, `intNonpos`.
-/

namespace Canon.Complexity

open Computability

/-- The code of an integer in unary: the sign bit, set for negative numbers, then the absolute
value. -/
def unaryIntCode (z : ℤ) : List Bool :=
  decide (z < 0) :: unaryEncodeNat z.natAbs

/-- The code of an integer in unary has one bit more than its absolute value. -/
theorem length_unaryIntCode (z : ℤ) : (unaryIntCode z).length = z.natAbs + 1 := by
  simp [unaryIntCode, unaryEncodeNat_eq_replicate]

/-- The code of an integer in unary determines it. -/
theorem unaryIntCode_injective : Function.Injective unaryIntCode := by
  intro a b h
  simp only [unaryIntCode, List.cons.injEq, decide_eq_decide] at h
  have := congrArg List.length h.2
  simp only [unaryEncodeNat_eq_replicate, List.length_replicate] at this
  have := h.1
  omega

namespace ProgramComputableOn

variable {α : Type} {ea : α → List Bool}

/-- The quotient of two numbers in unary. -/
theorem unaryDiv {f g : α → ℕ} (hf : ProgramComputableOn ea unaryEncodeNat f)
    (hg : ProgramComputableOn ea unaryEncodeNat g) :
    ProgramComputableOn ea unaryEncodeNat fun a => f a / g a := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨m, hm⟩ := hF.exists_length_le
  have hfl : ∀ a, f a ≤ m.eval (ea a).length := fun a => by
    have := hm (ea a)
    rw [hF' a] at this
    simpa [unaryEncodeNat_eq_replicate] using this
  let step : α → ℕ × ℕ → Bool → ℕ × ℕ := fun a s _ =>
    (s.1 + 1, if decide (g a * (s.1 + 1) ≤ f a) then s.2 + 1 else s.2)
  have hloop : ∀ a (l : List Bool), 0 < g a → l.foldl (step a) (0, 0) =
      (l.length, min l.length (f a / g a)) := by
    intro a l hg0
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l b ih =>
      rw [List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, step, List.length_append, List.length_singleton,
        decide_eq_true_eq]
      have h := Nat.le_div_iff_mul_le hg0 (x := l.length + 1) (y := f a)
      rw [Nat.mul_comm] at h
      split_ifs with hc
      · have := h.2 hc
        rw [Prod.mk.injEq]
        exact ⟨rfl, by omega⟩
      · have : ¬ l.length + 1 ≤ f a / g a := fun h' => hc (h.1 h')
        rw [Prod.mk.injEq]
        exact ⟨rfl, by omega⟩
  have hcount : ∀ a (l : List Bool), (l.foldl (step a) (0, 0)).2 ≤ l.length ∧
      (l.foldl (step a) (0, 0)).1 = l.length := by
    intro a l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l b ih =>
      obtain ⟨ih2, ih1⟩ := ih
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
      generalize l.foldl (step a) (0, 0) = p at ih1 ih2 ⊢
      simp only [step]
      split_ifs <;> exact ⟨by omega, by omega⟩
  have hf' : ProgramComputableOn ea unaryEncodeNat f := ⟨F, hF, hF'⟩
  have h1 := fst (ea := unaryEncodeNat) (eb := unaryEncodeNat) |>.comp
    (fst.comp (snd (ea := ea) (eb := prodCode (prodCode unaryEncodeNat unaryEncodeNat) encodeBool)))
  have h2 := snd (ea := unaryEncodeNat) (eb := unaryEncodeNat) |>.comp
    (fst.comp (snd (ea := ea) (eb := prodCode (prodCode unaryEncodeNat unaryEncodeNat) encodeBool)))
  have hq := foldlBits (eb := prodCode unaryEncodeNat unaryEncodeNat) (start := fun _ => (0, 0))
    (step := step) hf'.code (const (0, 0))
    (h1.unarySucc.prod ((((hg.comp fst).unaryMul h1.unarySucc).unaryLE (hf'.comp fst)).ite
      h2.unarySucc h2))
    (3 * m + 1) fun a i => by
      obtain ⟨h2, h1⟩ := hcount a ((unaryEncodeNat (f a)).take i)
      have := hfl a
      simp only [prodCode, length_pairCode, unaryEncodeNat_eq_replicate, List.length_replicate,
        List.length_take, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one] at h1 h2 ⊢
      omega
  refine (((const 0).unaryLT hg).ite (snd.comp hq) (const 0)).congr fun a => ?_
  rcases Nat.eq_zero_or_pos (g a) with h | h
  · simp [h]
  · rw [if_pos (by simpa using h)]
    simp only [hloop a _ h, unaryEncodeNat_eq_replicate, List.length_replicate]
    exact min_eq_right (Nat.div_le_self _ _)

/-- The sign and the absolute value of an integer. -/
theorem intSignAbs {f : α → ℤ} (hf : ProgramComputableOn ea unaryIntCode f) :
    ProgramComputableOn ea encodeBool (fun a => decide (f a < 0)) ∧
      ProgramComputableOn ea unaryEncodeNat fun a => (f a).natAbs := by
  refine ⟨(programComputableOn_headD.comp hf.code).congr fun a => by simp [unaryIntCode],
    ofCode ((programComputableOn_tail.comp hf.code).congr fun a => by simp [unaryIntCode])⟩

/-- An integer from its absolute value and its sign. -/
theorem intMk {n : α → ℕ} {s : α → Bool} (hn : ProgramComputableOn ea unaryEncodeNat n)
    (hs : ProgramComputableOn ea encodeBool s) :
    ProgramComputableOn ea unaryIntCode fun a => if s a then -(n a : ℤ) else (n a : ℤ) :=
  ofCode ((consBit (hs.and ((const 0).unaryLT hn)) hn.code).congr fun a => by
    cases h : s a <;> simp [unaryIntCode])

/-- A natural number as an integer. -/
theorem intOfNat {n : α → ℕ} (hn : ProgramComputableOn ea unaryEncodeNat n) :
    ProgramComputableOn ea unaryIntCode fun a => (n a : ℤ) :=
  (hn.intMk (const false)).congr fun a => by simp

/-- The opposite of an integer. -/
theorem intNeg {f : α → ℤ} (hf : ProgramComputableOn ea unaryIntCode f) :
    ProgramComputableOn ea unaryIntCode fun a => -f a :=
  (hf.intSignAbs.2.intMk hf.intSignAbs.1.not).congr fun a => by
    rcases lt_or_ge (f a) 0 with h | h <;> simp [h, abs_of_neg, abs_of_nonneg, not_lt.2]

/-- The sum of two integers. -/
theorem intAdd {f g : α → ℤ} (hf : ProgramComputableOn ea unaryIntCode f)
    (hg : ProgramComputableOn ea unaryIntCode g) :
    ProgramComputableOn ea unaryIntCode fun a => f a + g a := by
  obtain ⟨hsf, haf⟩ := hf.intSignAbs
  obtain ⟨hsg, hag⟩ := hg.intSignAbs
  refine ((hsf.xor hsg).ite
    ((hag.unaryLE haf).ite ((haf.unarySub hag).intMk hsf) ((hag.unarySub haf).intMk hsg))
    ((haf.unaryAdd hag).intMk hsf)).congr fun a => ?_
  rcases lt_or_ge (f a) 0 with h | h <;> rcases lt_or_ge (g a) 0 with h' | h' <;>
    simp [h, h', not_lt.2, abs_of_neg, abs_of_nonneg] <;> (try split_ifs) <;> omega

/-- The product of two integers. -/
theorem intMul {f g : α → ℤ} (hf : ProgramComputableOn ea unaryIntCode f)
    (hg : ProgramComputableOn ea unaryIntCode g) :
    ProgramComputableOn ea unaryIntCode fun a => f a * g a := by
  obtain ⟨hsf, haf⟩ := hf.intSignAbs
  obtain ⟨hsg, hag⟩ := hg.intSignAbs
  refine ((haf.unaryMul hag).intMk (hsf.xor hsg)).congr fun a => ?_
  push_cast
  rcases lt_or_ge (f a) 0 with h | h <;> rcases lt_or_ge (g a) 0 with h' | h' <;>
    simp [h, h', not_lt.2, abs_of_neg, abs_of_nonneg]

/-- The quotient of an integer by a natural number, rounded down. -/
theorem intDiv {f : α → ℤ} {m : α → ℕ} (hf : ProgramComputableOn ea unaryIntCode f)
    (hm : ProgramComputableOn ea unaryEncodeNat m) :
    ProgramComputableOn ea unaryIntCode fun a => f a / (m a : ℤ) := by
  obtain ⟨hsf, haf⟩ := hf.intSignAbs
  refine (hsf.ite (((haf.unaryAdd (hm.unaryPred)).unaryDiv hm).intMk (const true))
    ((haf.unaryDiv hm).intOfNat)).congr fun a => ?_
  rcases Nat.eq_zero_or_pos (m a) with h0 | h0
  · simp [h0]
  rcases lt_or_ge (f a) 0 with h | h
  · rw [if_pos (by simpa using h), if_pos rfl]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, f a = -((k : ℤ) + 1) := ⟨(f a).natAbs - 1, by omega⟩
    have h1 : (f a).natAbs + (m a - 1) = k + m a := by omega
    rw [h1, Nat.add_div_right _ h0, hk, neg_add]
    push_cast
    rw [← Int.neg_add, show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring]
    obtain ⟨q, r, hr, hqr⟩ : ∃ q r : ℕ, r < m a ∧ k = m a * q + r :=
      ⟨k / m a, k % m a, Nat.mod_lt _ h0, (Nat.div_add_mod _ _).symm⟩
    have hd : k / m a = q := by
      rw [hqr, Nat.mul_add_div h0, Nat.div_eq_of_lt hr, add_zero]
    have hd' : (k : ℤ) / (m a : ℤ) = q := by
      rw [← Int.natCast_div, hd]
    rw [hd']
    symm
    rw [Int.ediv_eq_iff_of_pos (by exact_mod_cast h0)]
    subst hqr
    push_cast
    constructor <;> nlinarith
  · rw [if_neg (by simpa using h), Int.natCast_div, Int.natAbs_of_nonneg h]

/-- Whether an integer is at most zero. -/
theorem intNonpos {f : α → ℤ} (hf : ProgramComputableOn ea unaryIntCode f) :
    ProgramComputableOn ea encodeBool fun a => decide (f a ≤ 0) :=
  (hf.intSignAbs.1.or (hf.intSignAbs.2.unaryLE (const 0))).congr fun a => by
    rw [Bool.eq_iff_iff]
    simp
    omega

end ProgramComputableOn

end Canon.Complexity
