import Canon.Other.Proofs.Lemmas.Complexity.DiagramEncoding
import Canon.Other.Proofs.Lemmas.Complexity.Program.Arith
import Mathlib.Data.Nat.GCD.Basic

/-!
# Multiplication, division and greatest common divisors by programs

Numbers in binary are multiplied by doubling and adding, divided by the long division and their
greatest common divisor is found by Euclid's algorithm, all at polynomial cost in the codes.

## Main results

* `Canon.Complexity.programComputableOn_natMul`, `programComputableOn_natDivMod`,
  `programComputableOn_natGcd`.
-/

namespace Canon.Complexity

open Computability

variable {α : Type} {ea : α → List Bool}

/-- A number below a power of two has a short code. -/
theorem length_encodeNat_le {n k : ℕ} (h : n < 2 ^ k) : (encodeNat n).length ≤ k := by
  rw [length_encodeNat]
  exact Nat.size_le.2 h

/-- A code has as many bits as are needed for its number. -/
theorem lt_two_pow_length_encodeNat (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  rw [length_encodeNat]
  exact Nat.lt_size_self n

namespace ProgramComputableOn

/-- The sum of two computed numbers. -/
theorem natAdd {f g : α → ℕ} (hf : ProgramComputableOn ea encodeNat f)
    (hg : ProgramComputableOn ea encodeNat g) :
    ProgramComputableOn ea encodeNat fun a => f a + g a :=
  comp (f := fun a => (f a, g a)) programComputableOn_natAdd (hf.prod hg)

/-- The truncated difference of two computed numbers. -/
theorem natSub {f g : α → ℕ} (hf : ProgramComputableOn ea encodeNat f)
    (hg : ProgramComputableOn ea encodeNat g) :
    ProgramComputableOn ea encodeNat fun a => f a - g a :=
  comp (f := fun a => (f a, g a)) programComputableOn_natSub (hf.prod hg)

/-- The comparison of two computed numbers. -/
theorem natLt {f g : α → ℕ} (hf : ProgramComputableOn ea encodeNat f)
    (hg : ProgramComputableOn ea encodeNat g) :
    ProgramComputableOn ea encodeBool fun a => decide (f a < g a) :=
  comp (f := fun a => (f a, g a)) programComputableOn_natLt (hf.prod hg)

/-- A computed bit below a computed number. -/
theorem natBitCons {b : α → Bool} {f : α → ℕ} (hb : ProgramComputableOn ea encodeBool b)
    (hf : ProgramComputableOn ea encodeNat f) :
    ProgramComputableOn ea encodeNat fun a => (if b a then 1 else 0) + 2 * f a :=
  comp (f := fun a => (b a, f a)) programComputableOn_natBitCons (hb.prod hf)

end ProgramComputableOn

/-- One step of multiplying: the first number is halved, the second doubled. -/
def mulStep (s : ℕ × (ℕ × ℕ)) : ℕ × (ℕ × ℕ) :=
  (s.1 / 2, 2 * s.2.1, if s.1 % 2 = 1 then s.2.2 + s.2.1 else s.2.2)

/-- The product of two numbers. -/
theorem programComputableOn_natMul :
    ProgramComputableOn natPairCode encodeNat fun p => p.1 * p.2 := by
  let es : ℕ × (ℕ × ℕ) → List Bool := prodCode encodeNat natPairCode
  have hx : ProgramComputableOn es encodeNat fun s => s.2.1 :=
    ProgramComputableOn.fst.comp .snd
  have hacc : ProgramComputableOn es encodeNat fun s => s.2.2 :=
    ProgramComputableOn.snd.comp .snd
  have hdouble : ProgramComputableOn es encodeNat fun s => 2 * s.2.1 :=
    ((ProgramComputableOn.const (b := false)).natBitCons hx).congr fun s => by simp
  have hstep : ProgramComputableOn es es mulStep :=
    ((programComputableOn_natHalf.comp .fst).prod (hdouble.prod
      ((programComputableOn_natOdd.comp .fst).ite (hacc.natAdd hx) hacc))).congr fun s => by
        simp [mulStep]
  have inv : ∀ (a b i : ℕ), let s := mulStep^[i] (a, b, 0)
      s.1 = a / 2 ^ i ∧ s.2.1 = 2 ^ i * b ∧ s.2.2 = a % 2 ^ i * b := by
    intro a b i
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h₁, h₂, h₃⟩ := ih
      simp only [mulStep, h₁, h₂, h₃]
      refine ⟨by rw [Nat.div_div_eq_div_mul, pow_succ], by ring, ?_⟩
      rw [pow_succ, Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with e | e <;> simp [e] <;> ring
  refine (((ProgramComputableOn.snd.comp .snd).comp (hstep.iterateFrom
    (start := fun p : ℕ × ℕ => (p.1, p.2, 0))
    (ProgramComputableOn.fst.prod (ProgramComputableOn.snd.prod (.const 0)))
    (programComputableOn_encodeNat.comp .fst) (8 * Polynomial.X + 8) fun p i hi => ?_))).congr
    fun p => ?_
  · obtain ⟨h₁, h₂, h₃⟩ := inv p.1 p.2 i
    have ha := lt_two_pow_length_encodeNat p.1
    have hb := lt_two_pow_length_encodeNat p.2
    have e₁ : (encodeNat (p.1 / 2 ^ i)).length ≤ (encodeNat p.1).length :=
      length_encodeNat_le ((Nat.div_le_self _ _).trans_lt ha)
    have hlt : ∀ c, c ≤ 2 ^ i →
        (encodeNat (c * p.2)).length ≤ i + (encodeNat p.2).length := fun c hc =>
      length_encodeNat_le (by
        rw [pow_add]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hc)
          (Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos i)))
    have e₂ := hlt _ le_rfl
    have e₃ := hlt _ (Nat.mod_lt p.1 (Nat.two_pow_pos i)).le
    simp only [es, natPairCode, prodCode, length_pairCode, h₁, h₂, h₃] at hi ⊢
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  · obtain ⟨-, -, h₃⟩ := inv p.1 p.2 (encodeNat p.1).length
    rw [h₃, Nat.mod_eq_of_lt (lt_two_pow_length_encodeNat p.1)]

/-- The product of two computed numbers. -/
theorem ProgramComputableOn.natMul {f g : α → ℕ} (hf : ProgramComputableOn ea encodeNat f)
    (hg : ProgramComputableOn ea encodeNat g) :
    ProgramComputableOn ea encodeNat fun a => f a * g a :=
  comp (f := fun a => (f a, g a)) programComputableOn_natMul (hf.prod hg)

/-- One step of long division by `d`: the quotient and the remainder, a bit coming down. -/
def divStep (d : ℕ) (s : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  if (if b then 1 else 0) + 2 * s.2 < d then (2 * s.1, (if b then 1 else 0) + 2 * s.2)
  else (1 + 2 * s.1, (if b then 1 else 0) + 2 * s.2 - d)

/-- Long division along a word, highest bit first. -/
theorem foldl_divStep (d : ℕ) (hd : 0 < d) : ∀ (l : List Bool) (q r : ℕ), r < d →
    let t := l.foldl (divStep d) (q, r)
    d * t.1 + t.2 = 2 ^ l.length * (d * q + r) + binaryValue l.reverse ∧ t.2 < d
  | [], q, r, hr => by simp [binaryValue, hr]
  | b :: l, q, r, hr => by
    have hb : (if b then 1 else 0) + 2 * r < 2 * d := by split <;> omega
    have e : binaryValue (b :: l).reverse =
        binaryValue l.reverse + 2 ^ l.length * (if b then 1 else 0) := by
      simp [binaryValue_append, binaryValue]
    simp only [List.foldl_cons, divStep]
    by_cases h : (if b then 1 else 0) + 2 * r < d
    · rw [if_pos h]
      obtain ⟨h₁, h₂⟩ := foldl_divStep d hd l (2 * q) _ h
      refine ⟨?_, h₂⟩
      rw [h₁, e, List.length_cons, pow_succ]
      ring
    · rw [if_neg h]
      obtain ⟨h₁, h₂⟩ := foldl_divStep d hd l (1 + 2 * q)
        ((if b then 1 else 0) + 2 * r - d) (by omega)
      refine ⟨?_, h₂⟩
      rw [h₁, e, List.length_cons, pow_succ]
      zify [Nat.le_of_not_lt h]
      ring

/-- Along any word, quotient and remainder stay as short as the word and the remainder start. -/
theorem foldl_divStep_lt (d : ℕ) : ∀ (l : List Bool) (q r k : ℕ), q < 2 ^ k → r < 2 ^ k →
    (l.foldl (divStep d) (q, r)).1 < 2 ^ (l.length + k) ∧
      (l.foldl (divStep d) (q, r)).2 < 2 ^ (l.length + k)
  | [], q, r, k, hq, hr => by simpa using And.intro hq hr
  | b :: l, q, r, k, hq, hr => by
    rw [List.foldl_cons, List.length_cons, show l.length + 1 + k = l.length + (k + 1) by omega]
    have h₁ : (if b then 1 else 0) + 2 * r < 2 ^ (k + 1) := by
      rw [pow_succ]; split <;> omega
    have h₂ : 1 + 2 * q < 2 ^ (k + 1) := by rw [pow_succ]; omega
    simp only [divStep]
    by_cases h : (if b then 1 else 0) + 2 * r < d <;> simp only [h, if_true,
        if_false] <;> exact foldl_divStep_lt d l _ _ _ (by omega) (by omega)

/-- Quotient and remainder; by zero, the number itself is the remainder. -/
theorem programComputableOn_natDivMod :
    ProgramComputableOn natPairCode natPairCode fun p => (p.1 / p.2, p.1 % p.2) := by
  let es : (ℕ × ℕ) × ((ℕ × ℕ) × Bool) → List Bool :=
    prodCode natPairCode (prodCode natPairCode encodeBool)
  have hd : ProgramComputableOn es encodeNat fun x => x.1.2 :=
    ProgramComputableOn.snd.comp .fst
  have hq : ProgramComputableOn es encodeNat fun x => x.2.1.1 :=
    ProgramComputableOn.fst.comp (ProgramComputableOn.fst.comp .snd)
  have hr : ProgramComputableOn es encodeNat fun x => (if x.2.2 then 1 else 0) + 2 * x.2.1.2 :=
    (ProgramComputableOn.snd.comp .snd).natBitCons
      (ProgramComputableOn.snd.comp (ProgramComputableOn.fst.comp .snd))
  have hstep : ProgramComputableOn es natPairCode fun x => divStep x.1.2 x.2.1 x.2.2 :=
    ((hr.natLt hd).ite (((ProgramComputableOn.const false).natBitCons hq).prod hr)
      (((ProgramComputableOn.const true).natBitCons hq).prod (hr.natSub hd))).congr fun x => by
        simp [divStep]
  have hword : ProgramComputableOn natPairCode id fun p => (encodeNat p.1).reverse :=
    (programComputableOn_encodeNat.comp .fst).reverseBits
  have hloop := ProgramComputableOn.foldlBits (start := fun _ : ℕ × ℕ => ((0, 0) : ℕ × ℕ))
    (step := fun p => divStep p.2) hword (.const (0, 0)) hstep (4 * Polynomial.X + 4)
    fun p i => ?_
  · refine ((programComputableOn_natIsZero.comp .snd).ite
      ((ProgramComputableOn.const 0).prod .fst) hloop).congr fun p => ?_
    rcases Nat.eq_zero_or_pos p.2 with h | h
    · simp [h]
    · obtain ⟨h₁, h₂⟩ := foldl_divStep p.2 h (encodeNat p.1).reverse 0 0 h
      rw [List.reverse_reverse, binaryValue_encodeNat, mul_zero, zero_add, mul_zero,
        zero_add] at h₁
      rw [if_neg (by simp; omega)]
      obtain ⟨e₁, e₂⟩ :=
        (Nat.div_mod_unique h).2 ⟨by rw [add_comm, h₁], h₂⟩
      exact (Prod.ext e₁ e₂).symm
  · obtain ⟨h₁, h₂⟩ := foldl_divStep_lt p.2 ((encodeNat p.1).reverse.take i) 0 0 0 (by simp)
      (by simp)
    have e₁ := length_encodeNat_le h₁
    have e₂ := length_encodeNat_le h₂
    have e₃ : ((encodeNat p.1).reverse.take i).length ≤ (encodeNat p.1).length := by
      simp [List.length_take]
    simp only [natPairCode, prodCode, length_pairCode, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    simp only [add_zero] at e₁ e₂
    omega

/-- The quotient of two computed numbers. -/
theorem ProgramComputableOn.natDiv {f g : α → ℕ} (hf : ProgramComputableOn ea encodeNat f)
    (hg : ProgramComputableOn ea encodeNat g) :
    ProgramComputableOn ea encodeNat fun a => f a / g a :=
  (comp fst (comp (f := fun a => (f a, g a)) programComputableOn_natDivMod (hf.prod hg))).congr
    fun _ => rfl

/-- One step of Euclid's algorithm. -/
def gcdStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = 0 then p else (p.2 % p.1, p.1)

/-- Euclid's algorithm halves the product at each step, keeps the gcd and the larger number. -/
theorem gcdStep_spec (p : ℕ × ℕ) (i : ℕ) : let t := gcdStep^[i] p
    Nat.gcd t.1 t.2 = Nat.gcd p.1 p.2 ∧ t.1 ≤ max p.1 p.2 ∧ t.2 ≤ max p.1 p.2 ∧
      (1 ≤ i → t.1 = 0 ∨ (t.1 < t.2 ∧ 2 ^ (i - 1) * (t.1 * t.2) ≤ max p.1 p.2 * max p.1 p.2)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize gcdStep^[i] p = t at ih
    obtain ⟨a, b⟩ := t
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    simp only at h₁ h₂ h₃ h₄
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [gcdStep]
      exact ⟨h₁, h₂, h₃, fun _ => .inl rfl⟩
    · have hm := Nat.mod_lt b ha
      simp only [gcdStep, if_neg ha.ne']
      refine ⟨by rw [← h₁]; exact (Nat.gcd_rec a b).symm, hm.le.trans h₂, h₂, fun _ => ?_⟩
      refine or_iff_not_imp_left.2 fun _ => ⟨hm, ?_⟩
      rcases i with _ | i
      · simpa using Nat.mul_le_mul (hm.le.trans h₂) h₂
      · obtain ⟨hab, h₅⟩ := (h₄ (by omega)).resolve_left ha.ne'
        have hd := Nat.div_pos hab.le ha
        have : 2 * (b % a) ≤ b := by
          have := Nat.div_add_mod b a
          have := Nat.le_mul_of_pos_right a hd
          omega
        rw [show i + 1 + 1 - 1 = i + 1 from rfl, pow_succ]
        rw [show i + 1 - 1 = i from rfl] at h₅
        calc 2 ^ i * 2 * (b % a * a) = 2 ^ i * (a * (2 * (b % a))) := by ring
          _ ≤ 2 ^ i * (a * b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
          _ ≤ _ := h₅

/-- The greatest common divisor. -/
theorem programComputableOn_natGcd :
    ProgramComputableOn natPairCode encodeNat fun p => Nat.gcd p.1 p.2 := by
  have hstep : ProgramComputableOn natPairCode natPairCode gcdStep :=
    ((programComputableOn_natIsZero.comp .fst).ite .id
      ((ProgramComputableOn.snd.comp (programComputableOn_natDivMod.comp
        (ProgramComputableOn.snd.prod .fst))).prod .fst)).congr fun p => by
          simp [gcdStep]
  have hcount : ProgramComputableOn natPairCode id fun p : ℕ × ℕ =>
      (natPairCode p ++ natPairCode p) ++ [true] :=
    (((ProgramComputableOn.id : ProgramComputableOn natPairCode natPairCode fun p => p).code
      ).appendBits ProgramComputableOn.id.code).appendBits (.const [true])
  have hloop := hstep.iterateFrom (start := fun p => p) .id hcount (4 * Polynomial.X + 4)
    fun p i _ => ?_
  · refine (ProgramComputableOn.snd.comp hloop).congr fun p => ?_
    obtain ⟨h₁, -, -, h₄⟩ := gcdStep_spec p ((natPairCode p ++ natPairCode p) ++ [true]).length
    generalize gcdStep^[_] p = t at h₁ h₄ ⊢
    obtain ⟨a, b⟩ := t
    suffices a = 0 by
      subst this
      simpa using h₁
    rcases h₄ (by simp; omega) with h | ⟨hab, h⟩
    · exact h
    by_contra ha
    have hM : max p.1 p.2 < 2 ^ (natPairCode p).length := by
      refine max_lt (lt_of_lt_of_le (lt_two_pow_length_encodeNat p.1) ?_)
        (lt_of_lt_of_le (lt_two_pow_length_encodeNat p.2) ?_) <;>
        refine Nat.pow_le_pow_right (by omega) ?_ <;>
        simp only [natPairCode, prodCode, length_pairCode] <;> omega
    have hpos : 1 ≤ a * b := Nat.mul_pos (Nat.pos_of_ne_zero ha) (by omega)
    have hMM : max p.1 p.2 * max p.1 p.2 <
        2 ^ (natPairCode p).length * 2 ^ (natPairCode p).length :=
      Nat.mul_lt_mul'' hM hM
    rw [← pow_add] at hMM
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
      Nat.add_sub_cancel] at h
    have := Nat.mul_le_mul_left (2 ^ ((natPairCode p).length + (natPairCode p).length)) hpos
    omega
  · obtain ⟨-, h₂, h₃, -⟩ := gcdStep_spec p i
    have hp₁ := lt_two_pow_length_encodeNat p.1
    have hp₂ := lt_two_pow_length_encodeNat p.2
    have hM : max p.1 p.2 < 2 ^ ((encodeNat p.1).length + (encodeNat p.2).length) :=
      max_lt (hp₁.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)))
        (hp₂.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))
    have e₁ := length_encodeNat_le (h₂.trans_lt hM)
    have e₂ := length_encodeNat_le (h₃.trans_lt hM)
    simp only [natPairCode, prodCode, length_pairCode, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    omega

end Canon.Complexity
