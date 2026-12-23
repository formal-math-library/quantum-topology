import Canon.Other.Proofs.Complexity.NumberFieldCode
import Canon.Other.Proofs.Lemmas.Complexity.Program.Division

/-!
# Integer and rational arithmetic by programs

Integers in binary with a sign, `intCode`, are added, multiplied, compared and divided by programs
at polynomial cost, and a numerator over a denominator is brought to the reduced form `ratCode`.

## Main results

* `Canon.Complexity.ProgramComputableOn.binIntAdd`, `binIntMul`, `binIntTDiv`, `binIntLt`.
* `Canon.Complexity.programComputableOn_mkRat`: the reduced fraction.
-/

namespace Canon.Complexity

open Computability

/-- The code of a signed natural number. -/
theorem intCode_signed (s : Bool) (n : ℕ) :
    intCode (if s then -(n : ℤ) else n) = (s && !decide (n = 0)) :: encodeNat n := by
  unfold intCode
  cases s
  · simp
  · rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · simp [h, h.ne']

/-- An integer with its sign and its absolute value. -/
theorem eq_signed (z : ℤ) :
    z = if decide (z < 0) then -(z.natAbs : ℤ) else (z.natAbs : ℤ) := by
  by_cases h : z < 0 <;> simp [h, -Nat.cast_natAbs] <;> omega

variable {α : Type} {ea : α → List Bool}

namespace ProgramComputableOn

/-- The code of an integer as a word. -/
theorem binIntWord {f : α → ℤ} (hf : ProgramComputableOn ea intCode f) :
    ProgramComputableOn ea id fun a => intCode (f a) :=
  hf.code

/-- Whether a computed integer is negative. -/
theorem binIntNegative {f : α → ℤ} (hf : ProgramComputableOn ea intCode f) :
    ProgramComputableOn ea encodeBool fun a => decide (f a < 0) :=
  (programComputableOn_headD.comp hf.binIntWord).congr fun _ => rfl

/-- The absolute value of a computed integer. -/
theorem binIntAbs {f : α → ℤ} (hf : ProgramComputableOn ea intCode f) :
    ProgramComputableOn ea encodeNat fun a => (f a).natAbs :=
  ofCode ((programComputableOn_tail.comp hf.binIntWord).congr fun _ => rfl)

/-- The integer of a computed sign and absolute value. -/
theorem binIntMk {s : α → Bool} {n : α → ℕ} (hs : ProgramComputableOn ea encodeBool s)
    (hn : ProgramComputableOn ea encodeNat n) :
    ProgramComputableOn ea intCode fun a => if s a then -(n a : ℤ) else (n a : ℤ) :=
  ofCode (((hs.and (programComputableOn_natIsZero.comp hn).not).consBit hn.code).congr fun a => by
    rw [intCode_signed])

/-- A computed natural number as an integer. -/
theorem binIntOfNat {n : α → ℕ} (hn : ProgramComputableOn ea encodeNat n) :
    ProgramComputableOn ea intCode fun a => (n a : ℤ) :=
  ((ProgramComputableOn.const false).binIntMk hn).congr fun a => by simp

/-- The negative of a computed integer. -/
theorem binIntNeg {f : α → ℤ} (hf : ProgramComputableOn ea intCode f) :
    ProgramComputableOn ea intCode fun a => -f a :=
  (hf.binIntNegative.not.binIntMk hf.binIntAbs).congr fun a => by
    by_cases h : f a < 0 <;> simp [h] <;> omega

/-- The sum of two computed integers. -/
theorem binIntAdd {f g : α → ℤ} (hf : ProgramComputableOn ea intCode f)
    (hg : ProgramComputableOn ea intCode g) :
    ProgramComputableOn ea intCode fun a => f a + g a := by
  have hs := hf.binIntNegative
  have ht := hg.binIntNegative
  have hn := hf.binIntAbs
  have hm := hg.binIntAbs
  refine ((hs.xor ht).ite ((hn.natLt hm).ite (ht.binIntMk (hm.natSub hn))
    (hs.binIntMk (hn.natSub hm))) (hs.binIntMk (hn.natAdd hm))).congr fun a => ?_
  by_cases h₁ : f a < 0 <;> by_cases h₂ : g a < 0 <;>
    by_cases h₃ : (f a).natAbs < (g a).natAbs <;> simp [h₁, h₂, h₃, -Nat.cast_natAbs] <;> omega

/-- The difference of two computed integers. -/
theorem binIntSub {f g : α → ℤ} (hf : ProgramComputableOn ea intCode f)
    (hg : ProgramComputableOn ea intCode g) :
    ProgramComputableOn ea intCode fun a => f a - g a :=
  (hf.binIntAdd hg.binIntNeg).congr fun _ => (sub_eq_add_neg _ _).symm

/-- The product of two computed integers. -/
theorem binIntMul {f g : α → ℤ} (hf : ProgramComputableOn ea intCode f)
    (hg : ProgramComputableOn ea intCode g) :
    ProgramComputableOn ea intCode fun a => f a * g a :=
  ((hf.binIntNegative.xor hg.binIntNegative).binIntMk (hf.binIntAbs.natMul hg.binIntAbs)).congr
    fun a => by
      conv_rhs => rw [eq_signed (f a), eq_signed (g a)]
      cases decide (f a < 0) <;> cases decide (g a < 0) <;> simp

/-- The quotient of two computed integers, rounded towards zero; it is exact for a divisor. -/
theorem binIntTDiv {f g : α → ℤ} (hf : ProgramComputableOn ea intCode f)
    (hg : ProgramComputableOn ea intCode g) :
    ProgramComputableOn ea intCode fun a => (f a).tdiv (g a) :=
  ((hf.binIntNegative.xor hg.binIntNegative).binIntMk (hf.binIntAbs.natDiv hg.binIntAbs)).congr
    fun a => by
      conv_rhs => rw [eq_signed (f a), eq_signed (g a)]
      cases decide (f a < 0) <;> cases decide (g a < 0) <;>
        simp [Int.neg_tdiv, Int.tdiv_neg, -Nat.cast_natAbs, Int.tdiv_eq_ediv_of_nonneg]

/-- The comparison of two computed integers. -/
theorem binIntLt {f g : α → ℤ} (hf : ProgramComputableOn ea intCode f)
    (hg : ProgramComputableOn ea intCode g) :
    ProgramComputableOn ea encodeBool fun a => decide (f a < g a) :=
  (hf.binIntSub hg).binIntNegative.congr fun _ => decide_eq_decide.2 sub_neg

/-- The equality of two computed integers. -/
theorem binIntEq {f g : α → ℤ} (hf : ProgramComputableOn ea intCode f)
    (hg : ProgramComputableOn ea intCode g) :
    ProgramComputableOn ea encodeBool fun a => decide (f a = g a) :=
  decideEq intCode_injective hf hg

/-- The numerator of a computed fraction. -/
theorem ratNum {f : α → ℚ} (hf : ProgramComputableOn ea ratCode f) :
    ProgramComputableOn ea intCode fun a => (f a).num :=
  comp (g := fun q : ℚ => q.num)
    ⟨pairFst, programComputable_pairFst, fun _ => pairFst_pairCode _ _⟩ hf

/-- The denominator of a computed fraction. -/
theorem ratDen {f : α → ℚ} (hf : ProgramComputableOn ea ratCode f) :
    ProgramComputableOn ea encodeNat fun a => (f a).den :=
  comp (g := fun q : ℚ => q.den)
    ⟨pairSnd, programComputable_pairSnd, fun _ => pairSnd_pairCode _ _⟩ hf

end ProgramComputableOn

/-- The reduced form of a numerator over a positive denominator. -/
theorem num_den_mkRat (n : ℤ) {d : ℕ} (hd : 0 < d) :
    (mkRat n d).num = n.tdiv (Nat.gcd n.natAbs d) ∧ (mkRat n d).den = d / Nat.gcd n.natAbs d := by
  have h₁ : ((Nat.gcd n.natAbs d : ℕ) : ℤ) ∣ n :=
    Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
  rw [Rat.num_mkRat, Rat.den_mkRat, if_neg hd.ne', Int.tdiv_eq_ediv_of_dvd h₁]
  exact ⟨by simp [Nat.gcd_comm], by simp [Nat.gcd_comm, hd.ne']⟩

/-- The fraction of a numerator and a denominator, reduced. -/
theorem programComputableOn_mkRat :
    ProgramComputableOn (prodCode intCode encodeNat) ratCode fun p => mkRat p.1 p.2 := by
  have hn : ProgramComputableOn (prodCode intCode encodeNat) intCode Prod.fst := .fst
  have hd : ProgramComputableOn (prodCode intCode encodeNat) encodeNat Prod.snd := .snd
  have hg : ProgramComputableOn (prodCode intCode encodeNat) encodeNat fun p : ℤ × ℕ =>
      Nat.gcd p.1.natAbs p.2 :=
    ProgramComputableOn.comp (f := fun p : ℤ × ℕ => (p.1.natAbs, p.2))
      programComputableOn_natGcd (hn.binIntAbs.prod hd)
  obtain ⟨F, hF, hF'⟩ := (programComputableOn_natIsZero.comp hd).ite
    (ProgramComputableOn.const (eb := ratCode) (0 : ℚ)).code
    ((hn.binIntTDiv (hg.binIntOfNat)).prod (hd.natDiv hg)).code
  refine ⟨F, hF, fun p => ?_⟩
  simp only [hF', id_eq, decide_eq_true_eq]
  rcases Nat.eq_zero_or_pos p.2 with h | h
  · simp [h]
  · obtain ⟨h₁, h₂⟩ := num_den_mkRat p.1 h
    rw [if_neg h.ne', ratCode, h₁, h₂, prodCode]

/-- The fraction of two computed values, reduced. -/
theorem ProgramComputableOn.mkRat {f : α → ℤ} {g : α → ℕ}
    (hf : ProgramComputableOn ea intCode f) (hg : ProgramComputableOn ea encodeNat g) :
    ProgramComputableOn ea ratCode fun a => _root_.mkRat (f a) (g a) :=
  comp (f := fun a => (f a, g a)) programComputableOn_mkRat (hf.prod hg)

end Canon.Complexity
