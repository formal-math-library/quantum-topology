import Canon.Other.Proofs.Lemmas.Complexity.Composite
import Canon.Other.Proofs.Lemmas.Complexity.Program.Data

/-!
# Addition, subtraction and comparison of binary numbers by programs

Natural numbers are coded by `encodeNat`, least bit first. Two words are scanned together with a
carry; the result is trimmed of the zeros at its top.

## Main results

* `Canon.Complexity.programComputableOn_natAdd`, `programComputableOn_natSub`,
  `programComputableOn_natLt`.
* `Canon.Complexity.programComputableOn_natHalf`, `programComputableOn_natBitCons`,
  `programComputableOn_natOdd`: the access to the bits.
-/

namespace Canon.Complexity

open Computability

/-- A word without the zeros at its top. -/
def trimBits : List Bool → List Bool :=
  List.foldr (fun b t => if t.isEmpty && !b then [] else b :: t) []

/-- The code of `2 n + b`. -/
theorem encodeNat_bit (n : ℕ) (b : Bool) (h : n ≠ 0 ∨ b = true) :
    encodeNat ((if b then 1 else 0) + 2 * n) = b :: encodeNat n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : b = true := by simpa using h
    rfl
  · obtain ⟨p, hp⟩ : ∃ p : PosNum, (p : ℕ) = n := by
      have e := Num.to_of_nat n
      rcases hN : (n : Num) with _ | p
      · rw [hN] at e; simp at e; omega
      · exact ⟨p, by rw [hN] at e; exact e⟩
    subst hp
    have key : ∀ q : PosNum, encodeNat (q : ℕ) = encodePosNum q := fun q => by
      rw [encodeNat, PosNum.of_to_nat]
      rfl
    cases b
    · simpa [two_mul, encodePosNum, key] using key p.bit0
    · simpa [two_mul, encodePosNum, key, add_comm] using key p.bit1

/-- Trimming gives the code of the value. -/
theorem trimBits_eq (l : List Bool) : trimBits l = encodeNat (binaryValue l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have e : trimBits (b :: l) =
        if (trimBits l).isEmpty && !b then [] else b :: trimBits l := rfl
    rw [e, ih, binaryValue_cons]
    rcases Nat.eq_zero_or_pos (binaryValue l) with h | h
    · cases b <;> simp [h, show encodeNat 0 = [] from rfl, show encodeNat 1 = [true] from rfl]
    · rw [encodeNat_bit _ _ (.inl h.ne')]
      have : encodeNat (binaryValue l) ≠ [] := fun e => by
        have := binaryValue_encodeNat (binaryValue l)
        rw [e] at this
        simp [binaryValue] at this
        omega
      simp [this]

/-- The code of a number is empty only for zero. -/
theorem encodeNat_eq_nil_iff {n : ℕ} : encodeNat n = [] ↔ n = 0 := by
  refine ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
  have := binaryValue_encodeNat n
  rw [e] at this
  exact this.symm

/-- Trimming by a program. -/
theorem programComputableOn_trimBits : ProgramComputableOn id id trimBits := by
  have hacc : ProgramComputableOn (prodCode id (prodCode id encodeBool)) id
      fun x : List Bool × (List Bool × Bool) => x.2.1 := ProgramComputableOn.fst.comp .snd
  have hbit : ProgramComputableOn (prodCode id (prodCode id encodeBool)) encodeBool
      fun x : List Bool × (List Bool × Bool) => x.2.2 := ProgramComputableOn.snd.comp .snd
  have hstep : ProgramComputableOn (prodCode id (prodCode id encodeBool)) id
      fun x : List Bool × (List Bool × Bool) =>
        if x.2.1.isEmpty && !x.2.2 then [] else x.2.2 :: x.2.1 :=
    ((programComputableOn_isEmpty.comp hacc).and hbit.not).ite (.const []) (hbit.consBit hacc)
  refine ((ProgramComputableOn.foldlBits
    (step := fun _ t b => if t.isEmpty && !b then [] else b :: t)
        (start := fun _ => ([] : List Bool))
    (ProgramComputableOn.id.reverseBits) (.const []) hstep Polynomial.X fun x i => ?_).congr
      fun x => by rw [trimBits, List.foldr_eq_foldl_reverse])
  simp only [id_eq, Polynomial.eval_X]
  refine le_trans ?_ (List.length_reverse (as := x)).le
  have hlt : ∀ (l : List Bool) (t : List Bool),
      (l.foldl (fun t b => if t.isEmpty && !b then [] else b :: t) t).length ≤
        t.length + l.length := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro t
      refine (ih _).trans ?_
      simp only [List.length_cons]
      split <;> simp <;> omega
  refine (hlt _ _).trans ?_
  simp [List.length_take]

/-- One step of scanning two words with a carry. -/
def carryStep (g : Bool → Bool → Bool → Bool × Bool)
    (s : Bool × (List Bool × (List Bool × List Bool))) :
    Bool × (List Bool × (List Bool × List Bool)) :=
  ((g s.1 (s.2.1.headD false) (s.2.2.1.headD false)).1, s.2.1.tail, s.2.2.1.tail,
    (g s.1 (s.2.1.headD false) (s.2.2.1.headD false)).2 :: s.2.2.2)

/-- The carry and the word that come from scanning two numbers with a carry rule, in as many
steps as their codes and one bit more. -/
def carryScan (g : Bool → Bool → Bool → Bool × Bool) (p : ℕ × ℕ) : Bool × List Bool :=
  let n := (encodeNat p.1).length + (encodeNat p.2).length + 1
  let s := (carryStep g)^[n] (false, encodeNat p.1, encodeNat p.2, [])
  (s.1, s.2.2.2.reverse)

/-- The code of a pair of numbers. -/
abbrev natPairCode : ℕ × ℕ → List Bool :=
  prodCode encodeNat encodeNat

/-- A number as a word. -/
theorem programComputableOn_encodeNat :
    ProgramComputableOn encodeNat id encodeNat :=
  ⟨id, .id, fun _ => rfl⟩

/-- Any carry rule can be scanned by a program. -/
theorem programComputableOn_carryScan (g : Bool → Bool → Bool → Bool × Bool) :
    ProgramComputableOn natPairCode (prodCode encodeBool id) (carryScan g) := by
  let es := prodCode encodeBool (prodCode (id : List Bool → List Bool)
    (prodCode (id : List Bool → List Bool) (id : List Bool → List Bool)))
  have hb : ∀ (out : Bool × Bool → Bool) (g : Bool → Bool → Bool → Bool × Bool),
      ProgramComputableOn es encodeBool fun s =>
        out (g s.1 (s.2.1.headD false) (s.2.2.1.headD false)) := fun out g => by
    have hc : ProgramComputableOn es encodeBool fun s => s.1 := .fst
    have ha := programComputableOn_headD.comp
      (ProgramComputableOn.fst.comp (ProgramComputableOn.snd (ea := encodeBool)
        (eb := prodCode (id : List Bool → List Bool)
          (prodCode (id : List Bool → List Bool) (id : List Bool → List Bool)))))
    have hb := programComputableOn_headD.comp
      (ProgramComputableOn.fst.comp (ProgramComputableOn.snd.comp (ProgramComputableOn.snd
        (ea := encodeBool) (eb := prodCode (id : List Bool → List Bool)
          (prodCode (id : List Bool → List Bool) (id : List Bool → List Bool))))))
    refine (hc.ite
      (ha.ite (hb.ite (.const (out (g true true true))) (.const (out (g true true false))))
        (hb.ite (.const (out (g true false true))) (.const (out (g true false false)))))
      (ha.ite (hb.ite (.const (out (g false true true))) (.const (out (g false true false))))
        (hb.ite (.const (out (g false false true))) (.const (out (g false false false)))))).congr
      fun s => ?_
    cases s.1 <;> cases s.2.1.headD false <;> cases s.2.2.1.headD false <;> rfl
  have hstep : ProgramComputableOn es es (carryStep g) :=
    (hb Prod.fst g).prod ((programComputableOn_tail.comp (ProgramComputableOn.fst.comp .snd)).prod
      ((programComputableOn_tail.comp
          (ProgramComputableOn.fst.comp (ProgramComputableOn.snd.comp .snd))).prod
        ((hb Prod.snd g).consBit (ProgramComputableOn.snd.comp
            (ProgramComputableOn.snd.comp .snd)))))
  have ha : ProgramComputableOn natPairCode id fun p => encodeNat p.1 :=
    programComputableOn_encodeNat.comp .fst
  have hb' : ProgramComputableOn natPairCode id fun p => encodeNat p.2 :=
    programComputableOn_encodeNat.comp .snd
  have hloop := hstep.iterateFrom (start := fun p : ℕ × ℕ =>
      (false, encodeNat p.1, encodeNat p.2, []))
    ((ProgramComputableOn.const false).prod (ha.prod (hb'.prod (.const []))))
    ((ha.appendBits hb').appendBits (.const [false]))
    (6 * Polynomial.X + 8) fun p i hi => ?_
  · refine ((ProgramComputableOn.fst.comp hloop).prod (ProgramComputableOn.reverseBits
      (ProgramComputableOn.snd.comp (ProgramComputableOn.snd.comp
        (ProgramComputableOn.snd.comp hloop))))).congr fun p => ?_
    simp [carryScan, Nat.add_assoc]
  · have h : ∀ (i : ℕ) (s : Bool × (List Bool × (List Bool × List Bool))),
        ((carryStep g)^[i] s).2.1.length ≤ s.2.1.length ∧
        ((carryStep g)^[i] s).2.2.1.length ≤ s.2.2.1.length ∧
        ((carryStep g)^[i] s).2.2.2.length = s.2.2.2.length + i := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        intro s
        rw [Function.iterate_succ_apply']
        have := ih s
        simp only [carryStep, List.length_tail, List.length_cons]
        omega
    have := h i (false, encodeNat p.1, encodeNat p.2, [])
    simp only [es, prodCode, length_pairCode, id_eq, List.length_append, List.length_cons,
      List.length_nil] at hi this ⊢
    simp only [show ∀ x : Bool, (encodeBool x).length = 1 from fun _ => rfl, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    omega

/-- The sum bit and the carry. -/
def addRule (c a b : Bool) : Bool × Bool :=
  ((a && b) || (c && (a ^^ b)), c ^^ (a ^^ b))

/-- The difference bit and the borrow. -/
def subRule (c a b : Bool) : Bool × Bool :=
  ((!a && (b || c)) || (b && c), c ^^ (a ^^ b))

/-- The bit as a number. -/
theorem binaryValue_eq_head_add_tail (l : List Bool) :
    binaryValue l = (if l.headD false then 1 else 0) + 2 * binaryValue l.tail := by
  cases l <;> simp [binaryValue]

/-- What scanning with the addition rule gives. -/
theorem carryScan_add (p : ℕ × ℕ) : binaryValue (carryScan addRule p).2 = p.1 + p.2 := by
  obtain ⟨a, b⟩ := p
  have h : ∀ i, let s := (carryStep addRule)^[i] (false, encodeNat a, encodeNat b, [])
      binaryValue s.2.2.2.reverse + 2 ^ i * ((if s.1 then 1 else 0) + binaryValue s.2.1 +
        binaryValue s.2.2.1) = a + b ∧ s.2.2.2.length = i ∧
        s.2.1.length = (encodeNat a).length - i ∧ s.2.2.1.length = (encodeNat b).length - i := by
    intro i
    induction i with
    | zero => simp [binaryValue_encodeNat, binaryValue]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize (carryStep addRule)^[i] (false, encodeNat a, encodeNat b, []) = s at ih
      obtain ⟨c, u, v, acc⟩ := s
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
      refine ⟨?_, by simp [carryStep] at h₂ ⊢; omega, by simp [carryStep] at h₃ ⊢; omega,
        by simp [carryStep] at h₄ ⊢; omega⟩
      simp only [carryStep, List.reverse_cons, binaryValue_append, List.length_reverse] at h₁ h₂ ⊢
      rw [h₂, pow_succ, ← h₁, binaryValue_eq_head_add_tail u, binaryValue_eq_head_add_tail v]
      obtain ⟨x, hx⟩ : ∃ x, u.headD false = x := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, v.headD false = y := ⟨_, rfl⟩
      simp only [hx, hy]
      cases c <;> cases x <;> cases y <;> simp [addRule, binaryValue] <;> ring
  have := h ((encodeNat a).length + (encodeNat b).length + 1)
  simp only [carryScan] at this ⊢
  generalize (carryStep addRule)^[_] _ = s at this
  obtain ⟨c, u, v, acc⟩ := s
  obtain ⟨h₁, h₂, h₃, h₄⟩ := this
  simp only at h₁ h₂ h₃ h₄
  have hu : u = [] := List.length_eq_zero_iff.1 (by omega)
  have hv : v = [] := List.length_eq_zero_iff.1 (by omega)
  subst hu hv
  have ha := binaryValue_lt (encodeNat a)
  have hb := binaryValue_lt (encodeNat b)
  rw [binaryValue_encodeNat] at ha hb
  have := Nat.pow_le_pow_right (show 0 < 2 by omega)
    (show (encodeNat a).length ≤ (encodeNat a).length + (encodeNat b).length by omega)
  have := Nat.pow_le_pow_right (show 0 < 2 by omega)
    (show (encodeNat b).length ≤ (encodeNat a).length + (encodeNat b).length by omega)
  cases c
  · simpa [binaryValue] using h₁
  · simp [binaryValue, pow_succ] at h₁
    omega

/-- What scanning with the subtraction rule gives. -/
theorem carryScan_sub (p : ℕ × ℕ) : (carryScan subRule p).1 = decide (p.1 < p.2) ∧
    (p.2 ≤ p.1 → binaryValue (carryScan subRule p).2 = p.1 - p.2) := by
  obtain ⟨a, b⟩ := p
  have h : ∀ i, let s := (carryStep subRule)^[i] (false, encodeNat a, encodeNat b, [])
      binaryValue s.2.2.2.reverse + 2 ^ i * binaryValue s.2.1 + b =
        a + 2 ^ i * ((if s.1 then 1 else 0) + binaryValue s.2.2.1) ∧ s.2.2.2.length = i ∧
        s.2.1.length = (encodeNat a).length - i ∧ s.2.2.1.length = (encodeNat b).length - i := by
    intro i
    induction i with
    | zero => simp [binaryValue_encodeNat, binaryValue]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize (carryStep subRule)^[i] (false, encodeNat a, encodeNat b, []) = s at ih
      obtain ⟨c, u, v, acc⟩ := s
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
      refine ⟨?_, by simp [carryStep] at h₂ ⊢; omega, by simp [carryStep] at h₃ ⊢; omega,
        by simp [carryStep] at h₄ ⊢; omega⟩
      simp only [carryStep, List.reverse_cons, binaryValue_append, List.length_reverse] at h₁ h₂ ⊢
      rw [h₂, pow_succ]
      rw [binaryValue_eq_head_add_tail u, binaryValue_eq_head_add_tail v] at h₁
      obtain ⟨x, hx⟩ : ∃ x, u.headD false = x := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, v.headD false = y := ⟨_, rfl⟩
      simp only [hx, hy] at h₁ ⊢
      revert h₁
      cases c <;> cases x <;> cases y <;>
        simp [subRule, binaryValue, mul_add, ← mul_assoc] <;> intro h₁ <;> linarith
  have := h ((encodeNat a).length + (encodeNat b).length + 1)
  simp only [carryScan] at this ⊢
  generalize (carryStep subRule)^[_] _ = s at this
  obtain ⟨c, u, v, acc⟩ := s
  obtain ⟨h₁, h₂, h₃, h₄⟩ := this
  simp only at h₁ h₂ h₃ h₄
  have hu : u = [] := List.length_eq_zero_iff.1 (by omega)
  have hv : v = [] := List.length_eq_zero_iff.1 (by omega)
  subst hu hv
  have ha := binaryValue_lt acc.reverse
  rw [List.length_reverse, h₂] at ha
  cases c <;> simp [binaryValue] at h₁ ⊢ <;> omega

/-- Addition. -/
theorem programComputableOn_natAdd :
    ProgramComputableOn natPairCode encodeNat fun p => p.1 + p.2 := by
  obtain ⟨F, hF, hF'⟩ := programComputableOn_trimBits.comp
    (ProgramComputableOn.snd.comp (programComputableOn_carryScan addRule))
  exact ⟨F, hF, fun p => by simp only [hF', id_eq, trimBits_eq, carryScan_add]⟩

/-- Strict comparison. -/
theorem programComputableOn_natLt :
    ProgramComputableOn natPairCode encodeBool fun p => decide (p.1 < p.2) :=
  (ProgramComputableOn.fst.comp (programComputableOn_carryScan subRule)).congr fun p =>
    (carryScan_sub p).1

/-- Truncated subtraction. -/
theorem programComputableOn_natSub :
    ProgramComputableOn natPairCode encodeNat fun p => p.1 - p.2 := by
  obtain ⟨F, hF, hF'⟩ := programComputableOn_natLt.ite (.const [])
    (programComputableOn_trimBits.comp
      (ProgramComputableOn.snd.comp (programComputableOn_carryScan subRule)))
  refine ⟨F, hF, fun p => ?_⟩
  simp only [hF', id_eq]
  rcases Nat.lt_or_ge p.1 p.2 with h | h
  · simp [h, show p.1 - p.2 = 0 by omega]
    rfl
  · rw [if_neg (by simp; omega), trimBits_eq, (carryScan_sub p).2 h]

/-- Halving. -/
theorem programComputableOn_natHalf :
    ProgramComputableOn encodeNat encodeNat fun n => n / 2 := by
  refine ⟨_, ProgramComputable.tail, fun n => ?_⟩
  conv_lhs => rw [← binaryValue_encodeNat n, ← trimBits_eq]
  conv_rhs => rw [← binaryValue_encodeNat n]
  generalize encodeNat n = l
  rcases l with _ | ⟨b, l⟩
  · rfl
  · simp only
    rw [show trimBits (b :: l) = if (trimBits l).isEmpty && !b then [] else b :: trimBits l from
        rfl,
      binaryValue_cons, show ((if b then 1 else 0) + 2 * binaryValue l) / 2 = binaryValue l by
        cases b <;> simp; omega, ← trimBits_eq]
    split <;> simp_all

/-- Whether a number is odd. -/
theorem programComputableOn_natOdd :
    ProgramComputableOn encodeNat encodeBool fun n => decide (n % 2 = 1) := by
  refine (programComputableOn_headD.comp programComputableOn_encodeNat).congr fun n => ?_
  conv_rhs => rw [← binaryValue_encodeNat n, binaryValue_eq_head_add_tail]
  cases (encodeNat n).headD false <;> simp

/-- Putting a bit below a number. -/
theorem programComputableOn_natBitCons :
    ProgramComputableOn (prodCode encodeBool encodeNat) encodeNat
      fun p => (if p.1 then 1 else 0) + 2 * p.2 := by
  obtain ⟨F, hF, hF'⟩ := programComputableOn_trimBits.comp
    ((ProgramComputableOn.fst (ea := encodeBool) (eb := encodeNat)).consBit
      (programComputableOn_encodeNat.comp .snd))
  exact ⟨F, hF, fun p => by
    simp only [hF', id_eq, trimBits_eq, binaryValue_cons, binaryValue_encodeNat]⟩

/-- Whether a number is zero. -/
theorem programComputableOn_natIsZero :
    ProgramComputableOn encodeNat encodeBool fun n => decide (n = 0) :=
  (programComputableOn_isEmpty.comp programComputableOn_encodeNat).congr fun n => by
    rw [Bool.eq_iff_iff]
    simp [List.isEmpty_iff, encodeNat_eq_nil_iff]

end Canon.Complexity
