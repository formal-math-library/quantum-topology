import Canon.NumberTheory.Pell.Computational
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Num.Lemmas
import Mathlib.NumberTheory.Real.Irrational

namespace PellComputationalSanity

open Pell GenContFract Computability Turing

/-- The fractional part from a known floor. -/
theorem fract_eq_of_floor {x : ℝ} {m : ℤ} (h₁ : (m : ℝ) ≤ x) (h₂ : x < m + 1) :
    Int.fract x = x - m := by
  rw [← Int.self_sub_floor, Int.floor_eq_iff.2 ⟨h₁, h₂⟩]

/-- One step of the complete quotients, from the floor of the current one. -/
theorem cq_succ_eq {d : ℤ} {k : ℕ} {x y : ℝ} {m : ℤ} (hx : completeQuotient d k = x)
    (h₁ : (m : ℝ) ≤ x) (h₂ : x < m + 1) (hy : (x - m) * y = 1) :
    completeQuotient d (k + 1) = y := by
  show (Int.fract (completeQuotient d k))⁻¹ = y
  rw [hx, fract_eq_of_floor h₁ h₂]
  exact inv_eq_of_mul_eq_one_right hy

/-- A nonzero fractional part from a known floor. -/
theorem fract_ne_zero_of {x y : ℝ} {m : ℤ} (h₁ : (m : ℝ) ≤ x) (h₂ : x < m + 1)
    (hy : (x - m) * y = 1) : Int.fract x ≠ 0 := by
  rw [fract_eq_of_floor h₁ h₂]
  exact left_ne_zero_of_mul_eq_one hy

/-- Mathlib's stream of `⌊√d⌋ + √d` runs through the complete quotients. -/
theorem stream_eq (d : ℤ) (hfr : ∀ k, Int.fract (completeQuotient d k) ≠ 0) (k : ℕ) :
    IntFractPair.stream (completeQuotient d 0) k =
      some (IntFractPair.of (completeQuotient d k)) := by
  induction k with
  | zero => exact IntFractPair.stream_zero _
  | succ k ih => rw [IntFractPair.stream_succ_of_some ih (hfr k)]; rfl

/-- Past its head, the stream of `√d` runs through the same complete quotients. -/
theorem stream_sqrt_eq (d : ℤ) (hfr : ∀ k, Int.fract (completeQuotient d k) ≠ 0) (k : ℕ) :
    IntFractPair.stream (√(d : ℝ)) (k + 1) =
      some (IntFractPair.of (completeQuotient d (k + 1))) := by
  have h0 : Int.fract √(d : ℝ) = Int.fract (completeQuotient d 0) := by
    show _ = Int.fract ((⌊√(d : ℝ)⌋ : ℝ) + √(d : ℝ))
    rw [Int.fract_intCast_add]
  induction k with
  | zero =>
    have h' : (IntFractPair.of √(d : ℝ)).fr ≠ 0 := by
      show Int.fract √(d : ℝ) ≠ 0
      rw [h0]; exact hfr 0
    rw [IntFractPair.stream_succ_of_some (IntFractPair.stream_zero _) h']
    show some (IntFractPair.of (Int.fract √(d : ℝ))⁻¹) = _
    rw [h0]; rfl
  | succ k ih => rw [IntFractPair.stream_succ_of_some ih (hfr (k + 1))]; rfl

/-- The terms of the expansion of `⌊√d⌋ + √d` are the floors of the complete quotients. -/
theorem of_get?_eq (d : ℤ) (hfr : ∀ k, Int.fract (completeQuotient d k) ≠ 0) (n : ℕ) :
    (GenContFract.of (completeQuotient d 0)).s.get? n =
      some ⟨1, (⌊completeQuotient d (n + 1)⌋ : ℝ)⟩ :=
  get?_of_eq_some_of_succ_get?_intFractPair_stream (stream_eq d hfr (n + 1))

/-- The terms of the expansion of `√d` past the head are the same floors. -/
theorem of_sqrt_get?_eq (d : ℤ) (hfr : ∀ k, Int.fract (completeQuotient d k) ≠ 0) (n : ℕ) :
    (GenContFract.of √(d : ℝ)).s.get? n = some ⟨1, (⌊completeQuotient d (n + 1)⌋ : ℝ)⟩ :=
  get?_of_eq_some_of_succ_get?_intFractPair_stream (stream_sqrt_eq d hfr n)

/-- An expansion whose terms are all `some` does not terminate. -/
theorem not_terminates_of {g : GenContFract ℝ} (h : ∀ n, ∃ p, g.s.get? n = some p) :
    ¬ g.Terminates := by
  rintro ⟨n, hn⟩
  obtain ⟨p, hp⟩ := h n
  simp [Stream'.Seq.TerminatedAt, hp] at hn

/-- `√14` lies strictly between `3` and `4`. -/
theorem sqrt14_bounds : 3 < √(14 : ℝ) ∧ √(14 : ℝ) < 4 := by
  have hs : √(14 : ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg (14 : ℝ)
  constructor <;> nlinarith

/-- `√2` lies strictly between `1` and `2`. -/
theorem sqrt2_bounds : 1 < √(2 : ℝ) ∧ √(2 : ℝ) < 2 := by
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith

/-- `(15, 4)` is the fundamental solution for `d = 14`. -/
theorem isFundamental_fourteen :
    IsFundamental (Solution₁.mk 15 4 (by norm_num) : Solution₁ 14) := by
  refine ⟨by simp, by simp, fun {b} hb ↦ ?_⟩
  simp only [Solution₁.x_mk]
  by_contra hlt
  rw [not_le] at hlt
  have hp := b.prop
  obtain ⟨x, hx⟩ : ∃ x, b.x = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, b.y = y := ⟨_, rfl⟩
  rw [hx, hy] at hp
  rw [hx] at hb hlt
  have h1 : -4 ≤ y := by nlinarith
  have h2 : y ≤ 4 := by nlinarith
  interval_cases x <;> interval_cases y <;> norm_num at hp

/-- `(3, 2)` is the fundamental solution for `d = 2`. -/
theorem isFundamental_two : IsFundamental (Solution₁.mk 3 2 (by norm_num) : Solution₁ 2) := by
  refine ⟨by simp, by simp, fun {b} hb ↦ ?_⟩
  simp only [Solution₁.x_mk]
  by_contra hlt
  rw [not_le] at hlt
  have hp := b.prop
  obtain ⟨x, hx⟩ : ∃ x, b.x = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, b.y = y := ⟨_, rfl⟩
  rw [hx, hy] at hp
  rw [hx] at hb hlt
  have h1 : -2 ≤ y := by nlinarith
  have h2 : y ≤ 2 := by nlinarith
  interval_cases x
  interval_cases y <;> norm_num at hp

/-- `ℚ(√14)` is a field (`14` is not a rational square). -/
instance fact_fourteen : Fact (∀ r : ℚ, r ^ 2 ≠ ((14 : ℤ) : ℚ) + 0 * r) := ⟨fun r h ↦ by
  have h14 : Irrational √((14 : ℕ) : ℝ) := irrational_sqrt_natCast_iff.2 (by
    rintro ⟨t, ht⟩
    have : t ≤ 4 := by nlinarith
    interval_cases t <;> omega)
  have hr : (r : ℝ) ^ 2 = 14 := by
    have : r ^ 2 = 14 := by simpa using h
    exact_mod_cast this
  apply h14
  refine ⟨|r|, ?_⟩
  push_cast
  rw [← hr, Real.sqrt_sq_eq_abs]⟩

/-- The length of the binary encoding of a positive binary number is its size. -/
theorem length_encodePosNum (p : PosNum) : (encodePosNum p).length = p.natSize := by
  induction p with
  | one => rfl
  | bit1 p ih => simp [encodePosNum, PosNum.natSize, ih]
  | bit0 p ih => simp [encodePosNum, PosNum.natSize, ih]

/-- The length of the binary encoding of a binary number is its size. -/
theorem length_encodeNum (n : Num) : (encodeNum n).length = n.natSize := by
  cases n with
  | zero => rfl
  | pos p => exact length_encodePosNum p

/-- The binary encoding of `d` has `Nat.size d` digits, so `d < 2 ^ length`. -/
theorem lt_two_pow_length_encodeNat (d : ℕ) : d < 2 ^ (encodeNat d).length := by
  have h : (encodeNat d).length = Nat.size d := by
    rw [encodeNat, length_encodeNum, Num.natSize_to_nat, Num.to_of_nat]
  rw [h]; exact Nat.lt_size_self d

/-- `(1 + log d) ^ c₀ < d` for some non-square `d`, whatever `c₀ > 0`. -/
theorem exists_rpow_log_lt (c₀ : ℝ) (hc : 0 < c₀) :
    ∃ d : ℕ, ¬IsSquare d ∧ (1 + Real.log d) ^ c₀ < d := by
  have h := (isLittleO_log_rpow_rpow_atTop c₀ one_pos).def
    (c := (2 ^ c₀)⁻¹ / 2) (by positivity)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (h.and (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  set m : ℕ := ⌈X⌉₊ + 1
  have hm : X ≤ m := (Nat.le_ceil X).trans (by simp [m])
  have hm1 : 1 ≤ m := by simp [m]
  refine ⟨m ^ 2 + 1, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have h1 : m < r := by nlinarith
    have h2 : r < m + 1 := by nlinarith
    omega
  · set x : ℝ := ((m ^ 2 + 1 : ℕ) : ℝ)
    have hxX : X ≤ x := by
      have : (m : ℝ) ≤ x := by simp only [x]; push_cast; nlinarith
      linarith
    obtain ⟨hle, hlog⟩ := hX x hxX
    have hx0 : 0 < x := by simp only [x]; positivity
    have hL : 0 ≤ Real.log x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL _),
      Real.rpow_one, abs_of_pos hx0] at hle
    have h2 : (1 + Real.log x) ^ c₀ ≤ (2 * Real.log x) ^ c₀ :=
      Real.rpow_le_rpow (by linarith) (by linarith) hc.le
    rw [Real.mul_rpow (by norm_num) hL] at h2
    have h3 : (2 : ℝ) ^ c₀ * Real.log x ^ c₀ ≤ x / 2 := by
      have h2pos : 0 < (2 : ℝ) ^ c₀ := by positivity
      calc (2 : ℝ) ^ c₀ * Real.log x ^ c₀ ≤ 2 ^ c₀ * ((2 ^ c₀)⁻¹ / 2 * x) :=
            mul_le_mul_of_nonneg_left hle h2pos.le
        _ = x / 2 := by field_simp
    linarith

section DoublingMachine

inductive DStack
  | inp | out | tmp
  deriving DecidableEq

/-- `DStack` is finite. -/
instance : Fintype DStack := ⟨{.inp, .out, .tmp}, fun k => by cases k <;> simp⟩

/-- The function labels of `doublingMachine`. -/
inductive DLabel
  | start | readBit | dbl | back
  deriving DecidableEq

/-- `DLabel` is finite. -/
instance : Fintype DLabel := ⟨{.start, .readBit, .dbl, .back}, fun k => by cases k <;> simp⟩

abbrev doublingMachine : FinTM2 where
  K := DStack
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := DLabel
  main := .start
  σ := Option Bool
  initialState := none
  m
    | .start => .push .out (fun _ => true) (.goto fun _ => .readBit)
    | .readBit => .pop .inp (fun _ v => v)
        (.branch (fun v => v.isSome) (.goto fun _ => .dbl) .halt)
    | .dbl => .pop .out (fun _ v => v)
        (.branch (fun v => v.isSome)
          (.push .tmp (fun _ => true) (.push .tmp (fun _ => true) (.goto fun _ => .dbl)))
          (.goto fun _ => .back))
    | .back => .pop .tmp (fun _ v => v)
        (.branch (fun v => v.isSome) (.push .out (fun _ => true) (.goto fun _ => .back))
          (.goto fun _ => .readBit))

def dStacks (i o t : List Bool) : DStack → List Bool
  | .inp => i
  | .out => o
  | .tmp => t

/-- The input stack of `dStacks`. -/
@[simp] theorem dStacks_inp (i o t : List Bool) : dStacks i o t .inp = i := rfl

/-- The output stack of `dStacks`. -/
@[simp] theorem dStacks_out (i o t : List Bool) : dStacks i o t .out = o := rfl

@[simp] theorem dStacks_tmp (i o t : List Bool) : dStacks i o t .tmp = t := rfl

/-- Replacing the input stack. -/
@[simp] theorem update_dStacks_inp (i o t x : List Bool) :
    Function.update (dStacks i o t) .inp x = dStacks x o t := by
  funext k; cases k <;> rfl

/-- Replacing the output stack. -/
@[simp] theorem update_dStacks_out (i o t x : List Bool) :
    Function.update (dStacks i o t) .out x = dStacks i x t := by
  funext k; cases k <;> rfl

@[simp] theorem update_dStacks_tmp (i o t x : List Bool) :
    Function.update (dStacks i o t) .tmp x = dStacks i o x := by
  funext k; cases k <;> rfl

/-- A configuration of `doublingMachine`. -/
abbrev dCfg (l : Option DLabel) (v : Option Bool) (i o t : List Bool) : doublingMachine.Cfg :=
  TM2.Cfg.mk l v (dStacks i o t)

local notation "F" => flip bind doublingMachine.step

/-- The start step pushes the first mark. -/
theorem dStep_start (v : Option Bool) (i o t : List Bool) :
    doublingMachine.step (dCfg (some .start) v i o t) =
      some (dCfg (some .readBit) v i (true :: o) t) := by
  simp [TM2.step, TM2.stepAux, dCfg]; rfl

/-- Reading an input bit starts the doubling loop. -/
theorem dStep_readBit_cons (v : Option Bool) (b : Bool) (i o t : List Bool) :
    doublingMachine.step (dCfg (some .readBit) v (b :: i) o t) =
      some (dCfg (some .dbl) (some b) i o t) := by
  simp [TM2.step, TM2.stepAux, dCfg]; rfl

/-- With the input exhausted the machine halts. -/
theorem dStep_readBit_nil (v : Option Bool) (o t : List Bool) :
    doublingMachine.step (dCfg (some .readBit) v [] o t) = some (dCfg none none [] o t) := by
  simp [TM2.step, TM2.stepAux, dCfg]; rfl

theorem dStep_dbl_cons (v : Option Bool) (b : Bool) (i o t : List Bool) :
    doublingMachine.step (dCfg (some .dbl) v i (b :: o) t) =
      some (dCfg (some .dbl) (some b) i o (true :: true :: t)) := by
  simp [TM2.step, TM2.stepAux, dCfg]; rfl

/-- The doubling loop ends when the output stack is empty. -/
theorem dStep_dbl_nil (v : Option Bool) (i t : List Bool) :
    doublingMachine.step (dCfg (some .dbl) v i [] t) = some (dCfg (some .back) none i [] t) := by
  simp [TM2.step, TM2.stepAux, dCfg]; rfl

theorem dStep_back_cons (v : Option Bool) (b : Bool) (i o t : List Bool) :
    doublingMachine.step (dCfg (some .back) v i o (b :: t)) =
      some (dCfg (some .back) (some b) i (true :: o) t) := by
  simp [TM2.step, TM2.stepAux, dCfg]; rfl

theorem dStep_back_nil (v : Option Bool) (i o : List Bool) :
    doublingMachine.step (dCfg (some .back) v i o []) =
      some (dCfg (some .readBit) none i o []) := by
  simp [TM2.step, TM2.stepAux, dCfg]; rfl

/-- The halting configuration with output `o`. -/
theorem dHaltList_eq (o : List Bool) : haltList doublingMachine o = dCfg none none [] o [] := by
  simp only [haltList, dCfg]
  congr 1; funext k; cases k <;> rfl

/-- The initial configuration on input `i`. -/
theorem dInitList_eq (i : List Bool) :
    initList doublingMachine i = dCfg (some .start) none i [] [] := by
  simp only [initList, dCfg]
  congr 1; funext k; cases k <;> rfl

/-- One iteration of the step function. -/
theorem dIterate_one (c : doublingMachine.Cfg) : F^[1] (some c) = doublingMachine.step c := rfl

/-- The step function on a configuration. -/
theorem dFlipBind_some (c : doublingMachine.Cfg) : F (some c) = doublingMachine.step c := rfl

/-- The doubling loop on `a` output marks takes `a + 1` steps. -/
theorem dRun_dbl (a : ℕ) (i t : List Bool) (v : Option Bool) :
    F^[a + 1] (some (dCfg (some .dbl) v i (List.replicate a true) t)) =
      some (dCfg (some .back) none i [] (List.replicate (2 * a) true ++ t)) := by
  induction a generalizing t v with
  | zero => exact dStep_dbl_nil v i t
  | succ a ih =>
    rw [Function.iterate_succ_apply, List.replicate_succ, dFlipBind_some, dStep_dbl_cons, ih]
    simp [Nat.mul_succ, List.replicate_add]

theorem dRun_back (b : ℕ) (i o : List Bool) (v : Option Bool) :
    F^[b + 1] (some (dCfg (some .back) v i o (List.replicate b true))) =
      some (dCfg (some .readBit) none i (List.replicate b true ++ o) []) := by
  induction b generalizing o v with
  | zero => exact dStep_back_nil v i o
  | succ b ih =>
    rw [Function.iterate_succ_apply, List.replicate_succ, dFlipBind_some, dStep_back_cons, ih,
      List.append_cons, ← List.replicate_succ', List.replicate_succ, List.cons_append]

/-- The number of steps `doublingMachine` takes from `readBit` with `n` input bits left
and `a` marks on the output stack. -/
def dRunTime : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, a => dRunTime n (2 * a) + (2 * a + 1 + (a + 1 + 1))

/-- From `readBit` with input `i` and `a` marks the machine halts with `a · 2 ^ |i|`
marks. -/
theorem dRun_readBit (i : List Bool) (a : ℕ) (v : Option Bool) :
    F^[dRunTime i.length a] (some (dCfg (some .readBit) v i (List.replicate a true) [])) =
      some (haltList doublingMachine (List.replicate (a * 2 ^ i.length) true)) := by
  induction i generalizing a v with
  | nil => rw [dHaltList_eq]; exact (dStep_readBit_nil v _ []).trans (by simp)
  | cons b i ih =>
    simp only [List.length_cons, dRunTime]
    rw [Function.iterate_add_apply _ (dRunTime _ _), Function.iterate_add_apply _ (2 * a + 1),
      Function.iterate_add_apply _ (a + 1) 1, dIterate_one, dStep_readBit_cons, dRun_dbl,
      List.append_nil, dRun_back, List.append_nil, ih, pow_succ, mul_comm 2 a, mul_assoc,
      mul_comm 2]

/-- On input `i` the machine halts with `2 ^ |i|` marks. -/
theorem dRun (i : List Bool) :
    F^[dRunTime i.length 1 + 1] (some (initList doublingMachine i)) =
      some (haltList doublingMachine (List.replicate (2 ^ i.length) true)) := by
  rw [Function.iterate_add_apply, dInitList_eq, dIterate_one, dStep_start]
  simpa using dRun_readBit i 1 none

/-- `doublingMachine` as an algorithm computing `d ↦ 2 ^ (bit length of d)` in unary. -/
def doublingComputer : TM2ComputableInTime encodeNat (fun n : ℕ => List.replicate n true)
    (fun d => 2 ^ (encodeNat d).length) where
  tm := doublingMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time n := dRunTime n 1 + 1
  outputsFun d :=
    { steps := dRunTime (encodeNat d).length 1 + 1
      evals_in_steps := by simpa using dRun (encodeNat d)
      steps_le_m := le_rfl }

def dSize (c : doublingMachine.Cfg) : ℕ := (c.stk .out).length + (c.stk .tmp).length

/-- `dSize` of a configuration. -/
theorem dSize_dCfg (l : Option DLabel) (v : Option Bool) (i o t : List Bool) :
    dSize (dCfg l v i o t) = o.length + t.length := rfl

/-- Each step adds at most one mark. -/
theorem dSize_step (c c' : doublingMachine.Cfg) (h : doublingMachine.step c = some c') :
    dSize c' ≤ dSize c + 1 := by
  obtain ⟨l, v, S⟩ := c
  have hS : S = dStacks (S .inp) (S .out) (S .tmp) := by funext k; cases k <;> rfl
  rw [hS] at h ⊢
  generalize S .inp = i, S .out = o, S .tmp = t at h ⊢
  change doublingMachine.step (dCfg l v i o t) = some c' at h
  rw [dSize_dCfg]
  rcases l with _ | ⟨_ | _ | _ | _⟩
  · cases h
  · rw [dStep_start] at h; cases h; simp only [dSize_dCfg, List.length_cons]; omega
  · rcases i with _ | ⟨b, i⟩
    · rw [dStep_readBit_nil] at h; cases h; rw [dSize_dCfg]; omega
    · rw [dStep_readBit_cons] at h; cases h; rw [dSize_dCfg]; omega
  · rcases o with _ | ⟨b, o⟩
    · rw [dStep_dbl_nil] at h; cases h; rw [dSize_dCfg]; omega
    · rw [dStep_dbl_cons] at h; cases h; simp only [dSize_dCfg, List.length_cons]; omega
  · rcases t with _ | ⟨b, t⟩
    · rw [dStep_back_nil] at h; cases h; rw [dSize_dCfg]; omega
    · rw [dStep_back_cons] at h; cases h; simp only [dSize_dCfg, List.length_cons]; omega

/-- A halted run stays halted. -/
theorem dIterate_none (k : ℕ) : F^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

/-- `k` steps add at most `k` marks. -/
theorem dSize_iterate (k : ℕ) (c c' : doublingMachine.Cfg) (h : F^[k] (some c) = some c') :
    dSize c' ≤ dSize c + k := by
  induction k generalizing c with
  | zero => cases h; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, dFlipBind_some] at h
    cases hc : doublingMachine.step c with
    | none => rw [hc, dIterate_none] at h; cases h
    | some c'' => rw [hc] at h; have := ih c'' h; have := dSize_step c c'' hc; omega

end DoublingMachine

/-- `(9, 4)` solves `x² = 5y² + 1` in positive integers (`81 = 5 · 16 + 1`).
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §1, unnumbered.
Catalogue: nt-def-pell-s-equation-2. -/
theorem isPosSolution_five : IsPosSolution 5 9 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Non-instance: the trivial solution `(1, 0)` is not a solution in positive integers.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §1, unnumbered.
Catalogue: nt-def-pell-s-equation-2. -/
theorem not_isPosSolution_trivial : ¬IsPosSolution 5 1 0 := by
  rintro ⟨-, h, -⟩
  exact lt_irrefl _ h

/-- Non-instance: `(−9, 4)` satisfies the equation but is not a positive solution.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §1, unnumbered.
Catalogue: nt-def-pell-s-equation-2. -/
theorem not_isPosSolution_neg : ¬IsPosSolution 5 (-9) 4 := by
  rintro ⟨h, -, -⟩
  norm_num at h

/-- For `d = 14` the fundamental solution is `x₁ = 15`, `y₁ = 4`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §1, unnumbered.
Catalogue: nt-def-fundamental-solution-of-pell-s-equation. -/
theorem fundamentalSolution_fourteen :
    (fundamentalSolution 14).x = 15 ∧ (fundamentalSolution 14).y = 4 := by
  have h : ∃ a : Solution₁ 14, IsFundamental a := ⟨_, isFundamental_fourteen⟩
  have e : fundamentalSolution 14 = Solution₁.mk 15 4 (by norm_num) := by
    unfold fundamentalSolution
    rw [dif_pos h]
    exact h.choose_spec.subsingleton isFundamental_fourteen
  rw [e]; simp

/-- For `d = 2` the fundamental solution is `3 + 2√2`, the square of the unit `1 + √2` of norm `−1`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §1, unnumbered.
Catalogue: nt-def-fundamental-solution-of-pell-s-equation. -/
theorem fundamentalSolution_two :
    (fundamentalSolution 2).x = 3 ∧ (fundamentalSolution 2).y = 2 := by
  have h : ∃ a : Solution₁ 2, IsFundamental a := ⟨_, isFundamental_two⟩
  have e : fundamentalSolution 2 = Solution₁.mk 3 2 (by norm_num) := by
    unfold fundamentalSolution
    rw [dif_pos h]
    exact h.choose_spec.subsingleton isFundamental_two
  rw [e]; simp

/-- Degenerate: for the square `d = 4` there is no fundamental solution; the value is `1`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §1, unnumbered.
Catalogue: nt-def-fundamental-solution-of-pell-s-equation. -/
theorem fundamentalSolution_four : fundamentalSolution 4 = 1 := by
  have h : ¬∃ a : Solution₁ 4, IsFundamental a := fun ⟨_, ha⟩ ↦ ha.d_nonsquare ⟨2, by norm_num⟩
  unfold fundamentalSolution
  rw [dif_neg h]

/-- The machine that returns its binary input `d` (one step) runs in polynomial time:
`1 ≤ 1 + log d`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §3, unnumbered.
Catalogue: nt-def-polynomial-time-algorithm-2. -/
theorem isPolynomialTime_id : IsPolynomialTime (idComputableInTime encodeNat) := by
  refine ⟨1, one_pos, fun d _ ↦ ⟨{ steps := 1, evals_in_steps := rfl, steps_le_m := ?_ }⟩⟩
  rw [Real.rpow_one, Nat.one_le_floor_iff]
  have := Real.log_natCast_nonneg d
  linarith

/-- Non-instance: the machine `doublingMachine`, which on binary `d` writes `2 ^ (bit length of d)`
marks in unary and so runs for more than `d` steps (each step adds at most one mark), does not run
in polynomial time: time polynomial in `d` is exponential in the input length.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §3, unnumbered.
Catalogue: nt-def-polynomial-time-algorithm-2. -/
theorem not_isPolynomialTime_doubling : ¬IsPolynomialTime doublingComputer := by
  rintro ⟨c₀, hc, h⟩
  obtain ⟨d, hd, hlt⟩ := exists_rpow_log_lt c₀ hc
  obtain ⟨hrun⟩ := h d hd
  have h1 := dSize_iterate _ _ _ hrun.evals_in_steps
  have h2 := hrun.steps_le_m
  have h3 := lt_two_pow_length_encodeNat d
  have h4 : ⌊(1 + Real.log d) ^ c₀⌋₊ < d := by
    have := Real.log_natCast_nonneg d
    exact (Nat.floor_lt (Real.rpow_nonneg (by linarith) _)).2 hlt
  simp [doublingComputer, dHaltList_eq, dInitList_eq, dSize_dCfg] at h1
  omega

/-- `R₁₄ = log (15 + 4√14)`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §3, unnumbered.
Catalogue: nt-def-regulator. -/
theorem regulator_fourteen : regulator 14 = Real.log (15 + 4 * √14) := by
  obtain ⟨hx, hy⟩ := fundamentalSolution_fourteen
  rw [regulator, hx, hy]
  norm_num

/-- Degenerate: for the square `d = 4` the regulator is `log 1 = 0`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §3, unnumbered.
Catalogue: nt-def-regulator. -/
theorem regulator_four : regulator 4 = 0 := by
  rw [regulator, fundamentalSolution_four]
  simp

/-- `R₂ = log (3 + 2√2) = 2 log (1 + √2)`: twice the regulator `log (1 + √2)` of `ℤ[√2]^×`, since
the fundamental unit `1 + √2` has norm `−1`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §3, unnumbered.
Catalogue: nt-def-regulator. -/
theorem regulator_two : regulator 2 = 2 * Real.log (1 + √2) := by
  obtain ⟨hx, hy⟩ := fundamentalSolution_two
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : (1 + √(2 : ℝ)) ^ 2 = 3 + 2 * √2 := by linear_combination hs
  rw [regulator, hx, hy,
    show (2 : ℝ) * Real.log (1 + √2) = Real.log ((1 + √2) ^ 2) by rw [Real.log_pow]; norm_num, e]
  norm_num

/-- The factor `(15 + 4√14) ^ 1`, the fundamental solution of `x² − 14 y² = 1` as a
one-factor power product (`a = 15`, `b = 4`, `n = 1`; both `a, b ≠ 0`).
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §5, unnumbered.
Catalogue: nt-def-power-product. -/
def factorFourteen : PowerProduct.Factor :=
  ⟨15, 4, 1, by norm_num, Or.inl (by norm_num)⟩

/-- The model factor evaluates, as a one-factor power product, to `15 + 4√14`. -/
theorem eval_factorFourteen : PowerProduct.eval 14 [factorFourteen] = ⟨15, 4⟩ := by
  simp only [PowerProduct.eval, factorFourteen, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, zpow_one]
  ext <;> norm_num

/-- Degenerate: the empty power product (`t = 0`) represents `1`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §5, unnumbered.
Catalogue: nt-def-power-product. -/
theorem eval_nil : PowerProduct.eval 14 [] = 1 := by
  simp [PowerProduct.eval]

/-- The power product `(15 + 4√14)⁻¹` represents `15 − 4√14` (the fundamental solution has norm
`1`).
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §5, unnumbered.
Catalogue: nt-def-power-product. -/
theorem eval_inv_fourteen :
    PowerProduct.eval 14 [⟨15, 4, -1, by norm_num, Or.inl (by norm_num)⟩] = ⟨15, -4⟩ := by
  simp only [PowerProduct.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, zpow_neg, zpow_one]
  apply inv_eq_of_mul_eq_one_right
  ext <;> norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- The expression `(15 + 4√14)¹` has length `log 1 + log (15 + 4√14) = R₁₄`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 11, prose.
Catalogue: nt-def-length-of-a-power-product-expression. -/
theorem length_fourteen :
    PowerProduct.length 14 [⟨15, 4, 1, by norm_num, Or.inl (by norm_num)⟩] = regulator 14 := by
  rw [regulator_fourteen]
  norm_num [PowerProduct.length]

/-- The expression `(15 + 4√14)⁻²` has length `log 2 + R₁₄` (logarithmic in the exponent).
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 11, prose.
Catalogue: nt-def-length-of-a-power-product-expression. -/
theorem length_fourteen_neg_two :
    PowerProduct.length 14 [⟨15, 4, -2, by norm_num, Or.inl (by norm_num)⟩] =
      Real.log 2 + regulator 14 := by
  rw [regulator_fourteen]
  norm_num [PowerProduct.length]

/-- Degenerate: the empty expression (`t = 0`, the empty product) has length `0`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 11, prose.
Catalogue: nt-def-length-of-a-power-product-expression. -/
theorem length_nil (d : ℤ) : PowerProduct.length d [] = 0 := by
  simp [PowerProduct.length]

/-- Degenerate: the boundary factor `(1 + 0√14)⁻¹` (`|n| = 1`, base `1`) has length
`log 1 + log 1 = 0`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 11, prose.
Catalogue: nt-def-length-of-a-power-product-expression. -/
theorem length_one_inv :
    PowerProduct.length 14 [⟨1, 0, -1, by norm_num, Or.inl (by norm_num)⟩] = 0 := by
  norm_num [PowerProduct.length]

/-- `ξ₀ = ⌊√14⌋ + √14 = 3 + √14`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 12, prose.
Catalogue: nt-con-infrastructure. -/
theorem completeQuotient_fourteen_zero : completeQuotient 14 0 = 3 + √14 := by
  have ⟨h1, h2⟩ := sqrt14_bounds
  show (⌊√((14 : ℤ) : ℝ)⌋ : ℝ) + √((14 : ℤ) : ℝ) = 3 + √14
  have : ⌊√(14 : ℝ)⌋ = 3 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  push_cast
  rw [this]; norm_num

/-- `ξ₁ = 1 / (ξ₀ − 6) = (√14 + 3) / 5`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 12, prose.
Catalogue: nt-con-infrastructure. -/
theorem completeQuotient_fourteen_one : completeQuotient 14 1 = (√14 + 3) / 5 := by
  have ⟨h1, h2⟩ := sqrt14_bounds
  have hs : √(14 : ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  refine cq_succ_eq (m := 6) completeQuotient_fourteen_zero (by push_cast; linarith)
    (by push_cast; linarith) ?_
  push_cast
  linear_combination (1 / 5 : ℝ) * hs

/-- `ξ₂ = (√14 + 2) / 2`. -/
theorem cq14_two : completeQuotient 14 2 = (√14 + 2) / 2 := by
  have ⟨h1, h2⟩ := sqrt14_bounds
  have hs : √(14 : ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  refine cq_succ_eq (m := 1) completeQuotient_fourteen_one (by push_cast; linarith)
    (by push_cast; linarith) ?_
  push_cast
  linear_combination (1 / 10 : ℝ) * hs

/-- `ξ₃ = (√14 + 2) / 5`. -/
theorem cq14_three : completeQuotient 14 3 = (√14 + 2) / 5 := by
  have ⟨h1, h2⟩ := sqrt14_bounds
  have hs : √(14 : ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  refine cq_succ_eq (m := 2) cq14_two (by push_cast; linarith) (by push_cast; linarith) ?_
  push_cast
  linear_combination (1 / 10 : ℝ) * hs

/-- Pure periodicity for `d = 14`: `ξ₄ = ξ₀` (the expansion of `⌊√14⌋ + √14` has no pre-period).
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 12, prose.
Catalogue: nt-con-infrastructure. -/
theorem completeQuotient_fourteen_four : completeQuotient 14 4 = completeQuotient 14 0 := by
  have ⟨h1, h2⟩ := sqrt14_bounds
  have hs : √(14 : ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [completeQuotient_fourteen_zero]
  refine cq_succ_eq (m := 1) cq14_three (by push_cast; linarith) (by push_cast; linarith) ?_
  push_cast
  linear_combination (1 / 5 : ℝ) * hs

/-- The complete quotients for `d = 14` have period `4`. -/
theorem cq14_mod (n : ℕ) : completeQuotient 14 n = completeQuotient 14 (n % 4) := by
  have hp : ∀ k, completeQuotient 14 (k + 4) = completeQuotient 14 k := by
    intro k
    induction k with
    | zero => exact completeQuotient_fourteen_four
    | succ k ih =>
      show (Int.fract (completeQuotient 14 (k + 4)))⁻¹ = (Int.fract (completeQuotient 14 k))⁻¹
      rw [ih]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 4 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      rw [hp k, ih k (by omega), Nat.add_mod_right]

/-- The floors `6, 1, 2, 1` of `ξ₀, …, ξ₃` for `d = 14`. -/
def b14 : ℕ → ℤ
  | 0 => 6
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | _ => 0

/-- The floors of `ξ₀, …, ξ₃` for `d = 14`, and their nonzero fractional parts. -/
theorem cq14_floor_fract (j : ℕ) (hj : j < 4) :
    ⌊completeQuotient 14 j⌋ = b14 j ∧
      Int.fract (completeQuotient 14 j) ≠ 0 := by
  have ⟨h1, h2⟩ := sqrt14_bounds
  have hs : √(14 : ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  interval_cases j
  · rw [completeQuotient_fourteen_zero]
    refine ⟨Int.floor_eq_iff.2 ⟨by simp only [b14]; push_cast; linarith,
      by simp only [b14]; push_cast; linarith⟩,
      fract_ne_zero_of (m := 6) (y := (√14 + 3) / 5) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linear_combination (1 / 5 : ℝ) * hs)⟩
  · rw [completeQuotient_fourteen_one]
    refine ⟨Int.floor_eq_iff.2 ⟨by simp only [b14]; push_cast; linarith,
      by simp only [b14]; push_cast; linarith⟩,
      fract_ne_zero_of (m := 1) (y := (√14 + 2) / 2) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linear_combination (1 / 10 : ℝ) * hs)⟩
  · rw [cq14_two]
    refine ⟨Int.floor_eq_iff.2 ⟨by simp only [b14]; push_cast; linarith,
      by simp only [b14]; push_cast; linarith⟩,
      fract_ne_zero_of (m := 2) (y := (√14 + 2) / 5) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linear_combination (1 / 10 : ℝ) * hs)⟩
  · rw [cq14_three]
    refine ⟨Int.floor_eq_iff.2 ⟨by simp only [b14]; push_cast; linarith,
      by simp only [b14]; push_cast; linarith⟩,
      fract_ne_zero_of (m := 1) (y := 3 + √14) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linear_combination (1 / 5 : ℝ) * hs)⟩

/-- No complete quotient for `d = 14` is an integer. -/
theorem cq14_fract_ne_zero (k : ℕ) : Int.fract (completeQuotient 14 k) ≠ 0 := by
  rw [cq14_mod]; exact (cq14_floor_fract _ (Nat.mod_lt _ (by norm_num))).2

/-- The floor of the `k`-th complete quotient for `d = 14`. -/
theorem cq14_floor (k : ℕ) :
    ⌊completeQuotient 14 k⌋ = b14 (k % 4) := by
  rw [cq14_mod]; exact (cq14_floor_fract _ (Nat.mod_lt _ (by norm_num))).1

/-- The expansion of `⌊√14⌋ + √14` has least period `4`. -/
theorem period_fourteen :
    (GenContFract.of ((⌊√((14 : ℤ) : ℝ)⌋ : ℝ) + √((14 : ℤ) : ℝ))).period = 4 := by
  show (GenContFract.of (completeQuotient 14 0)).period = 4
  have hs := of_get?_eq 14 cq14_fract_ne_zero
  have hnt : ¬(GenContFract.of (completeQuotient 14 0)).Terminates :=
    not_terminates_of fun n ↦ ⟨_, hs n⟩
  have h4 : (GenContFract.of (completeQuotient 14 0)).IsPeriod 4 := by
    refine ⟨hnt, by norm_num, 0, fun n _ ↦ ?_⟩
    rw [hs, hs, cq14_floor, cq14_floor]
    congr 4; omega
  apply le_antisymm (Nat.sInf_le h4)
  apply le_csInf ⟨4, h4⟩
  intro h hh
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨-, hpos, N, hN⟩ := hh
  have key : ∀ j i : ℕ, j < 4 → i < 4 → j + h = i → b14 ((i + 1) % 4) = b14 ((j + 1) % 4) := by
    intro j i hj hi hji
    have := hN (4 * N + j) (by omega)
    rw [hs, hs, cq14_floor, cq14_floor] at this
    have e1 : (4 * N + j + h + 1) % 4 = (i + 1) % 4 := by omega
    have e2 : (4 * N + j + 1) % 4 = (j + 1) % 4 := by omega
    rw [e1, e2] at this
    simp only [Option.some.injEq, Pair.mk.injEq, true_and] at this
    exact_mod_cast this
  interval_cases h
  · exact absurd (key 0 1 (by norm_num) (by norm_num) rfl) (by decide)
  · exact absurd (key 1 3 (by norm_num) (by norm_num) rfl) (by decide)
  · exact absurd (key 0 3 (by norm_num) (by norm_num) rfl) (by decide)

/-- `ξ₀ = 1 + √2` and `ξ₁ = ξ₀` for `d = 2`. -/
theorem cq2_zero : completeQuotient 2 0 = 1 + √2 := by
  have ⟨h1, h2⟩ := sqrt2_bounds
  show (⌊√((2 : ℤ) : ℝ)⌋ : ℝ) + √((2 : ℤ) : ℝ) = 1 + √2
  have : ⌊√(2 : ℝ)⌋ = 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  push_cast
  rw [this]; norm_num

/-- Every complete quotient for `d = 2` is `1 + √2`. -/
theorem cq2_all (k : ℕ) : completeQuotient 2 k = 1 + √2 := by
  have ⟨h1, h2⟩ := sqrt2_bounds
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction k with
  | zero => exact cq2_zero
  | succ k ih =>
    refine cq_succ_eq (m := 2) ih (by push_cast; linarith) (by push_cast; linarith) ?_
    push_cast
    linear_combination hs

/-- The data of `d = 2`: floor `2` and nonzero fractional part of every `ξ_k`. -/
theorem cq2_floor_fract (k : ℕ) :
    ⌊completeQuotient 2 k⌋ = 2 ∧ Int.fract (completeQuotient 2 k) ≠ 0 := by
  have ⟨h1, h2⟩ := sqrt2_bounds
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [cq2_all]
  exact ⟨Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩,
    fract_ne_zero_of (m := 2) (y := 1 + √2) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linear_combination hs)⟩

/-- For `d = 2` (`√2 = [1; 2, 2, …]`, odd period `1`) the method truncates at the end of the second
period and returns `(3, 2)`, the fundamental solution; the first period alone gives `(1, 1)`, a
solution of `x² − 2y² = −1`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §1, unnumbered.
Catalogue: nt-con-continued-fraction-method-for-solving-pell-s-equation. -/
theorem cfMethod_two : cfMethod 2 = (3, 2) := by
  have hs := of_get?_eq 2 fun k ↦ (cq2_floor_fract k).2
  have hnt : ¬(GenContFract.of (completeQuotient 2 0)).Terminates :=
    not_terminates_of fun n ↦ ⟨_, hs n⟩
  have h1 : (GenContFract.of (completeQuotient 2 0)).IsPeriod 1 :=
    ⟨hnt, one_pos, 0, fun n _ ↦ by rw [hs, hs, (cq2_floor_fract _).1, (cq2_floor_fract _).1]⟩
  have hp : (GenContFract.of ((⌊√((2 : ℤ) : ℝ)⌋ : ℝ) + √((2 : ℤ) : ℝ))).period = 1 := by
    show (GenContFract.of (completeQuotient 2 0)).period = 1
    refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨1, h1⟩ fun h hh ↦ hh.2.1)
  have hs' := of_sqrt_get?_eq 2 fun k ↦ (cq2_floor_fract k).2
  have hh : (GenContFract.of √((2 : ℤ) : ℝ)).h = 1 := by
    rw [of_h_eq_floor]
    have ⟨h1, h2⟩ := sqrt2_bounds
    have : ⌊√((2 : ℤ) : ℝ)⌋ = 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [this]; norm_num
  have hs0 := hs' 0
  rw [(cq2_floor_fract 1).1] at hs0
  have hn : (GenContFract.of √((2 : ℤ) : ℝ)).nums 1 = 3 := by
    rw [first_num_eq hs0, hh]; norm_num
  have hd : (GenContFract.of √((2 : ℤ) : ℝ)).dens 1 = 2 := by
    rw [first_den_eq hs0]; norm_num
  simp only [cfMethod]
  rw [hp, show (if Even 1 then 1 - 1 else 2 * 1 - 1 : ℕ) = 1 by decide, hn, hd]
  norm_num

/-- For `d = 14` (`√14 = [3; 1, 2, 1, 6, …]`, even period `4`) truncation after one period
gives the convergent `[3; 1, 2, 1] = 15/4` and the fundamental solution `(15, 4)`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §1, unnumbered.
Catalogue: nt-con-continued-fraction-method-for-solving-pell-s-equation. -/
theorem cfMethod_fourteen : cfMethod 14 = (15, 4) := by
  have hs := of_sqrt_get?_eq 14 cq14_fract_ne_zero
  have hh : (GenContFract.of √((14 : ℤ) : ℝ)).h = 3 := by
    rw [of_h_eq_floor]
    have ⟨h1, h2⟩ := sqrt14_bounds
    have : ⌊√((14 : ℤ) : ℝ)⌋ = 3 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [this]; norm_num
  have s0 : (GenContFract.of √((14 : ℤ) : ℝ)).s.get? 0 = some ⟨1, 1⟩ := by
    rw [hs 0, cq14_floor]; norm_num [b14]
  have s1 : (GenContFract.of √((14 : ℤ) : ℝ)).s.get? 1 = some ⟨1, 2⟩ := by
    rw [hs 1, cq14_floor]; norm_num [b14]
  have s2 : (GenContFract.of √((14 : ℤ) : ℝ)).s.get? 2 = some ⟨1, 1⟩ := by
    rw [hs 2, cq14_floor]; norm_num [b14]
  have n1 : (GenContFract.of √((14 : ℤ) : ℝ)).nums 1 = 4 := by
    rw [first_num_eq s0, hh]; norm_num
  have d1 : (GenContFract.of √((14 : ℤ) : ℝ)).dens 1 = 1 := by
    rw [first_den_eq s0]
  have n2 : (GenContFract.of √((14 : ℤ) : ℝ)).nums 2 = 11 := by
    rw [nums_recurrence s1 (zeroth_num_eq_h.trans hh) n1]; norm_num
  have d2 : (GenContFract.of √((14 : ℤ) : ℝ)).dens 2 = 3 := by
    rw [dens_recurrence s1 zeroth_den_eq_one d1]; norm_num
  have n3 : (GenContFract.of √((14 : ℤ) : ℝ)).nums 3 = 15 := by
    rw [nums_recurrence s2 n1 n2]; norm_num
  have d3 : (GenContFract.of √((14 : ℤ) : ℝ)).dens 3 = 4 := by
    rw [dens_recurrence s2 d1 d2]; norm_num
  simp only [cfMethod]
  rw [period_fourteen, show (if Even 4 then 4 - 1 else 2 * 4 - 1 : ℕ) = 3 by decide, n3, d3]
  norm_num

/-- Degenerate: for the square `d = 4` the expansion of `⌊√4⌋ + √4 = 4` terminates, the period is
`l = 0`, and the method returns the junk `(⌊√4⌋, 1) = (2, 1)`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §1, unnumbered.
Catalogue: nt-con-continued-fraction-method-for-solving-pell-s-equation. -/
theorem cfMethod_four : cfMethod 4 = (2, 1) := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hnil : (GenContFract.of (4 : ℝ)).s = Stream'.Seq.nil := by
    have := GenContFract.of_s_of_int (K := ℝ) 4
    push_cast at this
    exact this
  have hper : (GenContFract.of (4 : ℝ)).period = 0 := by
    unfold GenContFract.period
    have hempty : {l | (GenContFract.of (4 : ℝ)).IsPeriod l} = ∅ := by
      ext l
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      unfold GenContFract.IsPeriod
      rintro ⟨hnt, -⟩
      apply hnt
      refine ⟨0, ?_⟩
      change (GenContFract.of (4 : ℝ)).s.get? 0 = none
      rw [hnil]
      rfl
    rw [hempty, Nat.sInf_empty]
  unfold cfMethod
  norm_num [h4, hper, GenContFract.zeroth_num_eq_h, GenContFract.zeroth_den_eq_one,
    GenContFract.of_h_eq_floor]

/-- One period (`l = 4`, even) of `d = 14` goes exactly once round the circle:
`δ₄ = log (ξ₁ ξ₂ ξ₃ ξ₄) = log (15 + 4√14) = R₁₄`, so the fourth point is the origin again.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 12, prose.
Catalogue: nt-con-infrastructure. -/
theorem infrastructure_fourteen_four : infrastructure 14 4 = 0 := by
  have hs : √(14 : ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg (14 : ℝ)
  have hsum : ∑ j ∈ Finset.range 4, Real.log (completeQuotient 14 (j + 1)) = regulator 14 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
    rw [completeQuotient_fourteen_four, completeQuotient_fourteen_zero,
      completeQuotient_fourteen_one, cq14_two, cq14_three,
      regulator_fourteen, ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    linear_combination ((√14 ^ 2 + 10 * √14 + 51) / 50 : ℝ) * hs
  simp only [infrastructure]
  rw [hsum]
  exact AddCircle.coe_period (p := regulator 14)

/-- For `d = 2` the period has odd length `l = 1`: one period goes only half way round the circle of
circumference `R₂ = 2 log (1 + √2)`, so `δ₁ = log (1 + √2)` is not the origin.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 12, prose.
Catalogue: nt-con-infrastructure. -/
theorem infrastructure_two_one_ne_zero : infrastructure 2 1 ≠ 0 := by
  obtain ⟨h1, -⟩ := sqrt2_bounds
  have hL : 0 < Real.log (1 + √2) := Real.log_pos (by linarith)
  have hR : 0 < regulator 2 := by rw [regulator_two]; positivity
  simp only [infrastructure, Finset.sum_range_one]
  rw [cq2_all, Ne, AddCircle.coe_eq_zero_of_pos_iff _ hR hL]
  rintro ⟨n, hn⟩
  rw [regulator_two, nsmul_eq_mul] at hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [Nat.cast_zero, zero_mul] at hn; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    nlinarith

/-- The first step of the period for `d = 14` is the ideal `ℤ + ℤ (3 + √14)/5`, generated by
`(3 + √14)/5`, so it sits at distance `δ₁ = log ((3 + √14)/5)`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 12, prose.
Catalogue: nt-con-infrastructure. -/
theorem infrastructure_fourteen_one :
    infrastructure 14 1 = ((Real.log ((√14 + 3) / 5) : ℝ) : AddCircle (regulator 14)) := by
  simp only [infrastructure, Finset.sum_range_one]
  rw [completeQuotient_fourteen_one]

/-- The steps of the period are principal ideals: `ℤ + ℤ ξ_k` is `ξ₁ ⋯ ξ_k` times `ℤ[√d]`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 12, prose.
Catalogue: nt-con-infrastructure. -/
theorem mem_step_iff (d : ℤ) (hfr : ∀ k, Int.fract (completeQuotient d k) ≠ 0) (k : ℕ) (x : ℝ) :
    (∃ a b : ℤ, x = a + b * completeQuotient d k) ↔
      ∃ a b : ℤ, x = (∏ j ∈ Finset.range k, completeQuotient d (j + 1)) * (a + b * √(d : ℝ)) := by
  induction k generalizing x with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, one_mul]
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a + b * ⌊√(d : ℝ)⌋, b, ?_⟩
      rw [completeQuotient]; push_cast; ring
    · rintro ⟨a, b, rfl⟩
      refine ⟨a - b * ⌊√(d : ℝ)⌋, b, ?_⟩
      rw [completeQuotient]; push_cast; ring
  | succ k ih =>
    have hf := hfr k
    have hx : completeQuotient d (k + 1) = (Int.fract (completeQuotient d k))⁻¹ := rfl
    have hm : completeQuotient d (k + 1) * Int.fract (completeQuotient d k) = 1 := by
      rw [hx, inv_mul_cancel₀ hf]
    have hfl : Int.fract (completeQuotient d k) =
      completeQuotient d k - ⌊completeQuotient d k⌋ := (Int.self_sub_floor _).symm
    have hne : completeQuotient d (k + 1) ≠ 0 := left_ne_zero_of_mul_eq_one hm
    rw [hfl] at hm
    have key : (∃ a b : ℤ, x = a + b * completeQuotient d (k + 1)) ↔
        ∃ a b : ℤ, (completeQuotient d (k + 1))⁻¹ * x = a + b * completeQuotient d k := by
      constructor
      · rintro ⟨a, b, rfl⟩
        refine ⟨b - a * ⌊completeQuotient d k⌋, a, ?_⟩
        rw [inv_mul_eq_iff_eq_mul₀ hne]
        push_cast
        linear_combination (-(a : ℝ)) * hm
      · rintro ⟨a, b, h⟩
        rw [inv_mul_eq_iff_eq_mul₀ hne] at h
        refine ⟨b, a + b * ⌊completeQuotient d k⌋, ?_⟩
        rw [h]; push_cast
        linear_combination (b : ℝ) * hm
    rw [key, ih]
    simp only [inv_mul_eq_iff_eq_mul₀ hne, Finset.prod_range_succ]
    refine exists₂_congr fun a b ↦ ?_
    rw [← mul_assoc, mul_comm (completeQuotient d (k + 1))]

/-- The `k`-th step sits at the logarithm of the generator `ξ₁ ⋯ ξ_k` of its ideal.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 12, prose.
Catalogue: nt-con-infrastructure. -/
theorem infrastructure_eq_log_generator (d : ℤ)
    (hfr : ∀ k, Int.fract (completeQuotient d k) ≠ 0) (k : ℕ) :
    infrastructure d k = ((Real.log (∏ j ∈ Finset.range k, completeQuotient d (j + 1)) : ℝ) :
      AddCircle (regulator d)) := by
  have h : ∀ j ∈ Finset.range k, completeQuotient d (j + 1) ≠ 0 := fun j _ ↦ inv_ne_zero (hfr j)
  rw [infrastructure, Real.log_prod h]

/-- The complete quotients `(2 + √7)/3` and `(1 + √7)/2` for `d = 7`. -/
theorem cq7_one_two : completeQuotient 7 1 = (2 + √7) / 3 ∧ completeQuotient 7 2 = (1 + √7) / 2 := by
  have hs : √(7 : ℝ) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg (7 : ℝ)
  have h1 : 2.6 < √(7 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √(7 : ℝ) < 2.7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have q0 : completeQuotient 7 0 = 2 + √7 := by
    have : ⌊√(7 : ℝ)⌋ = 2 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    simp [completeQuotient, this]
  have q1 : completeQuotient 7 1 = (2 + √7) / 3 := by
    refine cq_succ_eq (m := 4) q0 (by push_cast; linarith) (by push_cast; linarith) ?_
    push_cast
    linear_combination (1 / 3 : ℝ) * hs
  refine ⟨q1, cq_succ_eq (m := 1) q1 (by push_cast; linarith) (by push_cast; linarith) ?_⟩
  push_cast
  linear_combination (1 / 6 : ℝ) * hs

/-- For `d = 7` the second step is the ideal `ℤ + ℤ (1 + √7)/2 = ((3 + √7)/2) ℤ[√7]`, at distance
`log ((3 + √7)/2)`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 12, prose.
Catalogue: nt-con-infrastructure. -/
theorem infrastructure_seven_two :
    infrastructure 7 2 = ((Real.log ((3 + √7) / 2) : ℝ) : AddCircle (regulator 7)) := by
  have hs : √(7 : ℝ) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg (7 : ℝ)
  simp only [infrastructure, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceAdd]
  rw [cq7_one_two.1, cq7_one_two.2, ← Real.log_mul (by positivity) (by positivity)]
  congr 2
  linear_combination (1 / 6 : ℝ) * hs

end PellComputationalSanity
