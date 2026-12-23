/-
The biangle invariant of Bonahon and Wong on pictures: the relations between the elementary
pieces.
-/
import Canon.Lemmas.Skein.Biangle.Basic
import Canon.Lemmas.QuantumTrace.TriangleValues

/-!
# The biangle invariant on pictures: relations between the elementary pieces

The state sum `Skein.Biangle.eval` of the biangle invariant of Bonahon and Wong is computed here
on the short words that the moves between pictures in bridge position exchange: the two snake
moves, a small circle, the Kauffman relation for both crossings, the kinks on a through strand
and on an arc returning to either edge, the second and the third Reidemeister move, and a
crossing carried around a returning arc.  Every relation is stated for a picture that begins
with the word in question, at any height, whatever follows it.

Up to sign, the values of all the pieces are powers of the parameter `w` with integer exponents
(`Skein.IsQuantumTrace.unitPow`).  A relation compares the operators of two short words on one
basis vector, so its proof lists the signs of the two or three ends that the words touch and
collects the powers of `w`; where the relation has no hypothesis on the number of ends, both
words kill a state that has too few of them.

## Main results

* `Skein.Biangle.crossValue_eq`: the values of the crossing (Lemma 22 of *Quantum traces*).
* `Skein.Biangle.eval_snake`, `Skein.Biangle.eval_snake'`: the snake moves.
* `Skein.Biangle.eval_loop`: a small circle is worth `-(w⁻⁴ + w⁴)`.
* `Skein.Biangle.eval_cross`, `Skein.Biangle.eval_crossInv`: the Kauffman relation.
* `Skein.Biangle.eval_curl`, `Skein.Biangle.eval_returnRight_cross`,
  `Skein.Biangle.eval_cross_returnLeft` and the same with the opposite crossing: a kink is worth
  `-w⁻⁶` or `-w⁶`.
* `Skein.Biangle.eval_cross_crossInv`, `Skein.Biangle.eval_crossInv_cross`,
  `Skein.Biangle.eval_braid`: the second and the third Reidemeister move.
* `Skein.Biangle.eval_returnRight_cross_succ`, `Skein.Biangle.eval_cross_returnLeft_succ` and
  the same with the opposite crossing: a crossing turns around a returning arc and becomes the
  opposite crossing.
-/

open Skein.IsQuantumTrace (returnValue unitPow unitPow_mul unitPow_zero unitPow_natCast)

set_option linter.unusedSimpArgs false

noncomputable section

namespace Skein

namespace Biangle

variable {R : Type*} [CommRing R]

/-! ### Powers of the unit -/

/-- Two powers of the unit in front of an element of the ring make one power. -/
theorem unitPow_mul_assoc (w : Rˣ) (a b : ℤ) (r : R) :
    unitPow w a * (unitPow w b * r) = unitPow w (a + b) * r := by
  rw [← mul_assoc, unitPow_mul]

/-- A power of the inverse of the unit is the power of the unit with the opposite exponent. -/
theorem unitPow_inv (w : Rˣ) (n : ℤ) : unitPow w⁻¹ n = unitPow w (-n) := by
  simp [unitPow]

/-- The inverse of the unit is its power with the exponent `-1`. -/
theorem val_inv_eq_unitPow (w : Rˣ) : ((w⁻¹ : Rˣ) : R) = unitPow w (-1) := by
  simp [unitPow]

/-- The two signs are different. -/
theorem one_ne_neg_one : (1 : ℤˣ) ≠ -1 := by decide

/-- The two signs are different, in the other order. -/
theorem neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by decide

/-! ### The values of the pieces as powers of the unit -/

/-- The value of an arc returning to the left edge, in powers of `w`. -/
theorem returnValue_eq_unitPow (w : Rˣ) (ε₁ ε₂ : ℤˣ) :
    returnValue (R := R) w ε₁ ε₂ =
      if ε₁ = ε₂ then 0 else if ε₁ = 1 then -unitPow w (-5) else unitPow w (-1) := by
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
    simp only [returnValue, one_ne_neg_one, neg_one_ne_one, if_true, if_false,
      ← unitPow_natCast, unitPow_inv, val_inv_eq_unitPow, Nat.cast_ofNat]

/-- The value of an arc returning to the right edge, in powers of `w`. -/
theorem returnRightValue_eq_unitPow (w : Rˣ) (ε₁ ε₂ : ℤˣ) :
    returnRightValue (R := R) w ε₁ ε₂ =
      if ε₁ = ε₂ then 0 else if ε₁ = 1 then unitPow w 1 else -unitPow w 5 := by
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
    simp only [returnRightValue, returnValue, one_ne_neg_one, neg_one_ne_one, if_true, if_false,
      ← unitPow_natCast, unitPow_inv, val_inv_eq_unitPow, Nat.cast_ofNat, mul_neg, neg_mul,
      neg_neg, mul_zero, unitPow_mul, Int.reduceAdd, Int.reduceNeg]

/-- The value of the crossing, in powers of `w` (the table of Lemma 22 of Bonahon–Wong). -/
theorem crossValue_eq_unitPow (w : Rˣ) (ε₁ ε₂ ε₁' ε₂' : ℤˣ) :
    crossValue (R := R) w ε₁ ε₂ ε₁' ε₂' =
      if ε₁ = ε₂ ∧ ε₁' = ε₁ ∧ ε₂' = ε₁ then unitPow w (-2)
      else if ε₁ = -1 ∧ ε₂ = 1 ∧ ε₁' = -1 ∧ ε₂' = 1 then unitPow w (-2) + -unitPow w 6
      else if ε₁ = ε₂' ∧ ε₂ = ε₁' ∧ ε₁ ≠ ε₂ then unitPow w 2
      else 0 := by
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε₁' with rfl | rfl <;>
    rcases Int.units_eq_one_or ε₂' with rfl | rfl <;>
    simp only [crossValue, returnRightValue, returnValue, one_ne_neg_one, neg_one_ne_one, if_true,
      if_false, and_self, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true,
      ← unitPow_natCast, unitPow_inv, val_inv_eq_unitPow, Nat.cast_ofNat, mul_neg, neg_mul,
      neg_neg, mul_zero, zero_mul, add_zero, zero_add, neg_zero, unitPow_mul, Int.reduceAdd,
      Int.reduceNeg, add_neg_cancel]

/-- The value of the opposite crossing, in powers of `w`. -/
theorem crossInvValue_eq_unitPow (w : Rˣ) (ε₁ ε₂ ε₁' ε₂' : ℤˣ) :
    crossInvValue (R := R) w ε₁ ε₂ ε₁' ε₂' =
      if ε₁ = ε₂ ∧ ε₁' = ε₁ ∧ ε₂' = ε₁ then unitPow w 2
      else if ε₁ = 1 ∧ ε₂ = -1 ∧ ε₁' = 1 ∧ ε₂' = -1 then unitPow w 2 + -unitPow w (-6)
      else if ε₁ = ε₂' ∧ ε₂ = ε₁' ∧ ε₁ ≠ ε₂ then unitPow w (-2)
      else 0 := by
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε₁' with rfl | rfl <;>
    rcases Int.units_eq_one_or ε₂' with rfl | rfl <;>
    simp only [crossInvValue, returnRightValue, returnValue, one_ne_neg_one, neg_one_ne_one,
      if_true, if_false, and_self, and_true, and_false, ne_eq, not_true_eq_false,
      not_false_eq_true, ← unitPow_natCast, unitPow_inv, val_inv_eq_unitPow, Nat.cast_ofNat,
      mul_neg, neg_mul, neg_neg, mul_zero, zero_mul, add_zero, zero_add, neg_zero, unitPow_mul,
      Int.reduceAdd, Int.reduceNeg, add_neg_cancel]

/-! ### Basis states -/

variable (R) in
/-- The basis vector of the state `s` in the free module over the states of an edge. -/
def ket (s : List ℤˣ) : List ℤˣ →₀ R := Finsupp.single s 1

/-- A state with a coefficient is that multiple of its basis vector. -/
theorem single_eq_smul_ket (s : List ℤˣ) (c : R) : Finsupp.single s c = c • ket R s := by
  simp [ket]

/-- The invariant of a picture that starts with the word `X`, in terms of the operator of `X`
on the basis vector of the state of the left edge. -/
theorem eval_append_eq_op (w : Rˣ) (X W : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (X ++ W) s t = op w W (op w X (ket R s)) t := by
  simp [eval, op_append, ket]

/-- Two words whose operators agree on a basis vector up to a scalar give pictures with
invariants that agree up to that scalar, whatever follows them. -/
theorem eval_append_of_op_ket (w : Rˣ) {X X' : List Slice} {s : List ℤˣ} {c : R}
    (h : op w X (ket R s) = c • op w X' (ket R s)) (W : List Slice) (t : List ℤˣ) :
    eval (R := R) w (X ++ W) s t = c * eval w (X' ++ W) s t := by
  rw [eval_append_eq_op, eval_append_eq_op, h, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The version of `Skein.Biangle.eval_append_of_op_ket` for a sum of two words. -/
theorem eval_append_of_op_ket_add (w : Rˣ) {X X₁ X₂ : List Slice} {s : List ℤˣ} {c₁ c₂ : R}
    (h : op w X (ket R s) = c₁ • op w X₁ (ket R s) + c₂ • op w X₂ (ket R s)) (W : List Slice)
    (t : List ℤˣ) :
    eval (R := R) w (X ++ W) s t = c₁ * eval w (X₁ ++ W) s t + c₂ * eval w (X₂ ++ W) s t := by
  rw [eval_append_eq_op, eval_append_eq_op, eval_append_eq_op, h, map_add, map_smul, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]

/-- The states in the image of a state under a slice have the number of ends that the piece
prescribes. -/
theorem Slice.apply_mem_supported (w : Rˣ) (x : Slice) (s : List ℤˣ) :
    x.apply (R := R) w s ∈ Finsupp.supported R R
      {u : List ℤˣ | u.length = s.length - x.piece.source + x.piece.target} := by
  unfold Slice.apply
  split_ifs with h
  · refine list_sum_mem ?_
    intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    refine Finsupp.single_mem_supported R _ ?_
    have hv' := (Piece.mem_outStates _ v).mp hv
    simp only [Set.mem_ofPred_eq, List.length_append, List.length_take, List.length_drop]
    omega
  · exact Submodule.zero_mem _

/-- A word that does not fit on `n` ends kills every combination of states with `n` ends. -/
theorem op_eq_zero_of_not_fits (w : Rˣ) (W : List Slice) (n : ℕ) (h : ¬ Fits n W)
    (v : List ℤˣ →₀ R) (hv : v ∈ Finsupp.supported R R {u : List ℤˣ | u.length = n}) :
    op w W v = 0 := by
  induction W generalizing n v with
  | nil => exact absurd trivial h
  | cons x W ih =>
    rw [op_cons, LinearMap.comp_apply]
    have hsupp : ∀ u ∈ v.support, u.length = n := fun u hu =>
      (Finsupp.mem_supported R v).mp hv hu
    have hop : x.op w v = v.sum fun u c => c • x.apply w u := by
      simp [Slice.op, Finsupp.lift_apply]
    by_cases hx : x.below + x.piece.source ≤ n
    · have hW : ¬ Fits (n - x.piece.source + x.piece.target) W := fun hW => h ⟨hx, hW⟩
      refine ih _ hW _ ?_
      rw [hop]
      refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_
      have := x.apply_mem_supported (R := R) w u
      rwa [hsupp u hu] at this
    · have : x.op w v = 0 := by
        rw [hop]
        refine Finset.sum_eq_zero fun u hu => ?_
        show v u • x.apply w u = 0
        rw [Slice.apply_of_length_lt w x u (by rw [hsupp u hu]; omega), smul_zero]
      rw [this, map_zero]

/-- A word that does not fit on the ends of a state kills its basis vector. -/
theorem op_ket_eq_zero_of_not_fits (w : Rˣ) (W : List Slice) (s : List ℤˣ)
    (h : ¬ Fits s.length W) : op (R := R) w W (ket R s) = 0 :=
  op_eq_zero_of_not_fits w W s.length h _ (Finsupp.single_mem_supported R _ rfl)

/-! ### The slices on basis states -/

/-- An arc returning to the left edge above the ends of `a` removes the next two ends of a
state and multiplies its basis vector by the value of their signs. -/
theorem op_returnLeft_ket (w : Rˣ) (a b : List ℤˣ) (ε₂ ε₁ : ℤˣ) :
    Slice.op w ⟨a.length, .returnLeft⟩ (ket R (a ++ ε₂ :: ε₁ :: b)) =
      returnValue w ε₁ ε₂ • ket R (a ++ b) := by
  rw [ket, Slice.op_single, one_smul, Slice.apply_returnLeft w a.length a b ε₂ ε₁ rfl,
    single_eq_smul_ket]

/-- An arc returning to the right edge above the ends of `a` inserts two ends of opposite signs
into a state, in both orders, each with its value. -/
theorem op_returnRight_ket (w : Rˣ) (a b : List ℤˣ) :
    Slice.op w ⟨a.length, .returnRight⟩ (ket R (a ++ b)) =
      returnRightValue w (-1) 1 • ket R (a ++ 1 :: -1 :: b) +
        returnRightValue w 1 (-1) • ket R (a ++ -1 :: 1 :: b) := by
  rw [ket, Slice.op_single, one_smul, Slice.apply_returnRight w a.length a b rfl,
    single_eq_smul_ket, single_eq_smul_ket]

/-- A crossing above the ends of `a` sends the basis vector of a state to the combination of
the four states that differ from it at most on the next two ends, with the values of the
crossing as coefficients. -/
theorem op_cross_ket (w : Rˣ) (a b : List ℤˣ) (ε₂ ε₁ : ℤˣ) :
    Slice.op w ⟨a.length, .cross⟩ (ket R (a ++ ε₂ :: ε₁ :: b)) =
      crossValue w ε₁ ε₂ 1 1 • ket R (a ++ 1 :: 1 :: b) +
        (crossValue w ε₁ ε₂ (-1) 1 • ket R (a ++ 1 :: -1 :: b) +
          (crossValue w ε₁ ε₂ 1 (-1) • ket R (a ++ -1 :: 1 :: b) +
            crossValue w ε₁ ε₂ (-1) (-1) • ket R (a ++ -1 :: -1 :: b))) := by
  rw [ket, Slice.op_single, one_smul, Slice.apply_cross w a.length a b ε₂ ε₁ rfl,
    single_eq_smul_ket, single_eq_smul_ket, single_eq_smul_ket, single_eq_smul_ket]

/-- The opposite crossing above the ends of `a` sends the basis vector of a state to the
combination of the four states that differ from it at most on the next two ends, with the
values of the opposite crossing as coefficients. -/
theorem op_crossInv_ket (w : Rˣ) (a b : List ℤˣ) (ε₂ ε₁ : ℤˣ) :
    Slice.op w ⟨a.length, .crossInv⟩ (ket R (a ++ ε₂ :: ε₁ :: b)) =
      crossInvValue w ε₁ ε₂ 1 1 • ket R (a ++ 1 :: 1 :: b) +
        (crossInvValue w ε₁ ε₂ (-1) 1 • ket R (a ++ 1 :: -1 :: b) +
          (crossInvValue w ε₁ ε₂ 1 (-1) • ket R (a ++ -1 :: 1 :: b) +
            crossInvValue w ε₁ ε₂ (-1) (-1) • ket R (a ++ -1 :: -1 :: b))) := by
  rw [ket, Slice.op_single, one_smul, Slice.apply_crossInv w a.length a b ε₂ ε₁ rfl,
    single_eq_smul_ket, single_eq_smul_ket, single_eq_smul_ket, single_eq_smul_ket]

/-- The version of `Skein.Biangle.op_returnLeft_ket` with one more end `x` below the arc. -/
theorem op_returnLeft_ket_succ (w : Rˣ) (a b : List ℤˣ) (x ε₂ ε₁ : ℤˣ) :
    Slice.op w ⟨a.length + 1, .returnLeft⟩ (ket R (a ++ x :: ε₂ :: ε₁ :: b)) =
      returnValue w ε₁ ε₂ • ket R (a ++ x :: b) := by
  have h := op_returnLeft_ket (R := R) w (a ++ [x]) b ε₂ ε₁
  simpa using h

/-- The version of `Skein.Biangle.op_returnRight_ket` with one more end `x` below the arc. -/
theorem op_returnRight_ket_succ (w : Rˣ) (a b : List ℤˣ) (x : ℤˣ) :
    Slice.op w ⟨a.length + 1, .returnRight⟩ (ket R (a ++ x :: b)) =
      returnRightValue w (-1) 1 • ket R (a ++ x :: 1 :: -1 :: b) +
        returnRightValue w 1 (-1) • ket R (a ++ x :: -1 :: 1 :: b) := by
  have h := op_returnRight_ket (R := R) w (a ++ [x]) b
  simpa using h

/-- The version of `Skein.Biangle.op_cross_ket` with one more end `x` below the crossing. -/
theorem op_cross_ket_succ (w : Rˣ) (a b : List ℤˣ) (x ε₂ ε₁ : ℤˣ) :
    Slice.op w ⟨a.length + 1, .cross⟩ (ket R (a ++ x :: ε₂ :: ε₁ :: b)) =
      crossValue w ε₁ ε₂ 1 1 • ket R (a ++ x :: 1 :: 1 :: b) +
        (crossValue w ε₁ ε₂ (-1) 1 • ket R (a ++ x :: 1 :: -1 :: b) +
          (crossValue w ε₁ ε₂ 1 (-1) • ket R (a ++ x :: -1 :: 1 :: b) +
            crossValue w ε₁ ε₂ (-1) (-1) • ket R (a ++ x :: -1 :: -1 :: b))) := by
  have h := op_cross_ket (R := R) w (a ++ [x]) b ε₂ ε₁
  simpa using h

/-- The version of `Skein.Biangle.op_crossInv_ket` with one more end `x` below the
crossing. -/
theorem op_crossInv_ket_succ (w : Rˣ) (a b : List ℤˣ) (x ε₂ ε₁ : ℤˣ) :
    Slice.op w ⟨a.length + 1, .crossInv⟩ (ket R (a ++ x :: ε₂ :: ε₁ :: b)) =
      crossInvValue w ε₁ ε₂ 1 1 • ket R (a ++ x :: 1 :: 1 :: b) +
        (crossInvValue w ε₁ ε₂ (-1) 1 • ket R (a ++ x :: 1 :: -1 :: b) +
          (crossInvValue w ε₁ ε₂ 1 (-1) • ket R (a ++ x :: -1 :: 1 :: b) +
            crossInvValue w ε₁ ε₂ (-1) (-1) • ket R (a ++ x :: -1 :: -1 :: b))) := by
  have h := op_crossInv_ket (R := R) w (a ++ [x]) b ε₂ ε₁
  simpa using h

/-! ### The relations -/

/-- Lemma 22 of Bonahon–Wong at `A = w⁻²`, `α = -w⁻⁵`, `β = w⁻¹`: the values of the crossing. -/
theorem crossValue_eq (w : Rˣ) (ε₁ ε₂ ε₁' ε₂' : ℤˣ) :
    crossValue (R := R) w ε₁ ε₂ ε₁' ε₂' =
      if ε₁ = ε₂ ∧ ε₁' = ε₁ ∧ ε₂' = ε₁ then ((w⁻¹ ^ 2 : Rˣ) : R)
      else if ε₁ = -1 ∧ ε₂ = 1 ∧ ε₁' = -1 ∧ ε₂' = 1 then
        ((w⁻¹ ^ 2 : Rˣ) : R) - ((w ^ 6 : Rˣ) : R)
      else if ε₁ = ε₂' ∧ ε₂ = ε₁' ∧ ε₁ ≠ ε₂ then ((w ^ 2 : Rˣ) : R)
      else 0 := by
  rw [crossValue_eq_unitPow]
  simp only [← unitPow_natCast, unitPow_inv, Nat.cast_ofNat, sub_eq_add_neg]

/-- The Snake Move (Figure 8 of Bonahon–Wong), first type: an arc returning to the right edge
followed by an arc returning to the left edge, one end higher, is a through strand. -/
theorem eval_snake (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) (hk : k < s.length) :
    eval (R := R) w (⟨k, .returnRight⟩ :: ⟨k + 1, .returnLeft⟩ :: W) s t =
      eval w W s t := by
  have key : op (R := R) w [⟨k, .returnRight⟩, ⟨k + 1, .returnLeft⟩] (ket R s) =
      (1 : R) • op w [] (ket R s) := by
    obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 1 hk
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hu
    rcases Int.units_eq_one_or x with rfl | rfl <;>
    · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
        LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
        op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
        op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
        returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
        crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
        and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
        smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
        neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
        one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
        Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- The Snake Move (Figure 8 of Bonahon–Wong), second type. -/
theorem eval_snake' (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) (hk : k < s.length) :
    eval (R := R) w (⟨k + 1, .returnRight⟩ :: ⟨k, .returnLeft⟩ :: W) s t =
      eval w W s t := by
  have key : op (R := R) w [⟨k + 1, .returnRight⟩, ⟨k, .returnLeft⟩] (ket R s) =
      (1 : R) • op w [] (ket R s) := by
    obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 1 hk
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hu
    rcases Int.units_eq_one_or x with rfl | rfl <;>
    · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
        LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
        op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
        op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
        returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
        crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
        and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
        smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
        neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
        one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
        Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- Lemma 17 of Bonahon–Wong: a small circle has the value `-A² - A⁻²`, for `A = w⁻²`. -/
theorem eval_loop (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) (hk : k ≤ s.length) :
    eval (R := R) w (⟨k, .returnRight⟩ :: ⟨k, .returnLeft⟩ :: W) s t =
      -(((w⁻¹ ^ 4 : Rˣ) : R) + ((w ^ 4 : Rˣ) : R)) * eval w W s t := by
  have key : op (R := R) w [⟨k, .returnRight⟩, ⟨k, .returnLeft⟩] (ket R s) =
      (-(((w⁻¹ ^ 4 : Rˣ) : R) + ((w ^ 4 : Rˣ) : R)) : R) • op w [] (ket R s) := by
    obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 0 (by omega)
    obtain rfl : u = [] := List.length_eq_zero_iff.mp hu
    simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
      LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
      op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
      op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
      returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
      crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
      and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
      smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul, neg_neg,
      neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one, one_mul,
      mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
      Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
    first | done | abel
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- The Kauffman skein relation for the crossing `Skein.Biangle.Piece.cross`: `A` times the two
through strands plus `A⁻¹` times the two returning arcs, for `A = w⁻²`. -/
theorem eval_cross (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) (hk : k + 2 ≤ s.length) :
    eval (R := R) w (⟨k, .cross⟩ :: W) s t =
      ((w⁻¹ ^ 2 : Rˣ) : R) * eval w W s t +
        ((w ^ 2 : Rˣ) : R) * eval w (⟨k, .returnLeft⟩ :: ⟨k, .returnRight⟩ :: W) s t := by
  have key : op (R := R) w [⟨k, .cross⟩] (ket R s) =
      (((w⁻¹ ^ 2 : Rˣ) : R) : R) • op w [] (ket R s) +
        (((w ^ 2 : Rˣ) : R) : R) • op w [⟨k, .returnLeft⟩, ⟨k, .returnRight⟩] (ket R s) := by
    obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 2 hk
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hu
    rcases Int.units_eq_one_or x with rfl | rfl <;>
      rcases Int.units_eq_one_or y with rfl | rfl <;>
    · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
        LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
        op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
        op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
        returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
        crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
        and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
        smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
        neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
        one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
        Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
      first | done | abel
  have h := eval_append_of_op_ket_add w key W t
  simpa using h

/-- The Kauffman skein relation for the opposite crossing. -/
theorem eval_crossInv (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) (hk : k + 2 ≤ s.length) :
    eval (R := R) w (⟨k, .crossInv⟩ :: W) s t =
      ((w ^ 2 : Rˣ) : R) * eval w W s t +
        ((w⁻¹ ^ 2 : Rˣ) : R) * eval w (⟨k, .returnLeft⟩ :: ⟨k, .returnRight⟩ :: W) s t := by
  have key : op (R := R) w [⟨k, .crossInv⟩] (ket R s) =
      (((w ^ 2 : Rˣ) : R) : R) • op w [] (ket R s) +
        (((w⁻¹ ^ 2 : Rˣ) : R) : R) • op w [⟨k, .returnLeft⟩, ⟨k, .returnRight⟩] (ket R s) := by
    obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 2 hk
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hu
    rcases Int.units_eq_one_or x with rfl | rfl <;>
      rcases Int.units_eq_one_or y with rfl | rfl <;>
    · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
        LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
        op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
        op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
        returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
        crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
        and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
        smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
        neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
        one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
        Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
      first | done | abel
  have h := eval_append_of_op_ket_add w key W t
  simpa using h

/-- Lemma 12 of Bonahon–Wong: a kink on an arc returning to the right edge. -/
theorem eval_returnRight_cross (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (⟨k, .returnRight⟩ :: ⟨k, .cross⟩ :: W) s t =
      -((w ^ 6 : Rˣ) : R) * eval w (⟨k, .returnRight⟩ :: W) s t := by
  have key : op (R := R) w [⟨k, .returnRight⟩, ⟨k, .cross⟩] (ket R s) =
      (-((w ^ 6 : Rˣ) : R) : R) • op w [⟨k, .returnRight⟩] (ket R s) := by
    by_cases hfit : k + 0 ≤ s.length
    · obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 0 hfit
      obtain rfl : u = [] := List.length_eq_zero_iff.mp hu
      simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
        LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
        op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
        op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
        returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
        crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
        and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
        smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
        neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
        one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
        Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
      first | done | abel
    · rw [op_ket_eq_zero_of_not_fits w [⟨k, .returnRight⟩, ⟨k, .cross⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnRight, Piece.target_returnRight,
            Piece.source_cross, Piece.target_cross, and_true]
          omega),
        op_ket_eq_zero_of_not_fits w [⟨k, .returnRight⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnRight, Piece.target_returnRight,
            and_true]
          omega), smul_zero]
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- The opposite kink on an arc returning to the right edge. -/
theorem eval_returnRight_crossInv (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (⟨k, .returnRight⟩ :: ⟨k, .crossInv⟩ :: W) s t =
      -((w⁻¹ ^ 6 : Rˣ) : R) * eval w (⟨k, .returnRight⟩ :: W) s t := by
  have key : op (R := R) w [⟨k, .returnRight⟩, ⟨k, .crossInv⟩] (ket R s) =
      (-((w⁻¹ ^ 6 : Rˣ) : R) : R) • op w [⟨k, .returnRight⟩] (ket R s) := by
    by_cases hfit : k + 0 ≤ s.length
    · obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 0 hfit
      obtain rfl : u = [] := List.length_eq_zero_iff.mp hu
      simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
        LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
        op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
        op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
        returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
        crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
        and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
        smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
        neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
        one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
        Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
      first | done | abel
    · rw [op_ket_eq_zero_of_not_fits w [⟨k, .returnRight⟩, ⟨k, .crossInv⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnRight, Piece.target_returnRight,
            Piece.source_crossInv, Piece.target_crossInv, and_true]
          omega),
        op_ket_eq_zero_of_not_fits w [⟨k, .returnRight⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnRight, Piece.target_returnRight,
            and_true]
          omega), smul_zero]
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- Lemma 12 of Bonahon–Wong: a kink on an arc returning to the left edge. -/
theorem eval_cross_returnLeft (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (⟨k, .cross⟩ :: ⟨k, .returnLeft⟩ :: W) s t =
      -((w ^ 6 : Rˣ) : R) * eval w (⟨k, .returnLeft⟩ :: W) s t := by
  have key : op (R := R) w [⟨k, .cross⟩, ⟨k, .returnLeft⟩] (ket R s) =
      (-((w ^ 6 : Rˣ) : R) : R) • op w [⟨k, .returnLeft⟩] (ket R s) := by
    by_cases hfit : k + 2 ≤ s.length
    · obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 2 hfit
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hu
      rcases Int.units_eq_one_or x with rfl | rfl <;>
        rcases Int.units_eq_one_or y with rfl | rfl <;>
      · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
          LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
          op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
          op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
          returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
          crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
          and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
          smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
          neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
          one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
          Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
        first | done | abel
    · rw [op_ket_eq_zero_of_not_fits w [⟨k, .cross⟩, ⟨k, .returnLeft⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnLeft, Piece.target_returnLeft,
            Piece.source_cross, Piece.target_cross, and_true]
          omega),
        op_ket_eq_zero_of_not_fits w [⟨k, .returnLeft⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnLeft, Piece.target_returnLeft,
            and_true]
          omega), smul_zero]
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- The opposite kink on an arc returning to the left edge. -/
theorem eval_crossInv_returnLeft (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (⟨k, .crossInv⟩ :: ⟨k, .returnLeft⟩ :: W) s t =
      -((w⁻¹ ^ 6 : Rˣ) : R) * eval w (⟨k, .returnLeft⟩ :: W) s t := by
  have key : op (R := R) w [⟨k, .crossInv⟩, ⟨k, .returnLeft⟩] (ket R s) =
      (-((w⁻¹ ^ 6 : Rˣ) : R) : R) • op w [⟨k, .returnLeft⟩] (ket R s) := by
    by_cases hfit : k + 2 ≤ s.length
    · obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 2 hfit
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hu
      rcases Int.units_eq_one_or x with rfl | rfl <;>
        rcases Int.units_eq_one_or y with rfl | rfl <;>
      · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
          LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
          op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
          op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
          returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
          crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
          and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
          smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
          neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
          one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
          Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
        first | done | abel
    · rw [op_ket_eq_zero_of_not_fits w [⟨k, .crossInv⟩, ⟨k, .returnLeft⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnLeft, Piece.target_returnLeft,
            Piece.source_crossInv, Piece.target_crossInv, and_true]
          omega),
        op_ket_eq_zero_of_not_fits w [⟨k, .returnLeft⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnLeft, Piece.target_returnLeft,
            and_true]
          omega), smul_zero]
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- Lemma 12 of Bonahon–Wong: a kink on a through strand (the picture of Move (V)). -/
theorem eval_curl (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) (hk : k < s.length) :
    eval (R := R) w (⟨k + 1, .returnRight⟩ :: ⟨k, .cross⟩ :: ⟨k + 1, .returnLeft⟩ :: W) s t =
      -((w⁻¹ ^ 6 : Rˣ) : R) * eval w W s t := by
  have key : op (R := R) w [⟨k + 1, .returnRight⟩, ⟨k, .cross⟩, ⟨k + 1, .returnLeft⟩] (ket R s) =
      (-((w⁻¹ ^ 6 : Rˣ) : R) : R) • op w [] (ket R s) := by
    obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 1 hk
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hu
    rcases Int.units_eq_one_or x with rfl | rfl <;>
    · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
        LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
        op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
        op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
        returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
        crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
        and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
        smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
        neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
        one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
        Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
      first | done | abel
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- The opposite kink on a through strand. -/
theorem eval_curlInv (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) (hk : k < s.length) :
    eval (R := R) w (⟨k + 1, .returnRight⟩ :: ⟨k, .crossInv⟩ :: ⟨k + 1, .returnLeft⟩ :: W) s t =
      -((w ^ 6 : Rˣ) : R) * eval w W s t := by
  have key : op (R := R) w [⟨k + 1, .returnRight⟩, ⟨k, .crossInv⟩, ⟨k + 1, .returnLeft⟩] (ket R s) =
      (-((w ^ 6 : Rˣ) : R) : R) • op w [] (ket R s) := by
    obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 1 hk
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hu
    rcases Int.units_eq_one_or x with rfl | rfl <;>
    · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
        LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
        op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
        op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
        returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
        crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
        and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
        smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
        neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
        one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
        Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
      first | done | abel
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- The second Reidemeister move. -/
theorem eval_cross_crossInv (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ)
    (hk : k + 2 ≤ s.length) :
    eval (R := R) w (⟨k, .cross⟩ :: ⟨k, .crossInv⟩ :: W) s t =
      eval w W s t := by
  have key : op (R := R) w [⟨k, .cross⟩, ⟨k, .crossInv⟩] (ket R s) =
      (1 : R) • op w [] (ket R s) := by
    obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 2 hk
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hu
    rcases Int.units_eq_one_or x with rfl | rfl <;>
      rcases Int.units_eq_one_or y with rfl | rfl <;>
    · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
        LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
        op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
        op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
        returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
        crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
        and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
        smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
        neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
        one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
        Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
      first | done | abel
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- The second Reidemeister move, the crossings in the other order. -/
theorem eval_crossInv_cross (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ)
    (hk : k + 2 ≤ s.length) :
    eval (R := R) w (⟨k, .crossInv⟩ :: ⟨k, .cross⟩ :: W) s t =
      eval w W s t := by
  have key : op (R := R) w [⟨k, .crossInv⟩, ⟨k, .cross⟩] (ket R s) =
      (1 : R) • op w [] (ket R s) := by
    obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 2 hk
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hu
    rcases Int.units_eq_one_or x with rfl | rfl <;>
      rcases Int.units_eq_one_or y with rfl | rfl <;>
    · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
        LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
        op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
        op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
        returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
        crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
        and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
        smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
        neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
        one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
        Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
      first | done | abel
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- The third Reidemeister move. -/
theorem eval_braid (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (⟨k, .cross⟩ :: ⟨k + 1, .cross⟩ :: ⟨k, .cross⟩ :: W) s t =
      eval w (⟨k + 1, .cross⟩ :: ⟨k, .cross⟩ :: ⟨k + 1, .cross⟩ :: W) s t := by
  have key : op (R := R) w [⟨k, .cross⟩, ⟨k + 1, .cross⟩, ⟨k, .cross⟩] (ket R s) =
      (1 : R) • op w [⟨k + 1, .cross⟩, ⟨k, .cross⟩, ⟨k + 1, .cross⟩] (ket R s) := by
    by_cases hfit : k + 3 ≤ s.length
    · obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 3 hfit
      obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hu
      rcases Int.units_eq_one_or x with rfl | rfl <;>
        rcases Int.units_eq_one_or y with rfl | rfl <;>
        rcases Int.units_eq_one_or z with rfl | rfl <;>
      · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
          LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
          op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
          op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
          returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
          crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
          and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
          smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
          neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
          one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
          Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
        first | done | abel
    · rw [op_ket_eq_zero_of_not_fits w [⟨k, .cross⟩, ⟨k + 1, .cross⟩, ⟨k, .cross⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_cross, Piece.target_cross, and_true]
          omega),
        op_ket_eq_zero_of_not_fits w [⟨k + 1, .cross⟩, ⟨k, .cross⟩, ⟨k + 1, .cross⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_cross, Piece.target_cross, and_true]
          omega), smul_zero]
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- A crossing turns around an arc returning to the right edge. -/
theorem eval_returnRight_cross_succ (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (⟨k + 1, .returnRight⟩ :: ⟨k, .cross⟩ :: W) s t =
      eval w (⟨k, .returnRight⟩ :: ⟨k + 1, .crossInv⟩ :: W) s t := by
  have key : op (R := R) w [⟨k + 1, .returnRight⟩, ⟨k, .cross⟩] (ket R s) =
      (1 : R) • op w [⟨k, .returnRight⟩, ⟨k + 1, .crossInv⟩] (ket R s) := by
    by_cases hfit : k + 1 ≤ s.length
    · obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 1 hfit
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hu
      rcases Int.units_eq_one_or x with rfl | rfl <;>
      · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
          LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
          op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
          op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
          returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
          crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
          and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
          smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
          neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
          one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
          Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
        first | done | abel
    · rw [op_ket_eq_zero_of_not_fits w [⟨k + 1, .returnRight⟩, ⟨k, .cross⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnRight, Piece.target_returnRight,
            Piece.source_cross, Piece.target_cross, and_true]
          omega),
        op_ket_eq_zero_of_not_fits w [⟨k, .returnRight⟩, ⟨k + 1, .crossInv⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnRight, Piece.target_returnRight,
            Piece.source_crossInv, Piece.target_crossInv, and_true]
          omega), smul_zero]
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- The opposite crossing turns around an arc returning to the right edge. -/
theorem eval_returnRight_crossInv_succ (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (⟨k + 1, .returnRight⟩ :: ⟨k, .crossInv⟩ :: W) s t =
      eval w (⟨k, .returnRight⟩ :: ⟨k + 1, .cross⟩ :: W) s t := by
  have key : op (R := R) w [⟨k + 1, .returnRight⟩, ⟨k, .crossInv⟩] (ket R s) =
      (1 : R) • op w [⟨k, .returnRight⟩, ⟨k + 1, .cross⟩] (ket R s) := by
    by_cases hfit : k + 1 ≤ s.length
    · obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 1 hfit
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hu
      rcases Int.units_eq_one_or x with rfl | rfl <;>
      · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
          LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
          op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
          op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
          returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
          crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
          and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
          smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
          neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
          one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
          Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
        first | done | abel
    · rw [op_ket_eq_zero_of_not_fits w [⟨k + 1, .returnRight⟩, ⟨k, .crossInv⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnRight, Piece.target_returnRight,
            Piece.source_crossInv, Piece.target_crossInv, and_true]
          omega),
        op_ket_eq_zero_of_not_fits w [⟨k, .returnRight⟩, ⟨k + 1, .cross⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnRight, Piece.target_returnRight,
            Piece.source_cross, Piece.target_cross, and_true]
          omega), smul_zero]
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- A crossing turns around an arc returning to the left edge. -/
theorem eval_cross_returnLeft_succ (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (⟨k, .cross⟩ :: ⟨k + 1, .returnLeft⟩ :: W) s t =
      eval w (⟨k + 1, .crossInv⟩ :: ⟨k, .returnLeft⟩ :: W) s t := by
  have key : op (R := R) w [⟨k, .cross⟩, ⟨k + 1, .returnLeft⟩] (ket R s) =
      (1 : R) • op w [⟨k + 1, .crossInv⟩, ⟨k, .returnLeft⟩] (ket R s) := by
    by_cases hfit : k + 3 ≤ s.length
    · obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 3 hfit
      obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hu
      rcases Int.units_eq_one_or x with rfl | rfl <;>
        rcases Int.units_eq_one_or y with rfl | rfl <;>
        rcases Int.units_eq_one_or z with rfl | rfl <;>
      · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
          LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
          op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
          op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
          returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
          crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
          and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
          smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
          neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
          one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
          Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
        first | done | abel
    · rw [op_ket_eq_zero_of_not_fits w [⟨k, .cross⟩, ⟨k + 1, .returnLeft⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnLeft, Piece.target_returnLeft,
            Piece.source_cross, Piece.target_cross, and_true]
          omega),
        op_ket_eq_zero_of_not_fits w [⟨k + 1, .crossInv⟩, ⟨k, .returnLeft⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnLeft, Piece.target_returnLeft,
            Piece.source_crossInv, Piece.target_crossInv, and_true]
          omega), smul_zero]
  have h := eval_append_of_op_ket w key W t
  simpa using h

/-- The opposite crossing turns around an arc returning to the left edge. -/
theorem eval_crossInv_returnLeft_succ (w : Rˣ) (k : ℕ) (W : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (⟨k, .crossInv⟩ :: ⟨k + 1, .returnLeft⟩ :: W) s t =
      eval w (⟨k + 1, .cross⟩ :: ⟨k, .returnLeft⟩ :: W) s t := by
  have key : op (R := R) w [⟨k, .crossInv⟩, ⟨k + 1, .returnLeft⟩] (ket R s) =
      (1 : R) • op w [⟨k + 1, .cross⟩, ⟨k, .returnLeft⟩] (ket R s) := by
    by_cases hfit : k + 3 ≤ s.length
    · obtain ⟨a, u, b, rfl, rfl, hu⟩ := exists_eq_append_of_le s k 3 hfit
      obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hu
      rcases Int.units_eq_one_or x with rfl | rfl <;>
        rcases Int.units_eq_one_or y with rfl | rfl <;>
        rcases Int.units_eq_one_or z with rfl | rfl <;>
      · simp only [List.append_assoc, List.cons_append, List.nil_append, op_cons, op_nil,
          LinearMap.comp_apply, LinearMap.id_coe, id_eq, op_returnLeft_ket, op_returnRight_ket,
          op_cross_ket, op_crossInv_ket, op_returnLeft_ket_succ, op_returnRight_ket_succ,
          op_cross_ket_succ, op_crossInv_ket_succ, map_add, map_smul, map_neg, map_zero,
          returnValue_eq_unitPow, returnRightValue_eq_unitPow, crossValue_eq_unitPow,
          crossInvValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, and_self,
          and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
          smul_add, smul_smul, neg_smul, smul_neg, zero_smul, smul_zero, add_smul, one_smul,
          neg_neg, neg_zero, add_zero, zero_add, mul_neg, neg_mul, mul_zero, zero_mul, mul_one,
          one_mul, mul_add, add_mul, unitPow_mul, unitPow_mul_assoc, unitPow_zero, Int.reduceAdd,
          Int.reduceNeg, ← unitPow_natCast, unitPow_inv, Nat.cast_ofNat]
        first | done | abel
    · rw [op_ket_eq_zero_of_not_fits w [⟨k, .crossInv⟩, ⟨k + 1, .returnLeft⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnLeft, Piece.target_returnLeft,
            Piece.source_crossInv, Piece.target_crossInv, and_true]
          omega),
        op_ket_eq_zero_of_not_fits w [⟨k + 1, .cross⟩, ⟨k, .returnLeft⟩] s (by
          simp only [fits_cons, fits_nil, Piece.source_returnLeft, Piece.target_returnLeft,
            Piece.source_cross, Piece.target_cross, and_true]
          omega), smul_zero]
  have h := eval_append_of_op_ket w key W t
  simpa using h

end Biangle

end Skein
