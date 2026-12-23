import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomials in variables with the values zero and one

Identities between cochains with values in `ℤ/2` and their lifts to `ℤ/8` are identities between
polynomials in variables that take the values `0` and `1` only.  Such a polynomial is a sum of
multiples of products of different variables, and it can be computed.  An expression whose
polynomial has no coefficients vanishes.

The operations on polynomials are defined by recursors, which the kernel unfolds faster than
structural recursion.
-/

namespace StatementNotions

/-- A polynomial in variables with the values `0` and `1`. -/
inductive BitPoly
  /-- A constant. -/
  | const (k : ℕ)
  /-- The polynomial `p + xᵢ q`. -/
  | node (i : ℕ) (p q : BitPoly)

namespace BitPoly

/-- The value of a polynomial modulo eight. -/
def eval (σ : ℕ → ZMod 8) : BitPoly → ZMod 8
  | const k => k
  | node i p q => eval σ p + σ i * eval σ q

noncomputable section

/-- The polynomial `p + xᵢ q`, without the variable if `q` vanishes. -/
def mk (i : ℕ) (p q : BitPoly) : BitPoly :=
  q.rec (fun k => k.rec p fun _ _ => node i p q) fun _ _ _ _ _ => node i p q

/-- The sum with a constant, with coefficients modulo `m`. -/
def addConst (m k : ℕ) (p : BitPoly) : BitPoly :=
  p.rec (fun l => const (Nat.mod (Nat.add k l) m)) fun i _ q f _ => node i f q

/-- The sum with `p + xᵢ q`, given the sums `f` with `p` and `g` with `q`. -/
def addNode (m i : ℕ) (p q : BitPoly) (f g : BitPoly → BitPoly) (r : BitPoly) : BitPoly :=
  r.rec (fun k => node i (addConst m k p) q) fun j p' q' h _ =>
    bif Nat.blt i j then node i (f (node j p' q')) q else
      bif Nat.blt j i then node j h q' else mk i (f p') (g q')

/-- The sum of two polynomials, with coefficients modulo `m`. -/
def add (m : ℕ) (p : BitPoly) : BitPoly → BitPoly :=
  p.rec (addConst m) (addNode m)

/-- A multiple of a polynomial, with coefficients modulo `m`. -/
def scale (m k : ℕ) (p : BitPoly) : BitPoly :=
  p.rec (fun l => const (Nat.mod (Nat.mul k l) m)) fun i _ _ => mk i

/-- The product with `p + xᵢ q`, given the products `f` with `p` and `g` with `q`. -/
def mulNode (m i : ℕ) (p q : BitPoly) (f g : BitPoly → BitPoly) (r : BitPoly) : BitPoly :=
  r.rec (fun k => scale m k (node i p q)) fun j p' q' h h' =>
    bif Nat.blt i j then mk i (f (node j p' q')) (g (node j p' q')) else
      bif Nat.blt j i then mk j h h' else mk i (f p') (add m (f q') (add m (g p') (g q')))

/-- The product of two polynomials, with coefficients modulo `m`. -/
def mul (m : ℕ) (p : BitPoly) : BitPoly → BitPoly :=
  p.rec (scale m) (mulNode m)

/-- All coefficients vanish. -/
def isZero (p : BitPoly) : Bool :=
  p.rec (Nat.beq · 0) fun _ _ _ => and

end

variable {σ : ℕ → ZMod 8} {m : ℕ} {c : ZMod 8}

theorem eval_mk (i : ℕ) (p q : BitPoly) : eval σ (mk i p q) = eval σ p + σ i * eval σ q := by
  rcases q with (_ | _) | _
  · simp [mk, eval]
  all_goals rfl

theorem mul_natCast_mod (hc : c * m = 0) (k : ℕ) : c * ((Nat.mod k m : ℕ) : ZMod 8) = c * k := by
  have h : ((Nat.mod k m + m * (k / m) : ℕ) : ZMod 8) = k := congrArg _ (Nat.mod_add_div k m)
  rw [← h, Nat.cast_add, Nat.cast_mul]
  linear_combination -((k / m : ℕ) : ZMod 8) * hc

theorem eq_of_blt {i j : ℕ} (h : Nat.blt i j = false) (h' : Nat.blt j i = false) : i = j := by
  rw [← Bool.not_eq_true, Nat.blt_eq, not_lt] at h h'
  exact le_antisymm h' h

theorem addNode_node (i j : ℕ) (p q p' q' : BitPoly) (f g : BitPoly → BitPoly) :
    addNode m i p q f g (node j p' q') =
      bif Nat.blt i j then node i (f (node j p' q')) q else
        bif Nat.blt j i then node j (addNode m i p q f g p') q' else mk i (f p') (g q') :=
  rfl

theorem mulNode_node (i j : ℕ) (p q p' q' : BitPoly) (f g : BitPoly → BitPoly) :
    mulNode m i p q f g (node j p' q') =
      bif Nat.blt i j then mk i (f (node j p' q')) (g (node j p' q')) else
        bif Nat.blt j i then mk j (mulNode m i p q f g p') (mulNode m i p q f g q') else
          mk i (f p') (add m (f q') (add m (g p') (g q'))) :=
  rfl

theorem eval_addConst (hc : c * m = 0) (k : ℕ) (p : BitPoly) :
    c * eval σ (addConst m k p) = c * (k + eval σ p) := by
  induction p with
  | const l => exact (mul_natCast_mod hc _).trans (congrArg _ (Nat.cast_add k l))
  | node i p q hp _ =>
    change c * (eval σ (addConst m k p) + σ i * eval σ q) = _
    rw [eval]
    linear_combination hp

/-- The value of a sum. -/
theorem eval_add (hc : c * m = 0) (p r : BitPoly) :
    c * eval σ (add m p r) = c * (eval σ p + eval σ r) := by
  induction p generalizing r with
  | const k => exact eval_addConst hc k r
  | node i p q hp hq =>
    change c * eval σ (addNode m i p q (add m p) (add m q) r) = _
    induction r with
    | const k =>
      change c * (eval σ (addConst m k p) + σ i * eval σ q) = _
      simp only [eval]
      linear_combination eval_addConst (σ := σ) hc k p
    | node j p' q' hp' hq' =>
      rw [addNode_node]
      cases h : Nat.blt i j
      · cases h' : Nat.blt j i
        · obtain rfl := eq_of_blt h h'
          simp only [cond_false, eval_mk, eval]
          linear_combination hp p' + σ i * hq q'
        · simp only [cond_false, cond_true, eval]
          simp only [eval] at hp'
          linear_combination hp'
      · have h1 := hp (node j p' q')
        simp only [eval] at h1
        simp only [cond_true, eval]
        linear_combination h1

/-- The value of a multiple. -/
theorem eval_scale (hc : c * m = 0) (k : ℕ) (p : BitPoly) :
    c * eval σ (scale m k p) = c * (k * eval σ p) := by
  induction p with
  | const l => exact (mul_natCast_mod hc _).trans (congrArg _ (Nat.cast_mul k l))
  | node i p q hp hq =>
    change c * eval σ (mk i (scale m k p) (scale m k q)) = _
    rw [eval_mk, eval]
    linear_combination hp + σ i * hq

/-- The value of a product, if the variables have the values `0` and `1`. -/
theorem eval_mul (hσ : ∀ i, σ i * σ i = σ i) (hc : c * m = 0) (p r : BitPoly) :
    c * eval σ (mul m p r) = c * (eval σ p * eval σ r) := by
  induction p generalizing r with
  | const k => exact eval_scale hc k r
  | node i p q hp hq =>
    change c * eval σ (mulNode m i p q (mul m p) (mul m q) r) = _
    induction r with
    | const k =>
      refine (eval_scale hc k (node i p q)).trans ?_
      rw [eval, eval]
      ring
    | node j p' q' hp' hq' =>
      rw [mulNode_node]
      cases h : Nat.blt i j
      · cases h' : Nat.blt j i
        · obtain rfl := eq_of_blt h h'
          simp only [cond_false, eval_mk, eval]
          have h1 := eval_add (σ := σ) hc (mul m p q') (add m (mul m q p') (mul m q q'))
          have h2 := eval_add (σ := σ) hc (mul m q p') (mul m q q')
          linear_combination hp p' + σ i * (h1 + hp q' + h2 + hq p' + hq q') -
            (c * eval σ q * eval σ q') * hσ i
        · simp only [cond_false, cond_true, eval_mk, eval]
          simp only [eval] at hp' hq'
          linear_combination hp' + σ j * hq'
      · rw [cond_true, eval_mk, eval, mul_add]
        linear_combination hp (node j p' q') + σ i * hq (node j p' q')

theorem eval_eq_zero (p : BitPoly) (h : isZero p = true) : eval σ p = 0 := by
  induction p with
  | const k => rw [eval, Nat.eq_of_beq_eq_true h, Nat.cast_zero]
  | node i p q hp hq =>
    rw [eval, hp (Bool.and_elim_left h), hq (Bool.and_elim_right h), mul_zero, add_zero]

end BitPoly

/-- The number `0` or `1` of an element of `ℤ/2`, modulo eight. -/
def lift (z : ZMod 2) : ZMod 8 := (z.val : ZMod 8)

/-- The lift of a sum, as a function of the lifts. -/
def liftAdd (x y : ZMod 8) : ZMod 8 := x + y - 2 * (x * y)

theorem lift_add : ∀ z w : ZMod 2, lift (z + w) = liftAdd (lift z) (lift w) := by
  unfold lift liftAdd
  decide

theorem lift_mul : ∀ z w : ZMod 2, lift (z * w) = lift z * lift w := by
  unfold lift
  decide

theorem lift_mul_self : ∀ z : ZMod 2, lift z * lift z = lift z := by
  unfold lift
  decide

theorem eq_of_four_mul_lift : ∀ z w : ZMod 2, 4 * lift z = 4 * lift w → z = w := by
  unfold lift
  decide

/-- Expressions in the lifts of variables with values in `ℤ/2`. -/
inductive BitExpr
  /-- The lift of a variable. -/
  | var (i : ℕ)
  /-- A sum. -/
  | add (e f : BitExpr)
  /-- A product. -/
  | mul (e f : BitExpr)
  /-- A negative. -/
  | neg (e : BitExpr)
  /-- A double. -/
  | two (e : BitExpr)
  /-- The lift of a sum. -/
  | liftAdd (e f : BitExpr)

namespace BitExpr

variable (σ : ℕ → ZMod 2)

/-- The value of an expression. -/
def eval : BitExpr → ZMod 8
  | var i => lift (σ i)
  | add e f => eval e + eval f
  | mul e f => eval e * eval f
  | neg e => -eval e
  | two e => 2 * eval e
  | liftAdd e f => StatementNotions.liftAdd (eval e) (eval f)

/-- The double of a polynomial, with coefficients modulo `2 ^ (j + 1)`. -/
noncomputable def double (p : ℕ → BitPoly) (j : ℕ) : BitPoly :=
  j.rec (.const 0) fun j _ => (p j).scale (2 ^ (j + 2)) 2

/-- The polynomial of an expression, with coefficients modulo `2 ^ (j + 1)`. -/
noncomputable def toPoly (e : BitExpr) : ℕ → BitPoly :=
  e.rec (fun i _ => .node i (.const 0) (.const 1))
    (fun _ _ p q j => (p j).add (2 ^ (j + 1)) (q j))
    (fun _ _ p q j => (p j).mul (2 ^ (j + 1)) (q j))
    (fun _ p j => (p j).scale (2 ^ (j + 1)) (2 ^ (j + 1) - 1))
    (fun _ => double)
    fun _ _ p q j => ((p j).add (2 ^ (j + 1)) (q j)).add (2 ^ (j + 1))
      ((double (fun j => (p j).mul (2 ^ (j + 1)) (q j)) j).scale (2 ^ (j + 1)) (2 ^ (j + 1) - 1))

theorem toPoly_liftAdd (e f : BitExpr) (j : ℕ) : toPoly (liftAdd e f) j =
    ((toPoly e j).add (2 ^ (j + 1)) (toPoly f j)).add (2 ^ (j + 1))
      ((double (fun j => (toPoly e j).mul (2 ^ (j + 1)) (toPoly f j)) j).scale (2 ^ (j + 1))
        (2 ^ (j + 1) - 1)) :=
  rfl

theorem eval_add (e f : BitExpr) : eval σ e + eval σ f = eval σ (add e f) := rfl

theorem eval_mul (e f : BitExpr) : eval σ e * eval σ f = eval σ (mul e f) := rfl

theorem eval_neg (e : BitExpr) : -eval σ e = eval σ (neg e) := rfl

theorem eval_two (e : BitExpr) : 2 * eval σ e = eval σ (two e) := rfl

theorem eval_liftAdd (e f : BitExpr) :
    StatementNotions.liftAdd (eval σ e) (eval σ f) = eval σ (liftAdd e f) := rfl

variable {σ}

theorem eval_double {p : ℕ → BitPoly} {τ : ℕ → ZMod 8} {v : ZMod 8}
    (hp : ∀ (j : ℕ) (c : ZMod 8), c * (2 ^ (j + 1) : ℕ) = 0 → c * (p j).eval τ = c * v) (j : ℕ)
    (c : ZMod 8) (hc : c * (2 ^ (j + 1) : ℕ) = 0) : c * (double p j).eval τ = c * (2 * v) := by
  cases j with
  | zero =>
    simp only [double, BitPoly.eval]
    linear_combination -v * hc
  | succ j =>
    rw [double, BitPoly.eval_scale hc]
    linear_combination hp j (2 * c) (by
      rw [← hc]
      push_cast
      ring)

theorem eval_mul_toPoly {e f : BitExpr}
    (he : ∀ (j : ℕ) (c : ZMod 8), c * (2 ^ (j + 1) : ℕ) = 0 →
      c * (toPoly e j).eval (fun i => lift (σ i)) = c * eval σ e)
    (hf : ∀ (j : ℕ) (c : ZMod 8), c * (2 ^ (j + 1) : ℕ) = 0 →
      c * (toPoly f j).eval (fun i => lift (σ i)) = c * eval σ f)
    (j : ℕ) (c : ZMod 8) (hc : c * (2 ^ (j + 1) : ℕ) = 0) :
    c * ((toPoly e j).mul (2 ^ (j + 1)) (toPoly f j)).eval (fun i => lift (σ i)) =
      c * (eval σ e * eval σ f) := by
  rw [BitPoly.eval_mul (fun i => lift_mul_self _) hc]
  linear_combination he j (c * (toPoly f j).eval fun i => lift (σ i))
    (by linear_combination ((toPoly f j).eval fun i => lift (σ i)) * hc) + eval σ e * hf j c hc

theorem eval_scale_neg {p : BitPoly} {τ : ℕ → ZMod 8} (j : ℕ) (c : ZMod 8)
    (hc : c * (2 ^ (j + 1) : ℕ) = 0) :
    c * (p.scale (2 ^ (j + 1)) (2 ^ (j + 1) - 1)).eval τ = -(c * p.eval τ) := by
  rw [BitPoly.eval_scale hc, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one]
  linear_combination p.eval τ * hc

/-- The value of the polynomial of an expression. -/
theorem eval_toPoly (e : BitExpr) (j : ℕ) (c : ZMod 8) (hc : c * (2 ^ (j + 1) : ℕ) = 0) :
    c * (toPoly e j).eval (fun i => lift (σ i)) = c * eval σ e := by
  induction e generalizing j c with
  | var i => simp [toPoly, eval, BitPoly.eval]
  | add e f he hf =>
    refine (BitPoly.eval_add hc (toPoly e j) (toPoly f j)).trans ?_
    rw [eval]
    linear_combination he j c hc + hf j c hc
  | mul e f he hf => exact eval_mul_toPoly he hf j c hc
  | neg e he =>
    refine (eval_scale_neg (p := toPoly e j) j c hc).trans ?_
    rw [eval]
    linear_combination -he j c hc
  | two e he => exact eval_double he j c hc
  | liftAdd e f he hf =>
    rw [toPoly_liftAdd, eval, StatementNotions.liftAdd, BitPoly.eval_add hc, mul_add,
      BitPoly.eval_add hc, eval_scale_neg j c hc, eval_double (eval_mul_toPoly he hf) j c hc]
    linear_combination he j c hc + hf j c hc

/-- An expression vanishes if its polynomial has no coefficients. -/
theorem eval_eq_zero (e : BitExpr) (h : (toPoly e 2).isZero = true) : eval σ e = 0 := by
  have h1 := eval_toPoly (σ := σ) e 2 1 (by decide)
  rw [one_mul, one_mul] at h1
  exact h1.symm.trans (BitPoly.eval_eq_zero _ h)

/-- Two expressions are equal if the polynomial of their difference has no coefficients. -/
theorem eval_eq_eval (e f : BitExpr) (h : (toPoly (add e (neg f)) 2).isZero = true) :
    eval σ e = eval σ f :=
  sub_eq_zero.1 ((sub_eq_add_neg _ _).trans (eval_eq_zero _ h))

/-- Two expressions agree modulo two if the polynomial of their difference does. -/
theorem four_mul_eval_eq (e f : BitExpr) (h : (toPoly (add e (neg f)) 0).isZero = true) :
    4 * eval σ e = 4 * eval σ f := by
  have h1 := eval_toPoly (σ := σ) (add e (neg f)) 0 4 (by decide)
  rw [BitPoly.eval_eq_zero _ h, mul_zero, eval, eval] at h1
  linear_combination -h1

end BitExpr

end StatementNotions
