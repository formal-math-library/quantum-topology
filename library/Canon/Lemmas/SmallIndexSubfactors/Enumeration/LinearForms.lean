/-
Linear inequalities in the weights of a state, refuted by certificates.
-/
import Canon.Lemmas.SmallIndexSubfactors.Vines.ChainRatio
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Linear forms in the weights of a state

A fact about the weights of the labelled vertices of a state is a linear form with coefficients
in `ℤ√5` whose value is nonnegative. Besides the weights a form has two parameters, which stand
for the last two weights of the initial chain, and a constant. A certificate is a list of
nonnegative multipliers after which the weights cancel: what is left is then nonnegative too.

## Main results

* `SmallIndexSubfactors.Enumeration.LinForm.residue_nonneg`: what a certificate proves.
-/

namespace SmallIndexSubfactors.Enumeration

open SmallIndexSubfactors.Vines

/-- A vertex of a state: whether it belongs to the second graph, its depth in the state and its
position at that depth. -/
abbrev WeightLabel := Bool × ℕ × ℕ

/-- A linear form in the weights of a state, two parameters and `1`. -/
structure LinForm where
  /-- The coefficients of the weights, a label possibly repeated. -/
  terms : List (WeightLabel × Zsqrtd ((5 : ℕ) : ℤ))
  /-- The coefficient of the first parameter. -/
  first : Zsqrtd ((5 : ℕ) : ℤ)
  /-- The coefficient of the second parameter. -/
  second : Zsqrtd ((5 : ℕ) : ℤ)
  /-- The constant. -/
  const : Zsqrtd ((5 : ℕ) : ℤ)

namespace LinForm

/-- The value of a form at given weights and parameters. -/
noncomputable def eval (w : WeightLabel → ℝ) (a b : ℝ) (f : LinForm) : ℝ :=
  (f.terms.map fun t => value t.2 * w t.1).sum + value f.first * a + value f.second * b +
    value f.const

/-- The form with the opposite value. -/
def neg (f : LinForm) : LinForm :=
  ⟨f.terms.map fun t => (t.1, -t.2), -f.first, -f.second, -f.const⟩

/-- The sum of the forms with the given multipliers. -/
def combine : List (Zsqrtd ((5 : ℕ) : ℤ)) → List LinForm → LinForm
  | c :: cs, f :: fs =>
    let g := combine cs fs
    ⟨f.terms.map (fun t => (t.1, c * t.2)) ++ g.terms, c * f.first + g.first,
      c * f.second + g.second, c * f.const + g.const⟩
  | _, _ => ⟨[], 0, 0, 0⟩

/-- The test that two labels are equal, on the numbers themselves. -/
def sameLabel (a b : WeightLabel) : Bool :=
  Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2 && (a.1 == b.1)

/-- The test that the coefficients of each label add up to zero, one label at a time, with at
most `fuel` labels. -/
def cancelsFrom : ℕ → List (WeightLabel × Zsqrtd ((5 : ℕ) : ℤ)) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, t :: l =>
    decide (t.2 + ((l.filter fun u => sameLabel u.1 t.1).map fun u => u.2).sum = 0) &&
      cancelsFrom fuel (l.filter fun u => !sameLabel u.1 t.1)

/-- The coefficients of each label add up to zero. -/
def cancels (f : LinForm) : Bool :=
  cancelsFrom f.terms.length f.terms

/-- The multipliers are nonnegative. -/
def multipliersNonneg (cs : List (Zsqrtd ((5 : ℕ) : ℤ))) : Bool :=
  cs.all fun c => decide (Zsqrtd.Nonneg c)

variable {w : WeightLabel → ℝ} {a b : ℝ}

/-- The opposite form has the opposite value. -/
theorem eval_neg (f : LinForm) : f.neg.eval w a b = -f.eval w a b := by
  have h : ∀ l : List (WeightLabel × Zsqrtd ((5 : ℕ) : ℤ)),
      ((l.map fun t => (t.1, -t.2)).map fun t => value t.2 * w t.1).sum =
        -(l.map fun t => value t.2 * w t.1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih, map_neg]
      ring
  simp only [eval, neg, h, map_neg]
  ring

/-- A combination with nonnegative multipliers of nonnegative values is nonnegative. -/
theorem eval_combine_nonneg : ∀ {cs : List (Zsqrtd ((5 : ℕ) : ℤ))} {fs : List LinForm},
    multipliersNonneg cs = true → (∀ f ∈ fs, 0 ≤ f.eval w a b) →
      0 ≤ (combine cs fs).eval w a b
  | [], _, _, _ => by simp [combine, eval]
  | _ :: _, [], _, _ => by simp [combine, eval]
  | c :: cs, f :: fs, hc, hf => by
    simp only [multipliersNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hrest := eval_combine_nonneg (cs := cs) (fs := fs) hc.2
      fun g hg => hf g (List.mem_cons_of_mem f hg)
    have hhead := mul_nonneg (value_nonneg hc.1) (hf f List.mem_cons_self)
    have hmap : ((f.terms.map fun t => (t.1, c * t.2)).map fun t => value t.2 * w t.1).sum =
        value c * (f.terms.map fun t => value t.2 * w t.1).sum := by
      rw [← List.sum_map_mul_left, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun t _ => by
        simp only [Function.comp_apply, map_mul, mul_assoc])
    refine le_of_le_of_eq (add_nonneg hhead hrest) ?_
    simp only [eval, combine, List.map_append, List.sum_append, hmap, map_add, map_mul]
    ring

/-- If the coefficients of each label cancel, the weights add up to zero. -/
theorem sum_eq_zero_of_cancelsFrom : ∀ {fuel : ℕ} {l : List (WeightLabel × Zsqrtd ((5 : ℕ) : ℤ))},
    cancelsFrom fuel l = true → (l.map fun t => value t.2 * w t.1).sum = 0
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp [cancelsFrom] at h
  | fuel + 1, t :: l, h => by
    simp only [cancelsFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hsum, hrest⟩ := h
    have key : ∀ m : List (WeightLabel × Zsqrtd ((5 : ℕ) : ℤ)),
        (m.map fun u => value u.2 * w u.1).sum =
          value ((m.filter fun u => sameLabel u.1 t.1).map fun u => u.2).sum * w t.1 +
            ((m.filter fun u => !sameLabel u.1 t.1).map fun u => value u.2 * w u.1).sum := by
      intro m
      induction m with
      | nil => simp
      | cons u m ih =>
        simp only [List.filter_cons]
        cases hu : sameLabel u.1 t.1 with
        | true =>
          have he : u.1 = t.1 := by
            simp only [sameLabel, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hu
            exact Prod.ext hu.2 (Prod.ext hu.1.1 hu.1.2)
          simp only [Bool.not_true, Bool.false_eq_true, if_true, if_false, List.map_cons,
            List.sum_cons, map_add, ih, he]
          ring
        | false =>
          simp only [Bool.not_false, Bool.false_eq_true, if_true, if_false, List.map_cons,
            List.sum_cons, ih]
          ring
    rw [List.map_cons, List.sum_cons, key l, sum_eq_zero_of_cancelsFrom hrest, add_zero,
      ← add_mul, ← map_add, hsum, map_zero, zero_mul]

/-- If the coefficients of each label cancel, the value is that of the rest. -/
theorem eval_eq_of_cancels {f : LinForm} (h : f.cancels = true) :
    f.eval w a b = value f.first * a + value f.second * b + value f.const := by
  rw [eval, sum_eq_zero_of_cancelsFrom h, zero_add]

/-- **A certificate.** After nonnegative multipliers that make the weights cancel, what is left
of nonnegative forms is nonnegative. -/
theorem residue_nonneg {cs : List (Zsqrtd ((5 : ℕ) : ℤ))} {fs : List LinForm}
    (hc : multipliersNonneg cs = true) (hcancel : (combine cs fs).cancels = true)
    (hf : ∀ f ∈ fs, 0 ≤ f.eval w a b) :
    0 ≤ value (combine cs fs).first * a + value (combine cs fs).second * b +
      value (combine cs fs).const :=
  (eval_combine_nonneg hc hf).trans (eval_eq_of_cancels hcancel).le

end LinForm

end SmallIndexSubfactors.Enumeration
