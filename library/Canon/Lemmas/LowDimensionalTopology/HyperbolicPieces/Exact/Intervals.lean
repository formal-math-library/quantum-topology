/-
Integer polynomials evaluated on rational intervals.
-/
import Canon.Lemmas.Computability.IntegerSystem
import Canon.Lemmas.Computability.WordPrimrec
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Values of integer polynomials on rational intervals

A polynomial is a list of coefficients from the constant one on.  Horner's rule on an interval
gives a box around all values there, continuous in the ends and exact when they agree.  For ends
with one denominator the box is computed in integers after clearing it.  So the sign of a value
at a real point is found from a small rational interval around the point.

## Main definitions

* `LowDimensionalTopology.Exact.polyVal`, `LowDimensionalTopology.Exact.boxVal`, `LowDimensionalTopology.Exact.intBox`.

## Main results

* `LowDimensionalTopology.Exact.polyVal_mem_boxVal`, `LowDimensionalTopology.Exact.continuous_boxVal`,
  `LowDimensionalTopology.Exact.boxVal_self`, `LowDimensionalTopology.Exact.intBox_cast`.
-/

namespace LowDimensionalTopology.Exact

/-- The value of a list of coefficients at a real number. -/
def polyVal : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: t, x => c + x * polyVal t x

/-- The least product of an end of an interval with an end of another. -/
def loProd {α : Type*} [Mul α] [Min α] (s t l h : α) : α :=
  min (min (s * l) (s * h)) (min (t * l) (t * h))

/-- The greatest product of an end of an interval with an end of another. -/
def hiProd {α : Type*} [Mul α] [Max α] (s t l h : α) : α :=
  max (max (s * l) (s * h)) (max (t * l) (t * h))

/-- The box of the values of a polynomial on the interval `[s, t]`. -/
noncomputable def boxVal : List ℤ → ℝ → ℝ → ℝ × ℝ
  | [], _, _ => (0, 0)
  | c :: r, s, t =>
    (c + loProd s t (boxVal r s t).1 (boxVal r s t).2,
      c + hiProd s t (boxVal r s t).1 (boxVal r s t).2)

/-- The box on `[a / d, b / d]` times the power of `d` to the length, in integers. -/
def intBox (a b : ℤ) (d : ℕ) : List ℤ → ℤ × ℤ × ℤ :=
  List.foldr (fun c r => (c * (r.2.2 * d) + loProd a b r.1 r.2.1,
    c * (r.2.2 * d) + hiProd a b r.1 r.2.1, r.2.2 * d)) (0, 0, 1)

/-- A product of two numbers between given ends is between the extreme products of the ends. -/
theorem mul_mem_prods {s t x l h y : ℝ} (hx : s ≤ x ∧ x ≤ t) (hy : l ≤ y ∧ y ≤ h) :
    loProd s t l h ≤ x * y ∧ x * y ≤ hiProd s t l h := by
  have hsy : min (s * l) (s * h) ≤ s * y ∧ s * y ≤ max (s * l) (s * h) := by
    rcases le_total 0 s with hs | hs
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 hs),
        (mul_le_mul_of_nonneg_left hy.2 hs).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 hs),
        (mul_le_mul_of_nonpos_left hy.1 hs).trans (le_max_left _ _)⟩
  have hty : min (t * l) (t * h) ≤ t * y ∧ t * y ≤ max (t * l) (t * h) := by
    rcases le_total 0 t with ht | ht
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 ht),
        (mul_le_mul_of_nonneg_left hy.2 ht).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 ht),
        (mul_le_mul_of_nonpos_left hy.1 ht).trans (le_max_left _ _)⟩
  rcases le_total 0 y with hy0 | hy0
  · exact ⟨((min_le_left _ _).trans hsy.1).trans (mul_le_mul_of_nonneg_right hx.1 hy0),
      (mul_le_mul_of_nonneg_right hx.2 hy0).trans (hty.2.trans (le_max_right _ _))⟩
  · exact ⟨((min_le_right _ _).trans hty.1).trans (mul_le_mul_of_nonpos_right hx.2 hy0),
      (mul_le_mul_of_nonpos_right hx.1 hy0).trans (hsy.2.trans (le_max_left _ _))⟩

/-- **The box holds the values on the interval.** -/
theorem polyVal_mem_boxVal (p : List ℤ) {s t x : ℝ} (hs : s ≤ x) (ht : x ≤ t) :
    (boxVal p s t).1 ≤ polyVal p x ∧ polyVal p x ≤ (boxVal p s t).2 := by
  induction p with
  | nil => simp [boxVal, polyVal]
  | cons c r ih =>
    have := mul_mem_prods (And.intro hs ht) ih
    simp only [boxVal, polyVal, add_le_add_iff_left]
    exact this

/-- The box depends continuously on the ends. -/
theorem continuous_boxVal (p : List ℤ) : Continuous fun q : ℝ × ℝ => boxVal p q.1 q.2 := by
  induction p with
  | nil => exact continuous_const
  | cons c r ih =>
    simp only [boxVal, loProd, hiProd]
    fun_prop

/-- The box on one point is the value. -/
theorem boxVal_self (p : List ℤ) (x : ℝ) : boxVal p x x = (polyVal p x, polyVal p x) := by
  induction p with
  | nil => rfl
  | cons c r ih => simp [boxVal, polyVal, ih, loProd, hiProd]

/-- A nonnegative factor leaves the least and the greatest product in place. -/
theorem prods_mul (s t l h : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    loProd s t l h * k = min (min (s * l * k) (s * h * k)) (min (t * l * k) (t * h * k)) ∧
      hiProd s t l h * k = max (max (s * l * k) (s * h * k)) (max (t * l * k) (t * h * k)) := by
  simp [loProd, hiProd, min_mul_of_nonneg _ _ hk, max_mul_of_nonneg _ _ hk]

/-- **The integer box is the box with the denominator cleared.** -/
theorem intBox_cast (a b : ℤ) {d : ℕ} (hd : 0 < d) (p : List ℤ) :
    ((intBox a b d p).1 : ℝ) = (boxVal p (a / d) (b / d)).1 * (d : ℝ) ^ p.length ∧
      ((intBox a b d p).2.1 : ℝ) = (boxVal p (a / d) (b / d)).2 * (d : ℝ) ^ p.length ∧
        ((intBox a b d p).2.2 : ℝ) = (d : ℝ) ^ p.length := by
  induction p with
  | nil => simp [intBox, boxVal]
  | cons c r ih =>
    have hr : intBox a b d (c :: r) = (c * ((intBox a b d r).2.2 * d) +
        loProd a b (intBox a b d r).1 (intBox a b d r).2.1,
      c * ((intBox a b d r).2.2 * d) + hiProd a b (intBox a b d r).1 (intBox a b d r).2.1,
      (intBox a b d r).2.2 * d) := rfl
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have he : ∀ u v : ℝ, u / d * v * ((d : ℝ) ^ r.length * d) = u * (v * (d : ℝ) ^ r.length) :=
      fun u v => by field_simp
    obtain ⟨hl, hh, hp⟩ := ih
    rw [hr, List.length_cons, pow_succ]
    refine ⟨?_, ?_, by push_cast; rw [hp]⟩
    · simp only [boxVal, add_mul]
      rw [(prods_mul _ _ _ _ (k := (d : ℝ) ^ r.length * d) (by positivity)).1]
      simp only [he, ← hl, ← hh, loProd]
      push_cast
      rw [hp]
    · simp only [boxVal, add_mul]
      rw [(prods_mul _ _ _ _ (k := (d : ℝ) ^ r.length * d) (by positivity)).2]
      simp only [he, ← hl, ← hh, hiProd]
      push_cast
      rw [hp]

section Computability

open Primrec

/-- The lesser of two integers is primitive recursive. -/
theorem primrec_int_min : Primrec₂ (min : ℤ → ℤ → ℤ) :=
  ((Primrec.ite (StandardForms.JonesTail.primrecRel_int_le.comp fst snd) fst snd).of_eq
    fun p => (min_def p.1 p.2).symm).to₂

/-- The greater of two integers is primitive recursive. -/
theorem primrec_int_max : Primrec₂ (max : ℤ → ℤ → ℤ) :=
  ((Primrec.ite (StandardForms.JonesTail.primrecRel_int_le.comp fst snd) snd fst).of_eq
    fun p => (max_def p.1 p.2).symm).to₂

/-- The integer box is primitive recursive. -/
theorem primrec_intBox : Primrec fun q : (ℤ × ℤ × ℕ) × List ℤ =>
    intBox q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have hmul := StandardForms.JonesTail.primrec_int_mul
  let α := ((ℤ × ℤ × ℕ) × List ℤ) × (ℤ × (ℤ × ℤ × ℤ))
  have ha : Primrec fun z : α => z.1.1.1 := fst.comp (fst.comp fst)
  have hb : Primrec fun z : α => z.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hl : Primrec fun z : α => z.2.2.1 := fst.comp (snd.comp snd)
  have hh : Primrec fun z : α => z.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hd : Primrec fun z : α => z.2.2.2.2 * (z.1.1.2.2 : ℤ) :=
    hmul.comp (snd.comp (snd.comp (snd.comp snd)))
      (StandardForms.JonesTail.primrec_int_natCast.comp (snd.comp (snd.comp (fst.comp fst))))
  have hc : Primrec fun z : α => z.2.1 * (z.2.2.2.2 * (z.1.1.2.2 : ℤ)) :=
    hmul.comp (fst.comp snd) hd
  have hlo : Primrec fun z : α => loProd z.1.1.1 z.1.1.2.1 z.2.2.1 z.2.2.2.1 :=
    primrec_int_min.comp (primrec_int_min.comp (hmul.comp ha hl) (hmul.comp ha hh))
      (primrec_int_min.comp (hmul.comp hb hl) (hmul.comp hb hh))
  have hhi : Primrec fun z : α => hiProd z.1.1.1 z.1.1.2.1 z.2.2.1 z.2.2.2.1 :=
    primrec_int_max.comp (primrec_int_max.comp (hmul.comp ha hl) (hmul.comp ha hh))
      (primrec_int_max.comp (hmul.comp hb hl) (hmul.comp hb hh))
  exact list_foldr snd (Primrec.const (0, 0, 1))
    (Primrec.pair (int_add.comp hc hlo)
      (Primrec.pair (int_add.comp hc hhi) hd)).to₂

end Computability

end LowDimensionalTopology.Exact
