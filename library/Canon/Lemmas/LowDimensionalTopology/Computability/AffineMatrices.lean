/-
Gluing equations of two by two matrices that depend affinely on integer parameters.
-/
import Canon.Lemmas.Computability.IntegerSystem
import Canon.Lemmas.Computability.WordPrimrec
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Gluing equations as linear systems

An affine form is a list of coefficients and a constant term, and four of them make a matrix that
depends affinely on the parameters.  For constant matrices `A`, `B` and two affine matrices `H`,
`H'` the equation `A * H = H' * B` is four linear equations.  A system may be moved to fresh
parameters by putting zeros before its coefficients.

## Main definitions

* `LowDimensionalTopology.AffineGluing.value`, `LowDimensionalTopology.AffineGluing.shift`,
  `LowDimensionalTopology.AffineGluing.gluingRows`.

## Main results

* `LowDimensionalTopology.AffineGluing.solves_gluingRows_iff`: the rows say that the equation holds.
* `LowDimensionalTopology.AffineGluing.eval_shift`: shifted forms read the parameters beyond the shift.
-/

open Computability Computability.IntegerSystem Finset

namespace LowDimensionalTopology.AffineGluing

/-- An affine form: coefficients and constant term. -/
abbrev Form : Type := List ℤ × ℤ

/-- An affine matrix: four forms, row by row. -/
abbrev Entries : Type := (Form × Form) × (Form × Form)

/-- A constant matrix: four integers, row by row. -/
abbrev Constants : Type := (ℤ × ℤ) × (ℤ × ℤ)

/-- The value of a form at parameters. -/
def formValue (a : Form) (x : List ℤ) : ℤ :=
  eval a.1 x + a.2

/-- The value of an affine matrix at parameters. -/
def value (H : Entries) (x : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![formValue H.1.1 x, formValue H.1.2 x; formValue H.2.1 x, formValue H.2.2 x]

/-- The matrix with the given constants. -/
def const (A : Constants) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![A.1.1, A.1.2; A.2.1, A.2.2]

/-- The coefficient list of a linear combination of forms, as long as needed. -/
def combine (l : List (ℤ × Form)) : List ℤ :=
  (List.range (l.map fun p => p.2.1.length).sum).map fun j =>
    (l.map fun p => p.1 * p.2.1.getD j 0).sum

/-- The equation saying that a linear combination of forms vanishes. -/
def vanishes (l : List (ℤ × Form)) : List ℤ × ℤ :=
  (combine l, -(l.map fun p => p.1 * p.2.2).sum)

/-- The four equations of `A * H = H' * B`. -/
def gluingRows (A : Constants) (H H' : Entries) (B : Constants) : List (List ℤ × ℤ) :=
  [vanishes [(A.1.1, H.1.1), (A.1.2, H.2.1), (-B.1.1, H'.1.1), (-B.2.1, H'.1.2)],
    vanishes [(A.1.1, H.1.2), (A.1.2, H.2.2), (-B.1.2, H'.1.1), (-B.2.2, H'.1.2)],
    vanishes [(A.2.1, H.1.1), (A.2.2, H.2.1), (-B.1.1, H'.2.1), (-B.2.1, H'.2.2)],
    vanishes [(A.2.1, H.1.2), (A.2.2, H.2.2), (-B.1.2, H'.2.1), (-B.2.2, H'.2.2)]]

/-- A sum of a list of sums over one finite set is the sum of the sums. -/
theorem sum_map_sum {α : Type*} (l : List α) (s : Finset ℕ) (f : α → ℕ → ℤ) :
    (l.map fun a => ∑ j ∈ s, f a j).sum = ∑ j ∈ s, (l.map fun a => f a j).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, sum_add_distrib]

/-- The value of a combination is the combination of the values. -/
theorem eval_combine (l : List (ℤ × Form)) (x : List ℤ) :
    eval (combine l) x = (l.map fun p => p.1 * eval p.2.1 x).sum := by
  set n := (l.map fun p => p.2.1.length).sum with hn
  have hlen : ∀ p ∈ l, p.2.1.length ≤ n := fun p hp =>
    List.le_sum_of_mem (List.mem_map.2 ⟨p, hp, rfl⟩)
  calc eval (combine l) x = ∑ j ∈ range n, (combine l).getD j 0 * x.getD j 0 :=
        eval_eq_sum x (by simp [combine, hn])
    _ = ∑ j ∈ range n, (l.map fun p => p.1 * (p.2.1.getD j 0 * x.getD j 0)).sum := by
        refine sum_congr rfl fun j hj => ?_
        rw [List.getD_eq_getElem _ _ (by simpa [combine, hn] using hj)]
        simp [combine, ← List.sum_map_mul_right, mul_assoc]
    _ = (l.map fun p => ∑ j ∈ range n, p.1 * (p.2.1.getD j 0 * x.getD j 0)).sum :=
        (sum_map_sum l _ _).symm
    _ = _ := by
        congr 1
        refine List.map_congr_left fun p hp => ?_
        rw [← mul_sum, eval_eq_sum x (hlen p hp)]

/-- The equation of a combination says that it vanishes. -/
theorem eval_vanishes_iff (l : List (ℤ × Form)) (x : List ℤ) :
    eval (vanishes l).1 x = (vanishes l).2 ↔ (l.map fun p => p.1 * formValue p.2 x).sum = 0 := by
  rw [vanishes, eval_combine, eq_neg_iff_add_eq_zero]
  simp [formValue, mul_add, List.sum_map_add]

/-- **The rows are the gluing equation.** -/
theorem solves_gluingRows_iff (A : Constants) (H H' : Entries) (B : Constants) (x : List ℤ) :
    (∀ e ∈ gluingRows A H H' B, eval e.1 x = e.2) ↔
      const A * value H x = value H' x * const B := by
  have hext : const A * value H x = value H' x * const B ↔
      ∀ i j, (const A * value H x) i j = (value H' x * const B) i j :=
    ⟨fun h i j => by rw [h], fun h => Matrix.ext h⟩
  rw [hext]
  simp only [gluingRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff,
    and_true, eval_vanishes_iff, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, const,
    value, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A form moved beyond the first `k` parameters. -/
def shift (k : ℕ) (a : Form) : Form :=
  (List.replicate k 0 ++ a.1, a.2)

/-- An affine matrix moved beyond the first `k` parameters. -/
def shiftEntries (k : ℕ) (H : Entries) : Entries :=
  ((shift k H.1.1, shift k H.1.2), (shift k H.2.1, shift k H.2.2))

/-- A shifted form reads the parameters beyond the shift. -/
theorem eval_shift (k : ℕ) (a : Form) (x : List ℤ) :
    eval (shift k a).1 x = eval a.1 (x.drop k) := by
  rw [eval, eval, shift, List.length_append, List.length_replicate, sum_range_add]
  have h₀ : ∀ j ∈ range k, (List.replicate k (0 : ℤ) ++ a.1).getD j 0 * x.getD j 0 = 0 := by
    intro j hj
    rw [List.getD_append _ _ _ _ (by simpa using hj)]
    simp
  rw [sum_eq_zero h₀, zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A shifted matrix takes the value at the parameters beyond the shift. -/
theorem value_shiftEntries (k : ℕ) (H : Entries) (x : List ℤ) :
    value (shiftEntries k H) x = value H (x.drop k) := by
  simp only [value, shiftEntries, formValue, eval_shift]
  rfl

/-- A form within the first parameters does not read the later ones. -/
theorem eval_append {a x : List ℤ} (h : a.length ≤ x.length) (y : List ℤ) :
    eval a (x ++ y) = eval a x :=
  sum_congr rfl fun j hj => by
    rw [List.getD_append _ _ _ _ (lt_of_lt_of_le (mem_range.1 hj) h)]

section Computability

open Primrec

/-- A combination is primitive recursive. -/
theorem primrec_combine : Primrec combine := by
  have hlen : Primrec fun l : List (ℤ × Form) => (l.map fun p => p.2.1.length).sum :=
    (list_foldr (list_map Primrec.id (list_length.comp (fst.comp (snd.comp snd))).to₂)
      (Primrec.const 0) (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun l => by
        simp [List.sum_eq_foldr]
  refine list_map (list_range.comp hlen) ?_
  exact (StandardForms.JonesTail.primrec_int_list_sum.comp (list_map fst
    (StandardForms.JonesTail.primrec_int_mul.comp (fst.comp snd)
      (primrec_weight.comp (fst.comp (snd.comp snd)) (snd.comp fst))).to₂)).to₂

/-- The equation of a combination is primitive recursive. -/
theorem primrec_vanishes : Primrec vanishes :=
  Primrec.pair primrec_combine (int_neg.comp (StandardForms.JonesTail.primrec_int_list_sum.comp
    (list_map Primrec.id (StandardForms.JonesTail.primrec_int_mul.comp (fst.comp snd)
      (snd.comp (snd.comp snd))).to₂)))

/-- A shifted form is primitive recursive. -/
theorem primrec_shift : Primrec₂ shift := by
  have hrep : Primrec fun k : ℕ => List.replicate k (0 : ℤ) :=
    (list_map list_range (Primrec.const (0 : ℤ)).to₂).of_eq fun k => by simp [List.map_const']
  exact (Primrec.pair (list_append.comp (hrep.comp fst) (fst.comp snd)) (snd.comp snd)).to₂

end Computability

end LowDimensionalTopology.AffineGluing
