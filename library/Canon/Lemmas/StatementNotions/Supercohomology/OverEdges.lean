import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Cochains
import Mathlib.Data.Fin.VecNotation

/-!
# Cocycles on pairs of vertices that are trivial over edges

A cocycle of degree at most four on pairs of vertices is considered that is trivial on tuples in
which one of the two entries takes at most two values.  On the diagonal it is a coboundary, in
degree four up to its values on products of two triangles.

## Main results

* `StatementNotions.OverEdges.diagonal_two`, `StatementNotions.OverEdges.diagonal_three`,
  `StatementNotions.OverEdges.diagonal_four`: the restrictions of cocycles to the diagonal.
-/

namespace StatementNotions.OverEdges

open FurtherProofs.EmergentFermions

variable {ι A : Type} [AddCommGroup A]

/-- A tuple takes at most two values. -/
def TwoValued {n : ℕ} (v : Fin n → ι) : Prop := ∃ a b, ∀ i, v i = a ∨ v i = b

theorem twoValued_three (a b : ι) : TwoValued ![a, a, b] :=
  ⟨a, b, fun i => by fin_cases i <;> simp⟩

theorem twoValued_four (a b : ι) :
    TwoValued ![a, a, a, b] ∧ TwoValued ![a, a, b, b] ∧ TwoValued ![a, b, b, b] := by
  refine ⟨⟨a, b, fun i => ?_⟩, ⟨a, b, fun i => ?_⟩, ⟨a, b, fun i => ?_⟩⟩ <;> fin_cases i <;> simp

theorem twoValued_five (a b : ι) : TwoValued ![a, a, a, a, b] ∧ TwoValued ![a, a, a, b, b] ∧
    TwoValued ![a, a, b, b, b] ∧ TwoValued ![a, b, b, b, b] := by
  refine ⟨⟨a, b, fun i => ?_⟩, ⟨a, b, fun i => ?_⟩, ⟨a, b, fun i => ?_⟩, ⟨a, b, fun i => ?_⟩⟩ <;>
    fin_cases i <;> simp

/-- A cocycle of degree two that is trivial over edges is trivial on the diagonal. -/
theorem diagonal_two {f : ι × ι → ι × ι → ι × ι → A} (hf : ∀ a b c d, deltaTwo f a b c d = 0)
    (h : ∀ a b c p q r, TwoValued ![a, b, c] ∨ TwoValued ![p, q, r] → f (a, p) (b, q) (c, r) = 0)
    (a b c : ι) : f (a, a) (b, b) (c, c) = 0 := by
  have h1 (a b p q r : ι) := h a a b p q r (.inl (twoValued_three a b))
  have h2 (a b p q r : ι) := h p q r a a b (.inr (twoValued_three a b))
  have h0 := hf (a, a) (a, b) (b, b) (c, c)
  simp only [deltaTwo, h1, h2] at h0
  linear_combination (norm := module) -h0

/-- The cochain that a cocycle of degree three is the coboundary of on the diagonal. -/
def fillDiagonalThree (f : ι × ι → ι × ι → ι × ι → ι × ι → A) (a b c : ι) : A :=
  f (a, a) (b, b) (b, c) (c, c)

/-- A cocycle of degree three that is trivial over edges is a coboundary on the diagonal. -/
theorem diagonal_three {f : ι × ι → ι × ι → ι × ι → ι × ι → A}
    (hf : ∀ a b c d e, deltaThree f a b c d e = 0)
    (h : ∀ a b c d p q r s, TwoValued ![a, b, c, d] ∨ TwoValued ![p, q, r, s] →
      f (a, p) (b, q) (c, r) (d, s) = 0) (a b c d : ι) :
    f (a, a) (b, b) (c, c) (d, d) = deltaTwo (fillDiagonalThree f) a b c d := by
  have h1 (a b p q r s : ι) := h a a a b p q r s (.inl (twoValued_four a b).1)
  have h2 (a b p q r s : ι) := h a a b b p q r s (.inl (twoValued_four a b).2.1)
  have h3 (a b p q r s : ι) := h a b b b p q r s (.inl (twoValued_four a b).2.2)
  have h4 (a b p q r s : ι) := h p q r s a a a b (.inr (twoValued_four a b).1)
  have h5 (a b p q r s : ι) := h p q r s a a b b (.inr (twoValued_four a b).2.1)
  have h6 (a b p q r s : ι) := h p q r s a b b b (.inr (twoValued_four a b).2.2)
  have w1 := hf (a, a) (a, c) (b, c) (c, c) (c, d)
  have w2 := hf (a, a) (a, c) (b, c) (b, d) (c, d)
  have w3 := hf (a, a) (a, c) (a, d) (b, d) (c, d)
  have w4 := hf (a, a) (b, b) (b, c) (c, c) (c, d)
  have w5 := hf (a, a) (b, b) (b, c) (b, d) (c, d)
  have w6 := hf (a, a) (b, b) (b, d) (c, d) (d, d)
  have w7 := hf (a, a) (b, b) (c, c) (c, d) (d, d)
  simp only [deltaThree, h1, h2, h3, h4, h5, h6] at w1 w2 w3 w4 w5 w6 w7
  simp only [deltaTwo, fillDiagonalThree]
  linear_combination (norm := module) - w1 + w2 - w3 + w4 - w5 + w6 - w7

/-- The cochain that a cocycle of degree four is the coboundary of on the diagonal, up to products
of triangles. -/
def fillDiagonalFour (f : ι × ι → ι × ι → ι × ι → ι × ι → ι × ι → A) (a b c d : ι) : A :=
  -f (a, a) (a, c) (b, c) (c, c) (c, d) + f (a, a) (a, c) (b, c) (b, d) (c, d) -
  f (a, a) (a, c) (a, d) (b, d) (c, d) + f (a, a) (b, b) (b, c) (c, c) (c, d) -
  f (a, a) (b, b) (b, c) (b, d) (c, d) + f (a, a) (b, b) (b, d) (c, d) (d, d) -
  f (a, a) (b, b) (c, c) (c, d) (d, d)

/-- The value of a cochain of degree four on the product of the triangles `a b c` and `c d e`. -/
def triangles (f : ι × ι → ι × ι → ι × ι → ι × ι → ι × ι → A) (a b c d e : ι) : A :=
  f (a, c) (b, c) (c, c) (c, d) (c, e) - f (a, c) (b, c) (b, d) (c, d) (c, e) +
  f (a, c) (b, c) (b, d) (b, e) (c, e) + f (a, c) (a, d) (b, d) (c, d) (c, e) -
  f (a, c) (a, d) (b, d) (b, e) (c, e) + f (a, c) (a, d) (a, e) (b, e) (c, e)

/-- A cocycle of degree four that is trivial over edges is on the diagonal the sum of a coboundary
and its values on products of triangles. -/
theorem diagonal_four {f : ι × ι → ι × ι → ι × ι → ι × ι → ι × ι → A}
    (hf : ∀ a b c d e g, deltaFour f a b c d e g = 0)
    (h : ∀ a b c d e p q r s t, TwoValued ![a, b, c, d, e] ∨ TwoValued ![p, q, r, s, t] →
      f (a, p) (b, q) (c, r) (d, s) (e, t) = 0) (a b c d e : ι) :
    f (a, a) (b, b) (c, c) (d, d) (e, e) =
      deltaThree (fillDiagonalFour f) a b c d e + triangles f a b c d e := by
  have v1 (a b p q r s t : ι) := h a a a a b p q r s t (.inl (twoValued_five a b).1)
  have v2 (a b p q r s t : ι) := h a a a b b p q r s t (.inl (twoValued_five a b).2.1)
  have v3 (a b p q r s t : ι) := h a a b b b p q r s t (.inl (twoValued_five a b).2.2.1)
  have v4 (a b p q r s t : ι) := h a b b b b p q r s t (.inl (twoValued_five a b).2.2.2)
  have v5 (a b p q r s t : ι) := h p q r s t a a a a b (.inr (twoValued_five a b).1)
  have v6 (a b p q r s t : ι) := h p q r s t a a a b b (.inr (twoValued_five a b).2.1)
  have v7 (a b p q r s t : ι) := h p q r s t a a b b b (.inr (twoValued_five a b).2.2.1)
  have v8 (a b p q r s t : ι) := h p q r s t a b b b b (.inr (twoValued_five a b).2.2.2)
  have h1 := hf (a, a) (a, c) (b, c) (c, c) (c, d) (c, e)
  have h2 := hf (a, a) (a, c) (b, c) (b, d) (c, d) (c, e)
  have h3 := hf (a, a) (a, c) (b, c) (b, d) (b, e) (c, e)
  have h4 := hf (a, a) (a, c) (a, d) (b, d) (c, d) (c, e)
  have h5 := hf (a, a) (a, c) (a, d) (b, d) (b, e) (c, e)
  have h6 := hf (a, a) (a, c) (a, d) (a, e) (b, e) (c, e)
  have h7 := hf (a, a) (a, d) (b, d) (c, d) (d, d) (d, e)
  have h8 := hf (a, a) (a, d) (b, d) (c, d) (c, e) (d, e)
  have h9 := hf (a, a) (a, d) (b, d) (b, e) (c, e) (d, e)
  have h10 := hf (a, a) (a, d) (a, e) (b, e) (c, e) (d, e)
  have h11 := hf (a, a) (b, b) (b, c) (c, c) (c, d) (c, e)
  have h12 := hf (a, a) (b, b) (b, c) (b, d) (c, d) (c, e)
  have h13 := hf (a, a) (b, b) (b, c) (b, d) (b, e) (c, e)
  have h14 := hf (a, a) (b, b) (b, d) (c, d) (d, d) (d, e)
  have h15 := hf (a, a) (b, b) (b, d) (c, d) (c, e) (d, e)
  have h16 := hf (a, a) (b, b) (b, d) (b, e) (c, e) (d, e)
  have h17 := hf (a, a) (b, b) (b, e) (c, e) (d, e) (e, e)
  have h18 := hf (a, a) (b, b) (c, c) (c, d) (d, d) (d, e)
  have h19 := hf (a, a) (b, b) (c, c) (c, d) (c, e) (d, e)
  have h20 := hf (a, a) (b, b) (c, c) (c, e) (d, e) (e, e)
  have h21 := hf (a, a) (b, b) (c, c) (d, d) (d, e) (e, e)
  simp only [deltaFour, v1, v2, v3, v5, v6, v7, v8] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [deltaFour, v1, v2, v4, v8] at h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  simp only [deltaThree, fillDiagonalFour, triangles]
  linear_combination (norm := module) -h1 + h2 - h3 - h4 + h5 - h6 - h7 + h8 - h9 + h10 + h11 -
    h12 + h13 + h14 - h15 + h16 + h17 - h18 + h19 - h20 + h21

end StatementNotions.OverEdges
