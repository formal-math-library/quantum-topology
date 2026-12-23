import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Square
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Lee's basis

Over `ℚ` Lee's algebra is diagonal in the basis `a = x + 1`, `b = x - 1`: here a colour is a
Boolean, `true` for `a` and `false` for `b`, and `leeWeight c l` is the coefficient of the label
`l` in the basis element of colour `c`. The weights of a labelling of any finite set of circles
form an orthogonal family.
-/

namespace Canon.LinkHomology

open KhovanovLabel

/-- The coefficient of a label in `a = x + 1` (colour `true`) or `b = x - 1` (colour `false`). -/
def leeWeight : Bool → KhovanovLabel → ℚ
  | _, .x => 1
  | true, .one => 1
  | false, .one => -1

/-- The sign `+1` of the colour `a` and `-1` of the colour `b`: the eigenvalue of `x`. -/
def colourSign (c : Bool) : ℚ := if c then 1 else -1

lemma colourSign_ne_zero (c : Bool) : colourSign c ≠ 0 := by cases c <;> norm_num [colourSign]

/-- `m` is diagonal in Lee's basis: `a a = 2 a`, `b b = -2 b`, `a b = 0`. -/
lemma sum_leeWeight_mul (c c' : Bool) (l : KhovanovLabel) :
    ∑ p, ∑ q, leeWeight c p * leeWeight c' q * frobeniusMul (0 : ℚ) 1 p q l =
      if c = c' then 2 * colourSign c * leeWeight c l else 0 := by
  simp only [sum_label]
  cases c <;> cases c' <;> cases l <;>
    simp [leeWeight, frobeniusMul, colourSign] <;> norm_num

/-- `Δ` is diagonal in Lee's basis: `Δ a = a ⊗ a`, `Δ b = b ⊗ b`. -/
lemma sum_leeWeight_comul (c : Bool) (l l' : KhovanovLabel) :
    ∑ p, leeWeight c p * frobeniusComul (0 : ℚ) 1 p l l' = leeWeight c l * leeWeight c l' := by
  simp only [sum_label]
  cases c <;> cases l <;> cases l' <;> simp [leeWeight, frobeniusComul]

/-- Multiplication by `x` has eigenvalue `±1` on Lee's basis. -/
lemma sum_leeWeight_mul_x (c : Bool) (l : KhovanovLabel) :
    ∑ p, leeWeight c p * frobeniusMul (0 : ℚ) 1 .x p l = colourSign c * leeWeight c l := by
  simp only [sum_label]
  cases c <;> cases l <;> simp [leeWeight, frobeniusMul, colourSign]

lemma sum_leeWeight_label (c c' : Bool) :
    ∑ l, leeWeight c l * leeWeight c' l = if c = c' then 2 else 0 := by
  simp only [sum_label]
  cases c <;> cases c' <;> simp [leeWeight] <;> norm_num

lemma sum_leeWeight_colour (l l' : KhovanovLabel) :
    ∑ c, leeWeight c l * leeWeight c l' = if l = l' then 2 else 0 := by
  cases l <;> cases l' <;> simp [leeWeight] <;> norm_num

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of the weights of a labelling under a colouring. -/
def leeWeightProd (c : ι → Bool) (l : ι → KhovanovLabel) : ℚ := ∏ i, leeWeight (c i) (l i)

lemma sum_leeWeightProd_label (c c' : ι → Bool) :
    ∑ l, leeWeightProd c l * leeWeightProd c' l = if c = c' then 2 ^ Fintype.card ι else 0 := by
  simp only [leeWeightProd, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun i l => leeWeight (c i) l * leeWeight (c' i) l]
  simp only [sum_leeWeight_label]
  by_cases h : c = c'
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma sum_leeWeightProd_colour (l l' : ι → KhovanovLabel) :
    ∑ c, leeWeightProd c l * leeWeightProd c l' = if l = l' then 2 ^ Fintype.card ι else 0 := by
  simp only [leeWeightProd, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun i c => leeWeight c (l i) * leeWeight c (l' i)]
  simp only [sum_leeWeight_colour]
  by_cases h : l = l'
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

omit [DecidableEq ι] in
/-- Exchanging `a` and `b` multiplies the weight by `-1` to the number of labels `1`. -/
lemma leeWeightProd_not (c : ι → Bool) (l : ι → KhovanovLabel) :
    leeWeightProd (fun i => !c i) l =
      (∏ i, if l i = .one then -1 else 1) * leeWeightProd c l := by
  rw [leeWeightProd, leeWeightProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases c i <;> cases l i <;> simp [leeWeight]

end Canon.LinkHomology
