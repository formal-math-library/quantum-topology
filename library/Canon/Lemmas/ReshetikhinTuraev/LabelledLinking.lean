/-
The linking matrix of the closure of a braid word through weighted exponent sums of the word.
-/
import Canon.Lemmas.Braid.LabelledExponent
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# The linking matrix and the weighted exponent sums of a braid word

Let the strands of a braid word carry labels.  The weighted exponent sum of the word
(`Braid.weightedExponent`) for the weight that is `1` on the pair `(μ, μ)` and `0` on the other
pairs of labels is the signed number of the crossings between two strands of the label `μ`.
When the strands are labelled along the components of the closure, this number is the sum of
the entries of the linking matrix of the word at the pairs of components of the label `μ`: the
framings of these components and twice their linking numbers.

## Main results

* `ReshetikhinTuraev.two_mul_weightedExponent_diag`: twice the signed number of the crossings
  between two strands of one label, as a sum of the crossing numbers of the pairs of strands.
* `ReshetikhinTuraev.weightedExponent_eq_sum_linkingMatrix`: the signed number of the
  crossings between two strands of one label, for a labelling along the components, through
  the linking matrix.
-/

namespace ReshetikhinTuraev

variable {n : ℕ} {W : Type*} [DecidableEq W]

/-- Twice the signed number of the crossings between two strands of the label `μ` is the sum
of the signed numbers of crossings of the ordered pairs of strands of the label `μ`, when the
strand in the slot `x` started in the slot `p x`, which has the label `κ₀ (p x)`. -/
theorem two_mul_weightedExponent_diag (μ : W) (κ₀ : Fin n → W) (w : List (Fin (n - 1) × Bool))
    (p : Equiv.Perm (Fin n)) :
    2 * Braid.weightedExponent (fun x y => if x = μ ∧ y = μ then 1 else 0) w (κ₀ ∘ p) =
      ∑ x, ∑ y, (if κ₀ x = μ then 1 else 0) * (if κ₀ y = μ then 1 else 0) *
        crossingAux w p x y := by
  induction w generalizing p with
  | nil =>
    rw [Braid.weightedExponent_nil]
    simp [crossingAux]
  | cons l w ih =>
    have hcomp : (κ₀ ∘ ⇑p) ∘ ⇑(Braid.BraidGroup.adjSwap n l.1) =
        κ₀ ∘ ⇑(p * Braid.BraidGroup.adjSwap n l.1) := rfl
    rw [sum_crossingAux_cons, ← ih, Braid.weightedExponent_cons, hcomp]
    simp only [Function.comp_apply]
    obtain ⟨i, b⟩ := l
    cases b <;> by_cases h1 : κ₀ (p ⟨i.val, by omega⟩) = μ <;>
      by_cases h2 : κ₀ (p ⟨i.val + 1, by omega⟩) = μ <;> simp [h1, h2] <;> ring

/-- **The signed number of the crossings of one label in a closed braid.** When the strands of
a braid word are labelled along the components of its closure, the signed number of the
crossings between two strands of the label `μ` is the sum of the entries of the linking matrix
of the closure at the pairs of components of the label `μ`: the framings of these components
and twice their linking numbers. -/
theorem weightedExponent_eq_sum_linkingMatrix (μ : W) (w : List (Fin (n - 1) × Bool))
    (ω : Component w → W) :
    Braid.weightedExponent (fun x y => if x = μ ∧ y = μ then 1 else 0) w (ω ∘ Component.mk w) =
      ∑ c, ∑ d, if ω c = μ ∧ ω d = μ then linkingMatrix w c d else 0 := by
  have h := two_mul_weightedExponent_diag μ (ω ∘ Component.mk w) w 1
  have h2 : 2 * (∑ c, ∑ d, if ω c = μ ∧ ω d = μ then linkingMatrix w c d else 0) =
      ∑ x, ∑ y, (if (ω ∘ Component.mk w) x = μ then 1 else 0) *
        (if (ω ∘ Component.mk w) y = μ then 1 else 0) * crossingAux w 1 x y := by
    rw [← sum_sum_sum_sum_ite (Component.mk w)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [mul_ite, mul_zero, two_mul_linkingMatrix]
    by_cases hcd : ω c = μ ∧ ω d = μ
    · rw [if_pos hcd]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : Component.mk w x = c ∧ Component.mk w y = d
      · rw [if_pos hxy, if_pos hxy, Function.comp_apply, Function.comp_apply, hxy.1, hxy.2,
          if_pos hcd.1, if_pos hcd.2, one_mul, one_mul]
        rfl
      · rw [if_neg hxy, if_neg hxy]
    · rw [if_neg hcd]
      symm
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : Component.mk w x = c ∧ Component.mk w y = d
      · rw [if_pos hxy, Function.comp_apply, Function.comp_apply, hxy.1, hxy.2]
        by_cases hc : ω c = μ
        · rw [if_neg fun hd => hcd ⟨hc, hd⟩, mul_zero, zero_mul]
        · rw [if_neg hc, zero_mul, zero_mul]
      · rw [if_neg hxy]
  have h3 : ω ∘ Component.mk w = (ω ∘ Component.mk w) ∘ ⇑(1 : Equiv.Perm (Fin n)) := rfl
  rw [h3]
  omega

end ReshetikhinTuraev
