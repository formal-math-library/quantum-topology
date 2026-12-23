import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Multiple zeta values

* `multipleZeta s`: the multiple zeta value `ζ(s₁, …, s_k)` of a list of exponents, a real number.
* `MultipleZeta.IsAdmissible s`: the list is non-empty, of positive entries, with last entry at
  least two; at these lists the series of `multipleZeta` converges.
* `MultipleZeta.weight s`, `MultipleZeta.weightSpace w`, `MultipleZeta.GradedSum`: the weight of
  an index, the rational span of the values of a given weight, and the direct sum of these spans.
-/

noncomputable section

/-- The multiple zeta value `ζ(s₁, …, s_k)` of a list `s = [s₁, …, s_k]` of natural numbers: the
sum, over all strictly increasing `k`-tuples `n₁ < n₂ < ⋯ < n_k` of positive integers, of the real
numbers `1 / (n₁ ^ s₁ ⋯ n_k ^ s_k)`.  The tuples are the order embeddings of `Fin k` into `ℕ+`,
so the largest summation index carries the last exponent.  The sources take `k ≥ 1`, all
`sᵢ ≥ 1` and `s_k ≥ 2`, and then the series converges.

See more: cdm-vassiliev-book p.289
See more: cdm-vassiliev-book p.289
Convention: the value is the unconditional sum, which is `0` where the series does not converge, as for a last exponent `1`; the empty list has the value `1`. -/
def multipleZeta (s : List ℕ) : ℝ :=
  ∑' n : Fin s.length ↪o ℕ+, ∏ i : Fin s.length, (((n i : ℕ) : ℝ) ^ s[i])⁻¹

namespace MultipleZeta

/-- A list of exponents is admissible when it is non-empty, its entries are positive and its
last entry is at least two. -/
def IsAdmissible (s : List ℕ) : Prop :=
  1 ≤ s.length ∧ (∀ a ∈ s, 1 ≤ a) ∧ ∀ a ∈ s.getLast?, 2 ≤ a

/-- The weight of a list of exponents: the sum of its entries. -/
def weight (s : List ℕ) : ℕ :=
  s.sum

/-- The rational span of the multiple zeta values at the admissible lists of weight `w`; in
weight zero, the rational numbers. -/
def weightSpace (w : ℕ) : Submodule ℚ ℝ :=
  if w = 0 then ℚ ∙ (1 : ℝ)
  else Submodule.span ℚ (multipleZeta '' {s | IsAdmissible s ∧ weight s = w})

/-- The direct sum over all weights of the rational spans of the multiple zeta values. -/
abbrev GradedSum : Type :=
  DirectSum ℕ fun w => weightSpace w

@[simp]
theorem weight_nil : weight [] = 0 :=
  rfl

end MultipleZeta

end
