/-
Sums of `q`-proper functions.
-/
import Canon.Lemmas.QHolonomic.Proper

/-!
# Sums of `q`-proper functions

The class of `q`-proper functions of `Canon.Lemmas.QHolonomic.Proper` is closed under finite
sums and under multiplication by constants.

* `QHolonomic.IsQProper.add`, `QHolonomic.isQProper_sum`: sums of `q`-proper functions.
* `QHolonomic.IsQProper.const_mul`: constant multiples.
* `QHolonomic.isQProper_zero`: the zero function.
-/

noncomputable section

open Finset

namespace QHolonomic

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spaces `twistSpan v N S` grow with the finite set `S`. -/
theorem twistSpan_mono_right (v : Kˣ) (N : ℕ) {S S' : Finset ((ι → ℤ) → K)} (h : S ⊆ S') :
    twistSpan v N S ≤ twistSpan v N S' :=
  mul_le_mul' le_rfl (Submodule.span_mono (Finset.coe_subset.2 h))

/-- The sum of two `q`-proper functions is `q`-proper. -/
theorem IsQProper.add {v : Kˣ} {F G : (ι → ℤ) → K} (hF : IsQProper v F) (hG : IsQProper v G) :
    IsQProper v (F + G) := by
  classical
  obtain ⟨T₁, c₁, h₁⟩ := hF
  obtain ⟨T₂, c₂, h₂⟩ := hG
  refine ⟨T₁ + T₂, c₁ + c₂, fun m => ?_⟩
  obtain ⟨S₁, hS₁, hb₁⟩ := h₁ m
  obtain ⟨S₂, hS₂, hb₂⟩ := h₂ m
  refine ⟨S₁ ∪ S₂, (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hS₁ hS₂), fun b hb => ?_⟩
  have e₁ : c₁ * (m + 1) ≤ (c₁ + c₂) * (m + 1) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have e₂ : c₂ * (m + 1) ≤ (c₁ + c₂) * (m + 1) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  exact Submodule.add_mem _
    (twistSpan_mono_right v _ Finset.subset_union_left (twistSpan_mono_left v e₁ S₁ (hb₁ b hb)))
    (twistSpan_mono_right v _ Finset.subset_union_right (twistSpan_mono_left v e₂ S₂ (hb₂ b hb)))

/-- The zero function is `q`-proper. -/
theorem isQProper_zero (v : Kˣ) : IsQProper v (0 : (ι → ℤ) → K) :=
  isQProper_const v (0 : K)

/-- A finite sum of `q`-proper functions is `q`-proper. -/
theorem isQProper_sum {v : Kˣ} {α : Type*} (s : Finset α) (F : α → (ι → ℤ) → K)
    (h : ∀ i ∈ s, IsQProper v (F i)) : IsQProper v (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isQProper_zero v
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A constant multiple of a `q`-proper function is `q`-proper. -/
theorem IsQProper.const_mul {v : Kˣ} {F : (ι → ℤ) → K} (r : K) (hF : IsQProper v F) :
    IsQProper v (fun x => r * F x) :=
  (isQProper_const v r).mul hF

end QHolonomic

end
