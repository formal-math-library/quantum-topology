/-
Additivity and linearity of traces and partial traces; traces over decompositions.
-/
import Canon.Lemmas.Pivotal.Trace
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Traces in preadditive and linear monoidal categories

In a monoidal preadditive category the traces and partial traces of
`Canon.Lemmas.Pivotal.Trace` are additive, and in a monoidal `k`-linear category they are
`k`-linear. Consequences, for a decomposition `𝟙 X = ∑ r, p r ≫ q r` through objects `Z r`
with two-sided duals (mates of the `p r` agreeing):

* `Pivotal.rightTrace_eq_sum_of_decomposition`, `Pivotal.leftTrace_eq_sum_of_decomposition`:
  the trace of `f : X ⟶ X` is the sum of the traces of the compressions `q r ≫ f ≫ p r`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

section additive

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]

/-- The right trace is additive. -/
theorem rightTrace_add (f g : X ⟶ X) :
    rightTrace X X' (f + g) = rightTrace X X' f + rightTrace X X' g := by
  simp [rightTrace]

/-- The right trace of zero is zero. -/
theorem rightTrace_zero : rightTrace X X' (0 : X ⟶ X) = 0 := by
  simp [rightTrace]

/-- The right trace commutes with finite sums. -/
theorem rightTrace_sum {J : Type*} (s : Finset J) (f : J → (X ⟶ X)) :
    rightTrace X X' (∑ j ∈ s, f j) = ∑ j ∈ s, rightTrace X X' (f j) := by
  simp [rightTrace, sum_whiskerRight, Preadditive.comp_sum,
    Preadditive.sum_comp]

/-- The left trace is additive. -/
theorem leftTrace_add (f g : X ⟶ X) :
    leftTrace X X' (f + g) = leftTrace X X' f + leftTrace X X' g := by
  simp [leftTrace]

/-- The left trace of zero is zero. -/
theorem leftTrace_zero : leftTrace X X' (0 : X ⟶ X) = 0 := by
  simp [leftTrace]

/-- The left trace commutes with finite sums. -/
theorem leftTrace_sum {J : Type*} (s : Finset J) (f : J → (X ⟶ X)) :
    leftTrace X X' (∑ j ∈ s, f j) = ∑ j ∈ s, leftTrace X X' (f j) := by
  simp [leftTrace, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]

/-- The right partial trace is additive. -/
theorem rightPartialTrace_add {V W : C} (g h : V ⊗ X ⟶ W ⊗ X) :
    rightPartialTrace X X' (g + h) = rightPartialTrace X X' g + rightPartialTrace X X' h := by
  simp [rightPartialTrace]

/-- The right partial trace commutes with finite sums. -/
theorem rightPartialTrace_sum {V W : C} {J : Type*} (s : Finset J) (h : J → (V ⊗ X ⟶ W ⊗ X)) :
    rightPartialTrace X X' (∑ j ∈ s, h j) = ∑ j ∈ s, rightPartialTrace X X' (h j) := by
  simp [rightPartialTrace, sum_whiskerRight, Preadditive.comp_sum,
    Preadditive.sum_comp]

/-- The left partial trace is additive. -/
theorem leftPartialTrace_add {V W : C} (g h : X ⊗ V ⟶ X ⊗ W) :
    leftPartialTrace X X' (g + h) = leftPartialTrace X X' g + leftPartialTrace X X' h := by
  simp [leftPartialTrace]

/-- The left partial trace commutes with finite sums. -/
theorem leftPartialTrace_sum {V W : C} {J : Type*} (s : Finset J) (h : J → (X ⊗ V ⟶ X ⊗ W)) :
    leftPartialTrace X X' (∑ j ∈ s, h j) = ∑ j ∈ s, leftPartialTrace X X' (h j) := by
  simp [leftPartialTrace, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]

end additive

section linear

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]

/-- The right trace is `k`-linear. -/
theorem rightTrace_smul (a : k) (f : X ⟶ X) :
    rightTrace X X' (a • f) = a • rightTrace X X' f := by
  simp [rightTrace]

/-- The left trace is `k`-linear. -/
theorem leftTrace_smul (a : k) (f : X ⟶ X) :
    leftTrace X X' (a • f) = a • leftTrace X X' f := by
  simp [leftTrace]

/-- The right partial trace is `k`-linear. -/
theorem rightPartialTrace_smul {V W : C} (a : k) (h : V ⊗ X ⟶ W ⊗ X) :
    rightPartialTrace X X' (a • h) = a • rightPartialTrace X X' h := by
  simp [rightPartialTrace]

/-- The left partial trace is `k`-linear. -/
theorem leftPartialTrace_smul {V W : C} (a : k) (h : X ⊗ V ⟶ X ⊗ W) :
    leftPartialTrace X X' (a • h) = a • leftPartialTrace X X' h := by
  simp [leftPartialTrace]

end linear

section decomposition

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]
variable {J : Type*} (s : Finset J) (Z Z' : J → C) [∀ j, ExactPairing (Z j) (Z' j)]
  [∀ j, ExactPairing (Z' j) (Z j)]

/-- If `𝟙 X = ∑ j, p j ≫ q j` through objects `Z j`, and the mates of the `p j` agree, the
right trace of `f : X ⟶ X` is the sum of the right traces of the compressions
`q j ≫ f ≫ p j`. -/
theorem rightTrace_eq_sum_of_decomposition (p : ∀ j, X ⟶ Z j) (q : ∀ j, Z j ⟶ X)
    (hp : ∀ j, MatesAgree X X' (Z j) (Z' j) (p j)) (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 X)
    (f : X ⟶ X) :
    rightTrace X X' f = ∑ j ∈ s, rightTrace (Z j) (Z' j) (q j ≫ f ≫ p j) := by
  calc
    rightTrace X X' f = rightTrace X X' ((∑ j ∈ s, p j ≫ q j) ≫ f) := by
      rw [hpq, Category.id_comp]
    _ = ∑ j ∈ s, rightTrace X X' (p j ≫ q j ≫ f) := by
      rw [Preadditive.sum_comp, rightTrace_sum]
      simp
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rightTrace_cyclic X X' (Z j) (Z' j) (p j) (hp j)]
      simp

/-- If `𝟙 X = ∑ j, p j ≫ q j` through objects `Z j`, and the mates of the `p j` agree, the
left trace of `f : X ⟶ X` is the sum of the left traces of the compressions
`q j ≫ f ≫ p j`. -/
theorem leftTrace_eq_sum_of_decomposition (p : ∀ j, X ⟶ Z j) (q : ∀ j, Z j ⟶ X)
    (hp : ∀ j, MatesAgree X X' (Z j) (Z' j) (p j)) (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 X)
    (f : X ⟶ X) :
    leftTrace X X' f = ∑ j ∈ s, leftTrace (Z j) (Z' j) (q j ≫ f ≫ p j) := by
  calc
    leftTrace X X' f = leftTrace X X' ((∑ j ∈ s, p j ≫ q j) ≫ f) := by
      rw [hpq, Category.id_comp]
    _ = ∑ j ∈ s, leftTrace X X' (p j ≫ q j ≫ f) := by
      rw [Preadditive.sum_comp, leftTrace_sum]
      simp
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [leftTrace_cyclic X X' (Z j) (Z' j) (p j) (hp j)]
      simp

end decomposition

end Pivotal
