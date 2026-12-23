/-
Alternating words in a sequence of group elements.
-/
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Group

/-!
# Alternating words

A sequence `P` in a group records the lifts of the loops round the branch points of a double
cover of a disc: `(P i)⁻¹ * P j` goes round the `i`-th and then the `j`-th point. The two lifts
of the circle round the points `a, …, a + 2 n - 1` are the alternating words that start with an
inverse and without one.

## Main definitions

* `StableMappingClass.Twists.upperWord`, `StableMappingClass.Twists.lowerWord`: the two words.
-/

namespace StableMappingClass.Twists

variable {G H : Type*} [Group G] [Group H]

/-- The alternating product `(P a)⁻¹ P (a + 1) ⋯ (P (a + 2 n - 2))⁻¹ P (a + 2 n - 1)`. -/
def upperWord (P : ℕ → G) (a : ℕ) : ℕ → G
  | 0 => 1
  | n + 1 => upperWord P a n * ((P (a + 2 * n))⁻¹ * P (a + 2 * n + 1))

/-- The alternating product `P a (P (a + 1))⁻¹ ⋯ P (a + 2 n - 2) (P (a + 2 n - 1))⁻¹`. -/
def lowerWord (P : ℕ → G) (a : ℕ) : ℕ → G
  | 0 => 1
  | n + 1 => lowerWord P a n * (P (a + 2 * n) * (P (a + 2 * n + 1))⁻¹)

variable (P : ℕ → G) (a : ℕ)

/-- The empty upper word. -/
@[simp] theorem upperWord_zero : upperWord P a 0 = 1 := rfl

/-- The empty lower word. -/
@[simp] theorem lowerWord_zero : lowerWord P a 0 = 1 := rfl

/-- The upper word with two more points. -/
theorem upperWord_succ (n : ℕ) :
    upperWord P a (n + 1) = upperWord P a n * ((P (a + 2 * n))⁻¹ * P (a + 2 * n + 1)) := rfl

/-- The lower word with two more points. -/
theorem lowerWord_succ (n : ℕ) :
    lowerWord P a (n + 1) = lowerWord P a n * (P (a + 2 * n) * (P (a + 2 * n + 1))⁻¹) := rfl

/-- The upper word of two points. -/
@[simp] theorem upperWord_one : upperWord P a 1 = (P a)⁻¹ * P (a + 1) := by
  simp [upperWord]

/-- The lower word of two points. -/
@[simp] theorem lowerWord_one : lowerWord P a 1 = P a * (P (a + 1))⁻¹ := by
  simp [lowerWord]

/-- Upper words concatenate. -/
theorem upperWord_add (m n : ℕ) :
    upperWord P a (m + n) = upperWord P a m * upperWord P (a + 2 * m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, upperWord_succ, ih, upperWord_succ, mul_assoc,
      show a + 2 * (m + n) = a + 2 * m + 2 * n by omega]

/-- Lower words concatenate. -/
theorem lowerWord_add (m n : ℕ) :
    lowerWord P a (m + n) = lowerWord P a m * lowerWord P (a + 2 * m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, lowerWord_succ, ih, lowerWord_succ, mul_assoc,
      show a + 2 * (m + n) = a + 2 * m + 2 * n by omega]

/-- An upper word is a lower word between two ends. -/
theorem upperWord_succ' (n : ℕ) :
    upperWord P a (n + 1) = (P a)⁻¹ * lowerWord P (a + 1) n * P (a + 1 + 2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [upperWord_succ, ih, lowerWord_succ, show a + 2 * (n + 1) = a + 1 + 2 * n + 1 by omega,
      show a + 1 + 2 * (n + 1) = a + 1 + 2 * n + 1 + 1 by omega]
    group

/-- A lower word is an upper word between two ends. -/
theorem lowerWord_succ' (n : ℕ) :
    lowerWord P a (n + 1) = P a * upperWord P (a + 1) n * (P (a + 1 + 2 * n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lowerWord_succ, ih, upperWord_succ, show a + 2 * (n + 1) = a + 1 + 2 * n + 1 by omega,
      show a + 1 + 2 * (n + 1) = a + 1 + 2 * n + 1 + 1 by omega]
    group

variable {P a}

/-- Upper words see only their points. -/
theorem upperWord_congr {P' : ℕ → G} {n : ℕ} (h : ∀ i, a ≤ i → i < a + 2 * n → P' i = P i) :
    upperWord P' a n = upperWord P a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [upperWord_succ, upperWord_succ, ih fun i h₁ h₂ => h i h₁ (by omega),
      h _ (by omega) (by omega), h (a + 2 * n + 1) (by omega) (by omega)]

/-- Lower words see only their points. -/
theorem lowerWord_congr {P' : ℕ → G} {n : ℕ} (h : ∀ i, a ≤ i → i < a + 2 * n → P' i = P i) :
    lowerWord P' a n = lowerWord P a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lowerWord_succ, lowerWord_succ, ih fun i h₁ h₂ => h i h₁ (by omega),
      h _ (by omega) (by omega), h (a + 2 * n + 1) (by omega) (by omega)]

/-- Translating the points on both sides conjugates the upper word. -/
theorem upperWord_of_translate {P' : ℕ → G} {n : ℕ} {l r : G}
    (h : ∀ i, a ≤ i → i < a + 2 * n → P' i = l * P i * r) :
    upperWord P' a n = r⁻¹ * upperWord P a n * r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [upperWord_succ, upperWord_succ, ih fun i h₁ h₂ => h i h₁ (by omega),
      h _ (by omega) (by omega), h (a + 2 * n + 1) (by omega) (by omega)]
    group

/-- Translating the points on both sides conjugates the lower word. -/
theorem lowerWord_of_translate {P' : ℕ → G} {n : ℕ} {l r : G}
    (h : ∀ i, a ≤ i → i < a + 2 * n → P' i = l * P i * r) :
    lowerWord P' a n = l * lowerWord P a n * l⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lowerWord_succ, lowerWord_succ, ih fun i h₁ h₂ => h i h₁ (by omega),
      h _ (by omega) (by omega), h (a + 2 * n + 1) (by omega) (by omega)]
    group

/-- The upper word does not change when all points are translated from the left. -/
@[simp] theorem upperWord_mul_left (c : G) (P : ℕ → G) (a n : ℕ) :
    upperWord (fun i => c * P i) a n = upperWord P a n := by
  simpa using upperWord_of_translate (P := P) (a := a) (n := n) (l := c) (r := 1)
    (P' := fun i => c * P i) fun i _ _ => (mul_one _).symm

/-- The lower word is conjugated when all points are translated from the left. -/
@[simp] theorem lowerWord_mul_left (c : G) (P : ℕ → G) (a n : ℕ) :
    lowerWord (fun i => c * P i) a n = c * lowerWord P a n * c⁻¹ :=
  lowerWord_of_translate (r := 1) fun _ _ _ => (mul_one _).symm

/-- A homomorphism sends upper words to upper words. -/
theorem map_upperWord (f : G →* H) (P : ℕ → G) (a n : ℕ) :
    f (upperWord P a n) = upperWord (fun i => f (P i)) a n := by
  induction n with
  | zero => simp
  | succ n ih => simp [upperWord_succ, ih]

/-- A homomorphism sends lower words to lower words. -/
theorem map_lowerWord (f : G →* H) (P : ℕ → G) (a n : ℕ) :
    f (lowerWord P a n) = lowerWord (fun i => f (P i)) a n := by
  induction n with
  | zero => simp
  | succ n ih => simp [lowerWord_succ, ih]

/-- Two sequences are the same up to a translation from the left at the first `m` points. -/
def Same (m : ℕ) (P P' : ℕ → G) : Prop := ∃ c : G, ∀ i < m, P' i = c * P i

namespace Same

variable {m : ℕ} {P P' P'' : ℕ → G}

/-- The relation is reflexive. -/
@[refl] protected theorem refl (m : ℕ) (P : ℕ → G) : Same m P P :=
  ⟨1, fun _ _ => (one_mul _).symm⟩

/-- The relation is symmetric. -/
@[symm] protected theorem symm : Same m P P' → Same m P' P :=
  fun ⟨c, h⟩ => ⟨c⁻¹, fun i hi => by rw [h i hi, inv_mul_cancel_left]⟩

/-- The relation is transitive. -/
@[trans] protected theorem trans : Same m P P' → Same m P' P'' → Same m P P'' :=
  fun ⟨c, h⟩ ⟨d, h'⟩ => ⟨d * c, fun i hi => by rw [h' i hi, h i hi, mul_assoc]⟩

end Same

end StableMappingClass.Twists
