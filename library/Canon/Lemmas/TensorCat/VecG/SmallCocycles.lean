/-
Small explicit cocycles and cochains on cyclic groups.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Small cocycles on cyclic groups

Examples over `ℚ` for the tests of twisted cochains and twisted group algebras.

* `TensorCat.VecG.SmallCocycles.sign₂`: the non-trivial 3-cocycle of the group with two elements.
* `TensorCat.VecG.SmallCocycles.boundary₃`: a coboundary on the group with three elements, of the
  cochain `TensorCat.VecG.SmallCocycles.lopsided`.
-/

namespace TensorCat

namespace VecG

namespace SmallCocycles

/-- The generator of the group with two elements. -/
def gen₂ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The generator of the group with three elements. -/
def gen₃ : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1

/-- The 3-cocycle of the group with two elements that is `-1` at the triple of the generator. -/
def sign₂ : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ :=
  ⟨fun a b c => if a = gen₂ ∧ b = gen₂ ∧ c = gen₂ then -1 else 1, by
    have key : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = gen₂ := by decide
    have h1 : gen₂ ≠ 1 := by decide
    have h2 : gen₂ * gen₂ = 1 := by decide
    rw [groupCohomology.mem_mulCocycles₃]
    intro a b c d
    rcases key a with rfl | rfl <;> rcases key b with rfl | rfl <;>
      rcases key c with rfl | rfl <;> rcases key d with rfl | rfl <;>
      simp [h2, h1.symm]⟩

/-- A normalized cochain on the group with three elements that is not symmetric. -/
def lopsided : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → ℚˣ := fun a b =>
  if a = gen₃ ∧ b = gen₃ * gen₃ then Units.mk0 2 two_ne_zero else 1

/-- The coboundary of `lopsided`, with the sign for which `lopsided` trivializes it. -/
def boundary₃ : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℚˣ :=
  ⟨fun a b c => lopsided a b * lopsided (a * b) c * (lopsided b c * lopsided a (b * c))⁻¹, by
    rw [groupCohomology.mem_mulCocycles₃]
    intro a b c d
    simp only [mul_assoc a b c, mul_assoc b c d]
    generalize lopsided a b = x₁
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel⟩

/-- A cochain on a subgroup of the group with three elements, from `lopsided`. -/
def lopsidedTop : (⊤ : Subgroup (Multiplicative (ZMod 3))) →
    (⊤ : Subgroup (Multiplicative (ZMod 3))) → ℚˣ :=
  fun a b => lopsided a b

end SmallCocycles

end VecG

end TensorCat
