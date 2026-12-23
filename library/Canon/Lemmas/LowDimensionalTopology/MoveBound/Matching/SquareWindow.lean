/-
Windows of square grids, and their count.
-/
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Group

/-!
# Windows in a grid of squares

Two permutations of a finite set are given: `ρ` turns a flag within its square and `F` turns it
around its point, with the relation of a surface between them.  At a good flag both have order
four.  The step up is `F * ρ` and the step to the right `F⁻¹ * ρ⁻¹`.  Where the window of radius `r`
is good, the two steps commute there, and the flags without such a window are at most
`(2 r + 1) ^ 2` times those that are not good.

## Main definitions

* `LowDimensionalTopology.Matching.windowAt`, `IsWindow`: the windows.

## Main results

* `LowDimensionalTopology.Matching.IsWindow.right_windowAt`: the window is a piece of a grid.
* `LowDimensionalTopology.Matching.card_not_isWindow_le`: the area count.
-/

namespace LowDimensionalTopology.Matching

open Equiv

variable {Q : Type*} (F ρ : Perm Q)

/-- The step up from a flag of a grid of squares. -/
def stepUp : Perm Q := F * ρ

/-- The step to the right from a flag of a grid of squares. -/
def stepRight : Perm Q := F⁻¹ * ρ⁻¹

/-- The flag of a window: first to the right, then up. -/
def windowAt (x : Q) (z : ℤ × ℤ) : Q := (stepUp F ρ ^ z.2) ((stepRight F ρ ^ z.1) x)

variable (G : Q → Prop)

/-- All flags of the window of radius `r` at `x` are good. -/
def IsWindow (r : ℕ) (x : Q) : Prop :=
  ∀ z : ℤ × ℤ, |z.1| ≤ r → |z.2| ≤ r → G (windowAt F ρ x z)

variable {F ρ G}

/-- One step up in a window. -/
theorem up_windowAt (x : Q) (z : ℤ × ℤ) :
    stepUp F ρ (windowAt F ρ x z) = windowAt F ρ x (z.1, z.2 + 1) := by
  simp only [windowAt]
  rw [← Perm.mul_apply, zpow_add_one, Commute.eq ((Commute.refl (stepUp F ρ)).zpow_right z.2)]

/-- The two steps commute at a good flag. -/
theorem up_right_comm (hrel : ∀ y, F (ρ.symm (F (ρ.symm y))) = y)
    (hρ : ∀ y, G y → (ρ ^ 4) y = y) (hρG : ∀ y, G y → G (ρ y))
    (hF : ∀ y, G y → (F ^ 4) y = y) {y : Q} (hy : G y) :
    stepUp F ρ (stepRight F ρ y) = stepRight F ρ (stepUp F ρ y) := by
  have hFr : F * ρ⁻¹ = ρ * F⁻¹ := by
    have : F * ρ⁻¹ * (F * ρ⁻¹) = 1 := Equiv.ext fun y => hrel y
    calc F * ρ⁻¹ = (F * ρ⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left this
      _ = _ := by group
  have hFr' : F⁻¹ * ρ = ρ⁻¹ * F := by
    calc F⁻¹ * ρ = ρ⁻¹ * (ρ * F⁻¹) * ρ := by group
      _ = ρ⁻¹ * F := by rw [← hFr]; group
  have h₁ : stepUp F ρ * stepRight F ρ = F ^ 2 * ρ⁻¹ ^ 2 := by
    calc stepUp F ρ * stepRight F ρ = F * (ρ * F⁻¹) * ρ⁻¹ := by
          simp only [stepUp, stepRight]; group
      _ = _ := by rw [← hFr]; simp only [pow_two]; group
  have h₂ : stepRight F ρ * stepUp F ρ = F⁻¹ ^ 2 * ρ ^ 2 := by
    calc stepRight F ρ * stepUp F ρ = F⁻¹ * (ρ⁻¹ * F) * ρ := by
          simp only [stepUp, stepRight]; group
      _ = _ := by rw [← hFr']; simp only [pow_two]; group
  rw [← Perm.mul_apply, ← Perm.mul_apply, h₁, h₂, Perm.mul_apply, Perm.mul_apply]
  have e : (ρ⁻¹ ^ 2) y = (ρ ^ 2) y := by
    rw [inv_pow, Perm.inv_eq_iff_eq, ← Perm.mul_apply, ← pow_add, hρ y hy]
  have hz : G ((ρ ^ 2) y) := by rw [pow_two, Perm.mul_apply]; exact hρG _ (hρG _ hy)
  rw [e, inv_pow, Perm.eq_inv_iff_eq, ← Perm.mul_apply, ← pow_add, hF _ hz]

/-- **In a window one step to the right moves one place to the right.** -/
theorem IsWindow.right_windowAt (hrel : ∀ y, F (ρ.symm (F (ρ.symm y))) = y)
    (hρ : ∀ y, G y → (ρ ^ 4) y = y) (hρG : ∀ y, G y → G (ρ y))
    (hF : ∀ y, G y → (F ^ 4) y = y) {r : ℕ} {x : Q} (hx : IsWindow F ρ G r x) {z : ℤ × ℤ}
    (hz₁ : |z.1| ≤ r) (hz₂ : |z.2| ≤ r) :
    stepRight F ρ (windowAt F ρ x z) = windowAt F ρ x (z.1 + 1, z.2) := by
  obtain ⟨a, b⟩ := z
  dsimp only at hz₁ hz₂ ⊢
  rw [abs_le] at hz₂
  induction b using Int.induction_on with
  | zero =>
    simp only [windowAt, zpow_zero, Perm.one_apply]
    rw [← Perm.mul_apply, zpow_add_one, Commute.eq ((Commute.refl _).zpow_right _)]
  | succ b ih =>
    have hG := hx (a, (b : ℤ)) hz₁ (by rw [abs_le]; constructor <;> omega)
    have := up_right_comm hrel hρ hρG hF hG
    rw [ih ⟨by omega, by omega⟩, up_windowAt, up_windowAt] at this
    exact this.symm
  | pred b ih =>
    have hG := hx (a, -(b : ℤ) - 1) hz₁ (by rw [abs_le]; constructor <;> omega)
    have := up_right_comm hrel hρ hρG hF hG
    rw [up_windowAt, sub_add_cancel, ih ⟨by omega, by omega⟩] at this
    apply (stepUp F ρ).injective
    rw [this, up_windowAt, sub_add_cancel]

/-- **The area count.**  The flags without a good window are at most as many as the flags that are
not good, times the places of a window. -/
theorem card_not_isWindow_le [Finite Q] (r : ℕ) :
    Nat.card {x // ¬ IsWindow F ρ G r x} ≤ (2 * r + 1) ^ 2 * Nat.card {y // ¬ G y} := by
  classical
  have hex : ∀ x : {x // ¬ IsWindow F ρ G r x}, ∃ z : ℤ × ℤ,
      z ∈ Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r ∧ ¬ G (windowAt F ρ x z) := by
    rintro ⟨x, hx⟩
    simp only [IsWindow, not_forall] at hx
    obtain ⟨z, h₁, h₂, h₃⟩ := hx
    exact ⟨z, Finset.mem_product.2
      ⟨Finset.mem_Icc.2 (abs_le.1 h₁), Finset.mem_Icc.2 (abs_le.1 h₂)⟩, h₃⟩
  choose z hz hG using hex
  let f : {x // ¬ IsWindow F ρ G r x} →
      ↥(Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r) × {y // ¬ G y} :=
    fun x => (⟨z x, hz x⟩, ⟨windowAt F ρ x (z x), hG x⟩)
  have hf : Function.Injective f := by
    intro x y e
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    rw [e₁] at e₂
    exact Subtype.ext (Equiv.injective _ (Equiv.injective _ e₂))
  refine (Nat.card_le_card_of_injective f hf).trans (le_of_eq ?_)
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_product, Int.card_Icc,
    pow_two, show ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 by omega]

end LowDimensionalTopology.Matching
