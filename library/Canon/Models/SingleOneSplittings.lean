import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.Finsupp.Antidiagonal

namespace SingleOneSplittings

variable {α : Type*} [DecidableEq α]

/-- The antidiagonal of `single i 1` is `{(0, single i 1), (single i 1, 0)}`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem antidiagonal_single_one (i : α) :
    Finset.HasAntidiagonal.antidiagonal (Finsupp.single i 1) =
      {(0, Finsupp.single i 1), (Finsupp.single i 1, 0)} := by
  rw [Finsupp.antidiagonal_single]
  have h1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := rfl
  rw [h1, Finset.map_insert, Finset.map_singleton]
  simp

omit [DecidableEq α] in
/-- The two splittings of `single i 1` differ.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem pair_ne (i : α) : ((0 : α →₀ ℕ), Finsupp.single i 1) ≠ (Finsupp.single i 1, 0) :=
  fun h => Finsupp.single_ne_zero.2 one_ne_zero (Prod.mk.inj h).2

variable {ι : Type*} [DecidableEq ι] {β : ι → Type*} [∀ i, AddCommMonoid (β i)]

/-- The component at `a` of `of a x + of b y` is `x` when `a ≠ b`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem of_add_of_apply_left {a b : ι} (hab : a ≠ b) (x : β a) (y : β b) :
    (DirectSum.of β a x + DirectSum.of β b y) a = x := by
  rw [DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hab, add_zero]

/-- The component at `b` of `of a x + of b y` is `y` when `a ≠ b`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem of_add_of_apply_right {a b : ι} (hab : a ≠ b) (x : β a) (y : β b) :
    (DirectSum.of β a x + DirectSum.of β b y) b = y := by
  rw [DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hab.symm, zero_add]

end SingleOneSplittings
