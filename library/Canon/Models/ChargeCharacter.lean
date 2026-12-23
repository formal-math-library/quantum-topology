import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NormNum

namespace ChargeCharacter

/-- Charges: `ℤ` written multiplicatively, dual = inverse.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (a spherical category's
objects as strand set).
-/
def Charge : Type := Multiplicative ℤ

/-- Charges form a commutative group.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
instance : CommGroup Charge := inferInstanceAs (CommGroup (Multiplicative ℤ))

/-- Duality of charges is inversion.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
instance : StarMul Charge where
  star a := a⁻¹
  star_involutive := inv_inv
  star_mul := mul_inv_rev

/-- The integer charge.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
def Charge.toInt (a : Charge) : ℤ := Multiplicative.toAdd (a : Multiplicative ℤ)

/-- The charge of an integer.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
def Charge.ofInt (n : ℤ) : Charge := Multiplicative.ofAdd n

/-- The integer charge of a product is the sum.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
@[simp] theorem Charge.toInt_mul (a b : Charge) : (a * b).toInt = a.toInt + b.toInt := rfl

/-- The unit charge is `0`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
@[simp] theorem Charge.toInt_one : (1 : Charge).toInt = 0 := rfl

/-- The dual charge is the negative.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 10, prose (unnumbered).
-/
@[simp] theorem Charge.toInt_star (a : Charge) : (star a).toInt = -a.toInt := rfl

/-- The character `χ(a) = 2^a`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (pivotal structure).
-/
noncomputable def Charge.chi (a : Charge) : ℚ := 2 ^ a.toInt

/-- `χ` is multiplicative.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (pivotal structure).
-/
@[simp] theorem Charge.chi_mul (a b : Charge) : (a * b).chi = a.chi * b.chi :=
  zpow_add₀ two_ne_zero _ _

/-- `χ` of the unit charge is `1`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (pivotal structure).
-/
@[simp] theorem Charge.chi_one : (1 : Charge).chi = 1 := zpow_zero _

/-- `χ` of the dual charge is the inverse.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (pivotal structure).
-/
@[simp] theorem Charge.chi_star (a : Charge) : (star a).chi = a.chi⁻¹ := zpow_neg _ _

/-- `χ` does not vanish.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (pivotal structure).
-/
theorem Charge.chi_ne_zero (a : Charge) : a.chi ≠ 0 := zpow_ne_zero _ two_ne_zero

/-- `χ` depends only on the integer charge.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (pivotal structure).
-/
theorem Charge.chi_congr {a b : Charge} (h : a.toInt = b.toInt) : a.chi = b.chi := by
  simp only [Charge.chi, h]

/-- The line of `ℚ` that is `0` when `P` holds and `ℚ` otherwise: `{q | P → q = 0}`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (`W(V) = Hom(T, V)`).
-/
def zeroIf (P : Prop) : Submodule ℚ ℚ where
  carrier := {q | P → q = 0}
  add_mem' {x y} hx hy h := by rw [hx h, hy h, add_zero]
  zero_mem' _ := rfl
  smul_mem' c {x} hx h := by rw [hx h, smul_zero]

/-- Under a true condition the line is a point.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (`W(V) = Hom(T, V)`).
-/
theorem chargeW_subsingleton {P : Prop} (hP : P) : Subsingleton {q : ℚ // P → q = 0} :=
  ⟨fun u v => Subtype.ext ((u.2 hP).trans (v.2 hP).symm)⟩

/-- Under a false condition the line is not a point.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (`W(V) = Hom(T, V)`).
-/
theorem chargeW_not_subsingleton {P : Prop} (hP : ¬ P) : ¬ Subsingleton {q : ℚ // P → q = 0} :=
  fun h => zero_ne_one (congrArg Subtype.val
    (h.elim (⟨0, fun h => absurd h hP⟩ : {q : ℚ // P → q = 0}) ⟨1, fun h => absurd h hP⟩))

/-- A cast between two such lines keeps the value.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §3, p. 11, prose (`W(V) = Hom(T, V)`).
-/
@[simp] theorem chargeW_cast {P Q : Prop} (h : {q : ℚ // P → q = 0} = {q : ℚ // Q → q = 0})
    (x : {q : ℚ // P → q = 0}) :
    cast h x = ⟨x.1, fun hQ => x.2 (by_contra fun hP =>
      chargeW_not_subsingleton hP (h ▸ chargeW_subsingleton hQ))⟩ := by
  by_cases hQ : Q
  · exact (chargeW_subsingleton hQ).elim _ _
  · by_cases hP : P
    · exact (chargeW_not_subsingleton hQ (h ▸ chargeW_subsingleton hP)).elim
    · obtain rfl : P = Q := propext ⟨fun h => (hP h).elim, fun h => (hQ h).elim⟩
      rfl

end ChargeCharacter
