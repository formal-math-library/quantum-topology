/-
The parameter `ζ ^ (m ^ 2)`, `m` the order of `ζ ^ 4`, of Frohman, Kania-Bartoszynska and Lê.
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The parameter of the centre of the skein algebra

For a root of unity `ζ`, Frohman, Kania-Bartoszynska and Lê put `m` for the order of `ζ ^ 4` and
`ε = ζ ^ (m ^ 2)`.  This file computes `ε` in the cases used by the tests of
`Skein.centreDiagramSpan`: `ε ^ 4 = 1` always, `ε = ζ` when `ζ ^ 4 = 1`, and `ε = -1` for `ζ` of
order `8`.
-/

namespace Skein

/-- The element `ζ ^ (m ^ 2)`, for `m` the order of `ζ ^ 4`, is a fourth root of the unit. -/
theorem centreParameter_pow_four {G : Type*} [Monoid G] (ζ : G) :
    (ζ ^ orderOf (ζ ^ 4) ^ 2) ^ 4 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, sq, pow_mul, pow_orderOf_eq_one, one_pow]

/-- If `ζ ^ 4 = 1`, then `m = 1` and `ζ ^ (m ^ 2) = ζ`. -/
theorem centreParameter_of_pow_four_eq_one {G : Type*} [Monoid G] {ζ : G} (h : ζ ^ 4 = 1) :
    ζ ^ orderOf (ζ ^ 4) ^ 2 = ζ := by
  rw [h, orderOf_one, one_pow, pow_one]

/-- The complex number `-1`, as a unit, has order `2`. -/
theorem orderOf_neg_one_complex_units : orderOf (-1 : ℂˣ) = 2 := by
  refine orderOf_eq_prime (by simp) fun h => ?_
  have h' : ((-1 : ℂˣ) : ℂ) = 1 := by rw [h, Units.val_one]
  norm_num at h'

/-- For `ζ = -1` the parameter `ζ ^ (m ^ 2)` is `-1`. -/
theorem centreParameter_neg_one : (-1 : ℂˣ) ^ orderOf ((-1 : ℂˣ) ^ 4) ^ 2 = -1 :=
  centreParameter_of_pow_four_eq_one (Even.neg_one_pow ⟨2, rfl⟩)

/-- For a complex number `ζ` of order `8`, the power `ζ ^ 4` has order `2`, and the parameter
`ζ ^ (m ^ 2)` is `ζ ^ 4 = -1`. -/
theorem centreParameter_of_orderOf_eq_eight {ζ : ℂˣ} (h : orderOf ζ = 8) :
    ζ ^ orderOf (ζ ^ 4) ^ 2 = -1 := by
  have hm : orderOf (ζ ^ 4) = 2 := by
    rw [orderOf_pow' ζ (by norm_num : (4 : ℕ) ≠ 0), h]
    rfl
  rw [hm]
  have h1 : (ζ ^ 4) ^ 2 = 1 := by
    rw [← hm]
    exact pow_orderOf_eq_one _
  have h2 : ζ ^ 4 ≠ 1 := fun h4 => by
    have := orderOf_dvd_of_pow_eq_one h4
    rw [h] at this
    omega
  have h3 : ((ζ ^ 4 : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  rcases sq_eq_one_iff.1 h3 with h4 | h4
  · exact absurd (Units.ext h4) h2
  · show ζ ^ 4 = -1
    exact Units.ext (by rw [h4]; simp)

/-- There is a complex number of order `8`. -/
theorem exists_orderOf_complex_units_eq_eight : ∃ ζ : ℂˣ, orderOf ζ = 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  refine ⟨(h.isUnit (by norm_num)).unit, ?_⟩
  rw [← orderOf_units, IsUnit.unit_spec]
  exact h.eq_orderOf.symm

end Skein
