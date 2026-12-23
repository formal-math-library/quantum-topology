import Canon.Lemmas.RingTheory.Nilpotent.Log
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The exponential of the nilradical

In a commutative `ℚ`-algebra `A` the exponential is an isomorphism from the nilradical, under
addition, onto the units with nilpotent difference from `1`, and the units of `A` map onto those
of every quotient by a nil ideal. For the multiplicative group this says that its formal completion
at the unit is that of the additive group and that its de Rham space is the quotient by it.

## Main results

* `IsNilpotent.expEquiv`: the isomorphism, natural by `IsNilpotent.map_exp`.
* `IsNilpotent.mulExact_exp_units`: the exact sequence of the units of the reduced quotient.
-/

universe u

namespace IsNilpotent

variable {A : Type u} [CommRing A] [Algebra ℚ A]

variable (A) in
/-- The exponential as a homomorphism from the nilradical to the units. -/
noncomputable def expUnits : Multiplicative (nilradical A) →* Aˣ where
  toFun a := (isUnit_exp (mem_nilradical.1 a.toAdd.2)).unit
  map_one' := Units.ext exp_zero
  map_mul' a b := Units.ext <| exp_add_of_commute (Commute.all _ _)
    (mem_nilradical.1 a.toAdd.2) (mem_nilradical.1 b.toAdd.2)

/-- The value of the exponential homomorphism is the exponential. -/
@[simp]
theorem coe_expUnits (a : Multiplicative (nilradical A)) :
    (expUnits A a : A) = exp (a.toAdd : A) := rfl

/-- The exponential homomorphism is injective. -/
theorem expUnits_injective : Function.Injective (expUnits A) := fun a b h =>
  Subtype.ext <| exp_injOn (mem_nilradical.1 a.toAdd.2) (mem_nilradical.1 b.toAdd.2)
    (congrArg Units.val h)

/-- A unit is an exponential exactly when it differs from `1` by a nilpotent. -/
theorem mem_range_expUnits {u : Aˣ} :
    u ∈ (expUnits A).range ↔ IsNilpotent ((u : A) - 1) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact isNilpotent_exp_sub_one (mem_nilradical.1 a.toAdd.2)
  · intro h
    obtain ⟨a, ha, hexp⟩ := exists_exp_eq h
    refine ⟨Multiplicative.ofAdd ⟨a, mem_nilradical.2 ha⟩, Units.ext ?_⟩
    simpa using hexp

variable (A) in
/-- The nilradical is isomorphic to the group of unipotent units. -/
noncomputable def expEquiv : Multiplicative (nilradical A) ≃* (expUnits A).range :=
  MonoidHom.ofInjective expUnits_injective

/-- The exponentials are exactly the units which become `1` in the reduced quotient. -/
theorem mulExact_exp_units :
    Function.MulExact (expUnits A)
      (Units.map (Ideal.Quotient.mk (nilradical A) : A →* A ⧸ nilradical A)) := by
  intro u
  rw [← MonoidHom.coe_range, SetLike.mem_coe, mem_range_expUnits, Units.ext_iff, ← mem_nilradical,
    ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
  rfl

omit [Algebra ℚ A] in
/-- Units lift along the quotient by an ideal of nilpotent elements. -/
theorem units_map_mk_surjective {I : Ideal A} (hI : I ≤ nilradical A) :
    Function.Surjective (Units.map (Ideal.Quotient.mk I : A →* A ⧸ I)) := by
  intro u
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u : A ⧸ I)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : A ⧸ I)
  have hn : IsNilpotent (a * b - 1) := mem_nilradical.1 <| hI <| Ideal.Quotient.eq_zero_iff_mem.1 <|
    by rw [map_sub, map_mul, ha, hb, Units.mul_inv, map_one, sub_self]
  have hu : IsUnit a := by
    have := hn.isUnit_one_add
    rw [add_sub_cancel] at this
    exact isUnit_of_mul_isUnit_left this
  exact ⟨hu.unit, Units.ext ha⟩

end IsNilpotent
