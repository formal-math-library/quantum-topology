import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The extension of a derivation of a domain to its fraction field

A derivation `D` of a domain `A` over a ring `R` extends to a derivation of the fraction field
`K` of `A`, by the quotient rule.  The ring homomorphism `a ↦ a + (D a) ε` from `A` to the dual
numbers of `K` sends the nonzero elements to units, so it extends to `K`, and the extension is
`x ↦ x + (D x) ε` for the extended derivation.

## Main definitions

* `Derivation.fractionRing K D`: the extension of `D` to the fraction field `K`.

## Main statements

* `Derivation.fractionRing_algebraMap`: it extends `D`.
* `Derivation.eq_zero_of_forall_algebraMap`: a derivation of `K` that vanishes on `A` is zero.
* `Derivation.fractionRing_comm`: the extensions of two commuting derivations commute.
-/

namespace Derivation

open TrivSqZeroExt

variable {R A : Type*} (K : Type*) [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
  [Field K] [Algebra A K] [IsFractionRing A K]

/-- The ring homomorphism `a ↦ a + (D a) ε` from a domain to the dual numbers of its fraction
field, for a derivation `D` of the domain. -/
def toDual (D : Derivation R A A) : A →+* TrivSqZeroExt K K where
  toFun a := inl (algebraMap A K a) + inr (algebraMap A K (D a))
  map_one' := by simp
  map_mul' a b := by
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add, fst_inl, fst_inr,
        add_zero, leibniz, smul_eq_mul, map_add, map_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      ring
  map_zero' := by simp
  map_add' a b := by
    ext <;> simp [add_add_add_comm]

/-- The homomorphism `Derivation.toDual` sends the nonzero elements of the domain to units of the
dual numbers. -/
theorem isUnit_toDual (D : Derivation R A A) (a : nonZeroDivisors A) :
    IsUnit (toDual K D a) := by
  rw [isUnit_iff_isUnit_fst]
  have h : (toDual K D a).fst = algebraMap A K a := by simp [toDual]
  rw [h]
  exact IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2)

/-- The extension of the ring homomorphism `Derivation.toDual` to the fraction field. -/
noncomputable def fractionDual (D : Derivation R A A) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors A) (isUnit_toDual K D)

/-- On the domain the extended homomorphism is `a ↦ a + (D a) ε`. -/
theorem fractionDual_algebraMap (D : Derivation R A A) (a : A) :
    fractionDual K D (algebraMap A K a) = inl (algebraMap A K a) + inr (algebraMap A K (D a)) :=
  IsLocalization.lift_eq _ a

/-- The first component of the extended homomorphism is the identity of the fraction field. -/
theorem fst_fractionDual (D : Derivation R A A) (x : K) : (fractionDual K D x).fst = x := by
  have h : ((fstHom K K K : TrivSqZeroExt K K →ₐ[K] K) : TrivSqZeroExt K K →+* K).comp
      (fractionDual K D) = RingHom.id K :=
    IsLocalization.ringHom_ext (nonZeroDivisors A)
      (RingHom.ext fun a => by simp [fractionDual_algebraMap])
  exact RingHom.congr_fun h x

variable [Algebra R K] [IsScalarTower R A K]

/-- The extension of a derivation of a domain to its fraction field. -/
noncomputable def fractionRing (D : Derivation R A A) : Derivation R K K :=
  Derivation.mk'
    { toFun := fun x => (fractionDual K D x).snd
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        have h : (fractionDual K D (algebraMap R K r)).snd = 0 := by
          rw [IsScalarTower.algebraMap_apply R A K r, fractionDual_algebraMap]
          simp
        rw [Algebra.smul_def, map_mul, snd_mul, h, fst_fractionDual]
        simp [Algebra.smul_def] }
    (fun x y => by
      change (fractionDual K D (x * y)).snd =
        x • (fractionDual K D y).snd + y • (fractionDual K D x).snd
      rw [map_mul, snd_mul, fst_fractionDual, fst_fractionDual]
      simp [mul_comm])

/-- The extension of a derivation to the fraction field agrees with the derivation on the
domain. -/
@[simp]
theorem fractionRing_algebraMap (D : Derivation R A A) (a : A) :
    fractionRing K D (algebraMap A K a) = algebraMap A K (D a) := by
  change (fractionDual K D (algebraMap A K a)).snd = _
  rw [fractionDual_algebraMap]
  simp

omit [Algebra R A] [IsScalarTower R A K] in
/-- A derivation of the fraction field of a domain that vanishes on the domain is zero. -/
theorem eq_zero_of_forall_algebraMap (D : Derivation R K K)
    (h : ∀ a : A, D (algebraMap A K a) = 0) (x : K) : D x = 0 := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hb0 : algebraMap A K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have h1 : D (algebraMap A K a / algebraMap A K b * algebraMap A K b) = 0 := by
    rw [div_mul_cancel₀ _ hb0, h]
  rw [leibniz, h, smul_zero, zero_add, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left hb0

/-- The extensions to the fraction field of two commuting derivations of a domain commute. -/
theorem fractionRing_comm (D₁ D₂ : Derivation R A A) (h : ∀ a, D₁ (D₂ a) = D₂ (D₁ a)) (x : K) :
    fractionRing K D₁ (fractionRing K D₂ x) = fractionRing K D₂ (fractionRing K D₁ x) := by
  have h0 := eq_zero_of_forall_algebraMap (A := A) K ⁅fractionRing K D₁, fractionRing K D₂⁆
    (fun a => by simp [commutator_apply, h]) x
  rwa [commutator_apply, sub_eq_zero] at h0

end Derivation
