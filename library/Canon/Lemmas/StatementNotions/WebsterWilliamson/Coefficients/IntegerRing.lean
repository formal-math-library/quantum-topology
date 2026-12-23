import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.FrobeniusForm
import Canon.StatementNotions.WebsterWilliamson.Coefficients
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Frobenius forms on rings of integers

Let `O` be a principal ideal domain that is finite and torsion-free over a principal ideal domain
`A`. Then the linear forms on `O` are a free module of rank one over `O`, so `O` has a Frobenius
form.

## Main results

* `StatementNotions.WebsterWilliamson.hasFrobeniusForm_padicInt`: the ring of integers of a finite
  extension of the field of `ℓ`-adic numbers has a Frobenius form.
-/

open Module

namespace StatementNotions.WebsterWilliamson

section

variable (A O : Type) [CommRing A] [CommRing O] [Algebra A O]

/-- The linear forms on an algebra are a module over it. -/
abbrev dualModule : Module O (Dual A O) where
  smul s g := g ∘ₗ LinearMap.mulLeft A s
  one_smul g := LinearMap.ext fun y ↦ congrArg g (one_mul y)
  mul_smul s s' g := LinearMap.ext fun y ↦
    congrArg g ((congrArg (· * y) (mul_comm s s')).trans (mul_assoc s' s y))
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul s s' g := LinearMap.ext fun y ↦ (congrArg g (add_mul s s' y)).trans (map_add g _ _)
  zero_smul g := LinearMap.ext fun y ↦ (congrArg g (zero_mul y)).trans (map_zero g)

variable [IsDomain A] [IsPrincipalIdealRing A] [IsDomain O] [IsPrincipalIdealRing O]
  [Module.Finite A O] [IsTorsionFree A O]

theorem hasFrobeniusForm_of_isPrincipalIdealRing : HasFrobeniusForm A O := by
  let := dualModule A O
  have hs (s : O) (g : Dual A O) (y : O) : (s • g) y = g (s * y) := rfl
  have : IsScalarTower A O (Dual A O) := ⟨fun a s g ↦ LinearMap.ext fun y ↦ by
    rw [hs, smul_mul_assoc, map_smul]
    rfl⟩
  have : Module.Finite O (Dual A O) := .of_restrictScalars_finite A O _
  have : IsTorsionFree O (Dual A O) := ⟨fun s h g g' e ↦ LinearMap.ext fun y ↦ by
    obtain ⟨a, ha, x, hx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) s).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero h.ne_zero)
    have h' : a • y = s * (x * y) := by rw [Algebra.smul_def, hx, mul_assoc]
    refine mul_left_cancel₀ ha ?_
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, h']
    exact congr($e (x * y))⟩
  have h : finrank O (Dual A O) = 1 := by
    have h' := finrank_mul_finrank A O (Dual A O)
    rw [← (Free.chooseBasis A O).toDualEquiv.finrank_eq] at h'
    exact Nat.eq_of_mul_eq_mul_left finrank_pos (h'.trans (mul_one _).symm)
  obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one h
  refine ⟨e 1, (congrArg Function.Bijective (funext fun x ↦ ?_)).mp e.bijective⟩
  rw [← mul_one x, ← smul_eq_mul, map_smul, smul_eq_mul, mul_one]
  rfl

end

variable (ℓ : ℕ) [Fact ℓ.Prime] (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[ℓ] O]

/-- A domain of characteristic zero is torsion-free over the `ℓ`-adic integers. -/
theorem isTorsionFree_padicInt : IsTorsionFree ℤ_[ℓ] O := by
  refine isTorsionFree_iff_algebraMap_injective.2 ((injective_iff_map_eq_zero _).2 fun a ha ↦ ?_)
  by_contra h
  rw [PadicInt.unitCoeff_spec h, map_mul, map_pow, map_natCast] at ha
  exact mul_ne_zero ((PadicInt.unitCoeff h).isUnit.map (algebraMap ℤ_[ℓ] O)).ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)) ha

variable [Module.Finite ℤ_[ℓ] O]

/-- The prime `ℓ` is no unit in a finite extension of the `ℓ`-adic integers. -/
theorem not_isUnit_natCast : ¬ IsUnit (ℓ : O) := by
  have := isTorsionFree_padicInt ℓ O
  have : FaithfulSMul ℤ_[ℓ] O := inferInstance
  rw [← map_natCast (algebraMap ℤ_[ℓ] O), isUnit_map_iff]
  exact PadicInt.prime_p.not_isUnit

variable [IsPrincipalIdealRing O]

/-- The ring of integers of a finite extension of the field of `ℓ`-adic numbers is free over the
`ℓ`-adic integers and has a Frobenius form. -/
theorem hasFrobeniusForm_padicInt : Module.Free ℤ_[ℓ] O ∧ HasFrobeniusForm ℤ_[ℓ] O :=
  have := isTorsionFree_padicInt ℓ O
  ⟨inferInstance, hasFrobeniusForm_of_isPrincipalIdealRing ℤ_[ℓ] O⟩

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open StatementNotions.WebsterWilliamson

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

instance : Module.Free ℤ_[ℓ] (IntegerRing E) :=
  (hasFrobeniusForm_padicInt ℓ _).1

instance : HasFrobeniusForm ℤ_[ℓ] (IntegerRing E) :=
  (hasFrobeniusForm_padicInt ℓ _).2

end WebsterWilliamson
