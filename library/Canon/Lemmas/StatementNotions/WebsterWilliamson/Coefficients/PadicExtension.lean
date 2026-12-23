import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.PID

/-!
# The integers of finite extensions of the `ℓ`-adic numbers

## Main results

* `StatementNotions.WebsterWilliamson.isIntegral_iff_norm_le_one`: the integral elements of the
  algebraic closure of the `ℓ`-adic numbers are those of norm at most one.
* `StatementNotions.WebsterWilliamson.isPrincipalIdealRing_integralClosure`: the integers of a finite
  extension are a principal ideal domain.
-/

namespace StatementNotions.WebsterWilliamson

open Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The integral elements of the algebraic closure of the `ℓ`-adic numbers are those of norm at most
one. -/
theorem isIntegral_iff_norm_le_one (x : PadicAlgCl ℓ) : IsIntegral ℤ_[ℓ] x ↔ ‖x‖ ≤ 1 := by
  have hx : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm, spectralValue_le_one_iff (minpoly.monic hx)]
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[ℓ] h, coeff_map]
    exact PadicInt.norm_le_one _
  · have h' : minpoly ℚ_[ℓ] x ∈ lifts (algebraMap ℤ_[ℓ] ℚ_[ℓ]) :=
      (lifts_iff_coeff_lifts _).2 fun n ↦ ⟨⟨_, h n⟩, rfl⟩
    obtain ⟨q, hq, -, hq'⟩ := lifts_and_natDegree_eq_and_monic h' (minpoly.monic hx)
    refine ⟨q, hq', ?_⟩
    rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ], ← eval₂_map, hq]
    exact minpoly.aeval _ x

variable (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))

instance : IsScalarTower ℤ_[ℓ] E (PadicAlgCl ℓ) := .of_algebraMap_eq fun _ ↦ rfl

variable {E}

theorem norm_integralClosure_le_one (x : integralClosure ℤ_[ℓ] E) :
    ‖((x : E) : PadicAlgCl ℓ)‖ ≤ 1 :=
  (isIntegral_iff_norm_le_one _).1 (x.2.map (IsScalarTower.toAlgHom ℤ_[ℓ] E (PadicAlgCl ℓ)))

/-- The integers of norm one are units. -/
theorem isUnit_of_norm_eq_one {x : integralClosure ℤ_[ℓ] E}
    (h : ‖((x : E) : PadicAlgCl ℓ)‖ = 1) : IsUnit x := by
  have hx : (x : E) ≠ 0 := fun h' ↦ by simp [h'] at h
  have h' : IsIntegral ℤ_[ℓ] (((x : E)⁻¹ : E) : PadicAlgCl ℓ) := by
    rw [isIntegral_iff_norm_le_one]
    simp [h]
  exact .of_mul_eq_one ⟨_, (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ_[ℓ] E (PadicAlgCl ℓ))
    (algebraMap E _).injective).1 h'⟩ (Subtype.ext (mul_inv_cancel₀ hx))

theorem norm_lt_one {x : integralClosure ℤ_[ℓ] E} (hx : x ∈ nonunits (integralClosure ℤ_[ℓ] E)) :
    ‖((x : E) : PadicAlgCl ℓ)‖ < 1 :=
  lt_of_le_of_ne (norm_integralClosure_le_one x) fun h ↦ hx (isUnit_of_norm_eq_one h)

variable (E)

instance : IsLocalRing (integralClosure ℤ_[ℓ] E) := by
  refine .of_nonunits_add fun x y hx hy h ↦ ?_
  obtain ⟨z, hz⟩ := h.exists_right_inv
  have h₁ : ‖((x : E) : PadicAlgCl ℓ) + ((y : E) : PadicAlgCl ℓ)‖ < 1 :=
    (PadicAlgCl.isNonarchimedean ℓ _ _).trans_lt (max_lt (norm_lt_one hx) (norm_lt_one hy))
  have h₂ : (((x : E) : PadicAlgCl ℓ) + ((y : E) : PadicAlgCl ℓ)) * ((z : E) : PadicAlgCl ℓ) = 1 :=
    congrArg (fun t : integralClosure ℤ_[ℓ] E ↦ ((t : E) : PadicAlgCl ℓ)) hz
  have h₃ := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h₁ (norm_integralClosure_le_one z)
  rw [← norm_mul, h₂, norm_one] at h₃
  exact h₃.false

variable [FiniteDimensional ℚ_[ℓ] E]

instance : Module.Finite ℤ_[ℓ] (integralClosure ℤ_[ℓ] E) :=
  IsIntegralClosure.finite ℤ_[ℓ] ℚ_[ℓ] E _

/-- The integers of a finite extension of the `ℓ`-adic numbers are a principal ideal domain. -/
instance isPrincipalIdealRing_integralClosure : IsPrincipalIdealRing (integralClosure ℤ_[ℓ] E) :=
  have : IsDedekindDomain (integralClosure ℤ_[ℓ] E) :=
    integralClosure.isDedekindDomain ℤ_[ℓ] ℚ_[ℓ] E
  .of_finite_maximals ((Set.finite_singleton (IsLocalRing.maximalIdeal _)).subset fun _ hI ↦
    IsLocalRing.eq_maximalIdeal hI)

end StatementNotions.WebsterWilliamson
