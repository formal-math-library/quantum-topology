/-
Multiples of the variable in the series of the h-adic quantum groups.
-/
import Canon.QuantumGroup.Uh

/-!
# Multiples of the variable in the series of the h-adic quantum groups

The series in the relations of the `h`-adic quantum groups are taken at the multiples `c h` and
`c h T` of the variable, for a scalar `c` and a letter `T`.  Such a substitution rescales the
coefficients.
-/

open PowerSeries QuantumGroup

namespace SharedLemmasB.HadicRescale

/-- Substituting `c h` in a series multiplies the coefficient of degree `n` by `c ^ n`. -/
theorem subst_X_mul_C {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    f.subst (X * C c) = rescale c f := by
  rw [rescale_eq_subst, PowerSeries.smul_eq_C_mul, mul_comm]

/-- Substituting `c h T` in a series over the polynomials in `T` multiplies the coefficient of
degree `n` by `(c T) ^ n`. -/
theorem subst_cartanArg_C {k : Type*} [Field k] (c : k) (f : (Polynomial k)⟦X⟧) :
    f.subst (UhB.cartanArg k (C c)) = rescale (Polynomial.C c * Polynomial.X) f := by
  rw [← subst_X_mul_C, UhB.cartanArg, map_C, map_mul, mul_assoc, mul_comm (C Polynomial.X)]

end SharedLemmasB.HadicRescale
