/-
Topologically free modules over formal power series are separated and have no torsion.
-/
import Canon.Lemmas.Hadic.Basic
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.Regular.SMul

/-!
# Torsion and separatedness of topologically free modules

In a module over `k⟦h⟧` that is isomorphic to the power series with coefficients in an algebra
multiplication by `h` is injective and only zero is divisible by every power of `h`.

## Main results

* `DeformationQuantization.isSMulRegular`: a deformation quantization has no `h`-torsion.
* `DeformationQuantization.isHausdorff`: a deformation quantization is separated.
-/

open PowerSeries

namespace DeformationQuantization

variable {k A₀ A : Type*} [CommRing k] [CommRing A₀] [Algebra k A₀] [Ring A] [Algebra k⟦X⟧ A]

/-- A topologically free module has no `h`-torsion. -/
theorem isSMulRegular_of_linearEquiv (e : A ≃ₗ[k⟦X⟧] A₀⟦X⟧) : IsSMulRegular A (X : k⟦X⟧) :=
  fun a b hab => by
  refine e.injective (X_mul_cancel ?_)
  have h1 : e ((X : k⟦X⟧) • a) = e ((X : k⟦X⟧) • b) := congrArg e hab
  rwa [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, algebraMap_apply'', map_X] at h1

/-- In a topologically free module only zero is divisible by every power of `h`. -/
theorem isHausdorff_of_linearEquiv (e : A ≃ₗ[k⟦X⟧] A₀⟦X⟧) :
    IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A := by
  refine (Hadic.isHausdorff_span_iff _).2 fun x hx => e.injective (ext fun n => ?_)
  obtain ⟨y, rfl⟩ := hx (n + 1)
  rw [map_smul, map_zero, map_zero, Algebra.smul_def, algebraMap_apply'', map_pow, map_X,
    coeff_X_pow_mul', if_neg (by omega)]

/-- A deformation quantization has no `h`-torsion. -/
theorem isSMulRegular (Q : DeformationQuantization k A₀ A) : IsSMulRegular A (X : k⟦X⟧) :=
  isSMulRegular_of_linearEquiv Q.topologicallyFree.some

/-- In a deformation quantization only zero is divisible by every power of `h`. -/
theorem isHausdorff (Q : DeformationQuantization k A₀ A) :
    IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A :=
  isHausdorff_of_linearEquiv Q.topologicallyFree.some

end DeformationQuantization
