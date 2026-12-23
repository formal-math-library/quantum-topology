/-
The first two coefficients of the trace of a braid word, for a representation of a simple Lie
algebra.
-/
import Canon.Lemmas.QuantumInvariant.KillingLinkValue
import Mathlib.LinearAlgebra.BilinearForm.DualLattice

/-!
# The first order of the invariant of a framed link

The value `x` of a framed link of `m` components for a representation on `V` is `(dim V) ^ m` modulo
`h`. If the trace form of the representation is a multiple of the Killing form, the coefficient of
`h` is a multiple of the sum of the framings.

* `QuantumInvariant.IsKillingWordValue.constantCoeff_eq`.
* `QuantumInvariant.IsKillingWordValue.coeff_one_of_traceForm`.
* `QuantumInvariant.IsKillingWordValue.coeff_one_adjoint`.
-/

open PowerSeries
open scoped Manifold

namespace QuantumInvariant.IsKillingWordValue

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {x : ℂ⟦X⟧}

/-- The value of a link of `m` components is `(dim V) ^ m` modulo `h`. -/
theorem constantCoeff_eq (hx : IsKillingWordValue ρ L x) :
    constantCoeff x = (Module.finrank ℂ V : ℂ) ^ m := by
  classical
  have hκ : (killingForm ℂ g).Nondegenerate := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g
  exact (constantCoeff_coeff_one ρ hx (Module.finBasis ℂ g)
    ((killingForm ℂ g).dualBasis hκ (Module.finBasis ℂ g))
    fun a a' => (LinearMap.BilinForm.apply_dualBasis_left hκ _ a a').trans
      (if_congr eq_comm rfl rfl)).1

/-- If the trace form of the representation is `c` times the Killing form, the coefficient `x₁` of
`h` satisfies `2 (dim V) x₁ = c (dim g) (dim V) ^ m` times the sum of the framings. -/
theorem coeff_one_of_traceForm {c : ℂ}
    (hc : ∀ y z, LinearMap.trace ℂ V (ρ y * ρ z) = c * killingForm ℂ g y z)
    (hx : IsKillingWordValue ρ L x) :
    2 * (Module.finrank ℂ V : ℂ) * coeff 1 x =
      ((∑ j, L.framing j : ℤ) : ℂ) * (c * (Module.finrank ℂ g : ℂ)) *
        (Module.finrank ℂ V : ℂ) ^ m := by
  classical
  have hκ : (killingForm ℂ g).Nondegenerate := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g
  have he : ∀ a a', killingForm ℂ g ((killingForm ℂ g).dualBasis hκ (Module.finBasis ℂ g) a)
      (Module.finBasis ℂ g a') = if a = a' then 1 else 0 := fun a a' =>
    (LinearMap.BilinForm.apply_dualBasis_left hκ _ a a').trans (if_congr eq_comm rfl rfl)
  rw [(constantCoeff_coeff_one ρ hx (Module.finBasis ℂ g) _ he).2]
  simp [hc, he, mul_comm]

/-- For the adjoint representation, of dimension `d`, the coefficient of `h` is `d ^ m / 2` times
the sum of the framings. -/
theorem coeff_one_adjoint (hx : IsKillingWordValue (LieAlgebra.ad ℂ g) L x) :
    coeff 1 x = ((∑ j, L.framing j : ℤ) : ℂ) * (Module.finrank ℂ g : ℂ) ^ m / 2 := by
  have h := coeff_one_of_traceForm (c := 1)
    (fun y z => by rw [one_mul, killingForm_apply_apply]; rfl) hx
  have hd : (Module.finrank ℂ g : ℂ) ≠ 0 := by
    have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hd)
  rw [h]
  ring

end QuantumInvariant.IsKillingWordValue
