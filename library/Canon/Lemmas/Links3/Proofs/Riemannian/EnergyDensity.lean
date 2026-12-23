/-
The energy density and the Hopf density of a map of the plane.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Energy
import Canon.Published3.HarmonicMap.EnergyDensity

/-!
# Energy density and Hopf density

The proofs on the width of a Riemannian manifold write the energy density of a map of the plane as
it is done officially.  Their Hopf density is half the complex conjugate of the coefficient of the
Hopf differential.

## Main results

* `Published3.Links.EnergyDensity.meanDensity_eq`
* `Published3.Links.EnergyDensity.hopfDifferential_eq`
-/

open scoped ComplexConjugate

namespace Published3.Links.EnergyDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : E → E →L[ℝ] E →L[ℝ] ℝ)
  (u : ℂ → E) (z : ℂ)

/-- The two energy densities are equal. -/
theorem meanDensity_eq : Riemannian.Width.meanDensity G u z = HarmonicMap.energyDensity G u z :=
  rfl

/-- The coefficient of the Hopf differential is twice the complex conjugate of the Hopf density of
the proofs. -/
theorem hopfDifferential_eq :
    HarmonicMap.hopfDifferential G u z = 2 * conj (Riemannian.Width.hopfDensity G u z) := by
  apply Complex.ext <;> simp [HarmonicMap.hopfDifferential, Riemannian.Width.hopfDensity]
  ring

end Published3.Links.EnergyDensity
