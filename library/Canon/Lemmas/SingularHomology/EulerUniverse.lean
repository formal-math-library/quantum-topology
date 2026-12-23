/-
Betti numbers and the Euler characteristic of homeomorphic spaces in different universes.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.UniverseCongr

/-!
# The Euler characteristic of homeomorphic spaces of two universes

The Betti numbers `AlgebraicTopology.bettiNumber n X` of a space `X : Type u` are cardinals of
the universe `u`, and the functoriality of singular homology compares spaces of one universe
only.  A homeomorphism between spaces of two universes still identifies their homology groups
(`AlgebraicTopology.singularHomologyCongr`), hence the natural numbers of their Betti numbers
and their Euler characteristics.

## Main results

* `AlgebraicTopology.toNat_bettiNumber_congr`: homeomorphic spaces have the same Betti numbers,
  as natural numbers.
* `AlgebraicTopology.eulerCharacteristic_congr`: homeomorphic spaces have the same Euler
  characteristic.
-/

universe u v

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- Homeomorphic spaces, of any two universes, have the same Betti numbers as natural
numbers. -/
theorem toNat_bettiNumber_congr (e : X ≃ₜ Y) (n : ℕ) :
    (bettiNumber n X).toNat = (bettiNumber n Y).toNat := by
  rw [toNat_bettiNumber n Y]
  exact toNat_bettiNumber_eq_finrank_of_linearEquiv (singularHomologyCongr ℤ e n)

/-- Homeomorphic spaces, of any two universes, have the same Euler characteristic. -/
theorem eulerCharacteristic_congr (e : X ≃ₜ Y) : eulerCharacteristic X = eulerCharacteristic Y := by
  unfold eulerCharacteristic
  simp only [toNat_bettiNumber_congr e]

end AlgebraicTopology
