/-
The surface relator has no exponents.
-/
import Canon.Lemmas.GroupTheory.JohnsonTrilinear
import Canon.Lemmas.Surface.SurfaceRelator

/-!
# The exponents of the surface relator

The surface relator is a product of commutators, so its vector of exponents vanishes.

## Main results

* `StableMappingClass.expo_surfaceRelator`
-/

open Surface (surfaceRelator)
open Surface.Johnson (expo)

namespace StableMappingClass

/-- The word has exponent vector zero. -/
theorem expo_surfaceRelator (g : ℕ) : expo (surfaceRelator g) = 0 := by
  rw [Surface.Johnson.expo, surfaceRelator, map_list_prod, List.map_ofFn, List.prod_eq_one]
  · rfl
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    simp

end StableMappingClass
