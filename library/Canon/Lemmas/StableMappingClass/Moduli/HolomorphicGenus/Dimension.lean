/-
The dimension of the holomorphic forms of a compact Riemann surface is the sum of the genera.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Dbar
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Genus
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Periods

/-!
# The dimension of the holomorphic forms

On a compact Riemann surface the holomorphic forms have, as a complex space, the dimension of the
sum of the genera of the components: their real dimension is the rank of the classes of maps to
the circle, which is twice that sum.

## Main results

* `StableMappingClass.Moduli.finrank_holomorphicOneForms_eq_finsum_genus`
* `StableMappingClass.Moduli.finrank_holomorphicOneForms`
-/

open Module RiemannSurface

noncomputable section

namespace StableMappingClass.Moduli

universe u

variable (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- The real dimension of the holomorphic forms is the rank of the classes of maps to the
circle. -/
theorem two_mul_finrank_holomorphicOneForms :
    2 * finrank ℂ (holomorphicOneForms X) = finrank ℤ (Bruschlinsky.H1 X) :=
  have := (finrank_H1_eq_two_mul_finsum_genus X).1
  (finrank_H1_eq_two_mul_finrank fun _ hσ h => (exists_dbar_eq_iff hσ).2 h).symm

/-- **The dimension of the holomorphic forms is the sum of the genera of the components.** -/
theorem finrank_holomorphicOneForms_eq_finsum_genus :
    finrank ℂ (holomorphicOneForms X) =
      ∑ᶠ K : ConnectedComponents X, Surface.genus {x // ConnectedComponents.mk x = K} := by
  have h := two_mul_finrank_holomorphicOneForms X
  rw [(finrank_H1_eq_two_mul_finsum_genus X).2] at h
  omega

/-- **On a connected surface the dimension of the holomorphic forms is the genus.** -/
theorem finrank_holomorphicOneForms [ConnectedSpace X] :
    finrank ℂ (holomorphicOneForms X) = Surface.genus X := by
  have h := two_mul_finrank_holomorphicOneForms X
  rw [(isOfType_genus X).finite_and_finrank_H1_of_closed.2] at h
  omega

end StableMappingClass.Moduli
