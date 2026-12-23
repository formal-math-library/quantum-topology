/-
The genus of a compact Riemann surface and the rank of its classes of maps to the circle.
-/
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Components
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Genus

/-!
# The genus of a compact Riemann surface

A connected compact Riemann surface is a closed orientable surface of type `(g, 0, 0)` for its
genus `g = Surface.genus X`, and the classes of maps to the circle of any compact Riemann surface
have rank twice the sum of the genera of the components.

## Main results

* `StableMappingClass.Moduli.isOfType_genus`
* `StableMappingClass.Moduli.finrank_H1_eq_two_mul_finsum_genus`
-/

open Bruschlinsky Module

noncomputable section

namespace StableMappingClass.Moduli

universe u

variable (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- A compact connected Riemann surface is a closed orientable surface of its genus. -/
theorem isOfType_genus [ConnectedSpace X] : Surface.IsOfType X (Surface.genus X) 0 0 := by
  obtain ⟨g, hg⟩ := exists_isOfType X
  rwa [PolygonModel.genus_eq_of_isOfType hg]

/-- The classes of maps to the circle of a compact Riemann surface have rank twice the sum of the
genera of the components. -/
theorem finrank_H1_eq_two_mul_finsum_genus : Module.Finite ℤ (H1 X) ∧
    finrank ℤ (H1 X) =
      2 * ∑ᶠ K : ConnectedComponents X, Surface.genus {x // ConnectedComponents.mk x = K} := by
  obtain ⟨g, hg, hfin, hr⟩ := exists_types_of_components X
  have hgen : (fun K : ConnectedComponents X =>
      Surface.genus {x // ConnectedComponents.mk x = K}) = g :=
    funext fun K => PolygonModel.genus_eq_of_isOfType (hg K)
  rw [hgen]
  exact ⟨hfin, hr⟩

end StableMappingClass.Moduli
