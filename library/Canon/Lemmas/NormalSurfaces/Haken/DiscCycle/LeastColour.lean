/-
Colours of the vertices of least developing coordinates.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Regluing
import Canon.Lemmas.NormalSurfaces.Haken.LeastCoordinates

/-!
# The vertex colours of least developing coordinates

The parities of least developing coordinates are differences of colours of the vertices.  Modulo
two these colours differ along every edge by the number of its points.

## Main results

* `NormalSurfaces.Haken.IsLeastDeveloping.exists_isVertexColour`: the colours.

This file contains auxiliary lemmas only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

/-- **Least developing coordinates have colours of the vertices.** -/
theorem IsLeastDeveloping.exists_isVertexColour {n : ℕ} {G : Type} [Group G]
    {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G} {x : Fin n × Fin 10 → ℕ}
    (hx : IsLeastDeveloping g κ x) : ∃ u, IsVertexColour g x u := by
  obtain ⟨u, hglue, hdiff⟩ := hx.exact_edgeParity
  refine ⟨u, hglue, fun ⟨(t, i, j), hij⟩ => ?_⟩
  have h := hdiff t i j
  rw [edgeParity, dif_neg hij, CharTwo.sub_eq_add, add_comm] at h
  exact h.symm

end NormalSurfaces.Haken
