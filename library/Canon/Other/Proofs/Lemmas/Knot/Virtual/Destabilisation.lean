import Canon.Other.Proofs.Lemmas.Knot.Virtual.Cellular
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CutDestabilisation
import Canon.Other.Proofs.Lemmas.Knot.Virtual.DestabilisationEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CapRegion

/-!
# A link that is not cellular destabilises

If some region off the projection of a link in a thickened surface is no disc, it holds a circle
whose regions all reach the projection, and cutting along it destabilises the pair. Each
destabilisation raises the Euler characteristic of the surface by two, and as every component of
the surface lies under part of the link, this can happen only finitely often.

## Main results

* `Canon.LinkInThickenedSurface.exists_isDestabilisation_of_not_isCellular`;
* `Canon.LinkInThickenedSurface.descent`, which `IsDestabilisation.descent_lt` lowers and
  `IsIsomorphic.descent_eq` keeps.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.LinkInThickenedSurface

/-- Every component of the surface meets the projection. -/
theorem connectedComponent_inter_shadowImage_nonempty (L : LinkInThickenedSurface)
    (x : L.surface.carrier) : (connectedComponent x ∩ L.link.shadowImage).Nonempty :=
  have ⟨i, t, h⟩ := L.meets_component x
  ⟨_, h, mem_iUnion.2 ⟨i, t, rfl⟩⟩

/-- A pair whose link is not cellular destabilises, all its Gauss diagrams kept. -/
theorem exists_isDestabilisation_forall (L : LinkInThickenedSurface) (h : ¬ L.link.IsCellular) :
    ∃ L', L.IsDestabilisation L' ∧
      ∀ G : GaussDiagram, G.IsGaussDiagramOf L.link → G.IsGaussDiagramOf L'.link := by
  simp only [SurfaceLink.IsCellular, not_forall] at h
  obtain ⟨x, hx, hno⟩ := h
  rcases plane_or_curve_of_region L.link.isCompact_shadowImage.isClosed
    L.connectedComponent_inter_shadowImage_nonempty hx with hplane | ⟨γ, hγ, hreach⟩
  · exact absurd hplane hno
  exact L.exists_isDestabilisation_of_disjoint γ hγ fun z hz => by
    obtain ⟨_, hw, hwZ⟩ := hreach z hz
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hwZ
    exact ⟨i, t, hw⟩

/-- A pair whose link is not cellular destabilises with its Gauss diagram kept. -/
theorem exists_isDestabilisation_of_not_isCellular (L : LinkInThickenedSurface) (G : GaussDiagram)
    (hG : G.IsGaussDiagramOf L.link) (h : ¬ L.link.IsCellular) :
    ∃ L', L.IsDestabilisation L' ∧ G.IsGaussDiagramOf L'.link :=
  (L.exists_isDestabilisation_forall h).imp fun _ hL' => ⟨hL'.1, hL'.2 G hG⟩

/-- The surface has no more components than the link. -/
theorem card_connectedComponents_le (L : LinkInThickenedSurface) :
    Nat.card (ConnectedComponents L.surface.carrier) ≤ L.link.numComponents := by
  have hsurj : Surjective fun i => ConnectedComponents.mk (L.link.shadow i 0) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, t, h⟩ := L.meets_component x
    refine ⟨i, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    exact (isPreconnected_range
      (continuous_fst.comp (L.link.isFamily.smooth i).continuous)).subset_connectedComponent
      ⟨t, rfl⟩ ⟨0, rfl⟩ |> (connectedComponent_eq h).symm.subset
  simpa using Nat.card_le_card_of_surjective _ hsurj

/-- The Euler characteristic of the surface. -/
def eulerChar (L : LinkInThickenedSurface) : ℤ :=
  L.surface.exists_hasEulerChar.choose

/-- The chosen number is the Euler characteristic. -/
theorem hasEulerChar_eulerChar (L : LinkInThickenedSurface) :
    HasEulerChar L.surface.carrier L.eulerChar :=
  L.surface.exists_hasEulerChar.choose_spec.1

/-- The Euler characteristic is at most twice the number of components of the link. -/
theorem eulerChar_le (L : LinkInThickenedSurface) : L.eulerChar ≤ 2 * L.link.numComponents := by
  have h1 := L.surface.exists_hasEulerChar.choose_spec.2
  have h2 := L.card_connectedComponents_le
  unfold eulerChar
  omega

/-- The number which each destabilisation lowers: twice the number of components of the link less
the Euler characteristic of the surface. -/
def descent (L : LinkInThickenedSurface) : ℕ :=
  (2 * (L.link.numComponents : ℤ) - L.eulerChar).toNat

/-- Isomorphic pairs have the same descent. -/
theorem IsIsomorphic.descent_eq {L L' : LinkInThickenedSurface} (h : L.IsIsomorphic L') :
    L'.descent = L.descent := by
  obtain ⟨f, M, -, ⟨e, -, -⟩, ⟨e', -, -⟩⟩ := h
  have hn : L.link.numComponents = L'.link.numComponents := by
    simpa using Fintype.card_congr (e.trans e')
  rw [descent, descent, hn, L'.hasEulerChar_eulerChar.unique
    (L.hasEulerChar_eulerChar.of_homeomorph f.toHomeomorph)]

/-- A destabilisation lowers the descent. -/
theorem IsDestabilisation.descent_lt {L L' : LinkInThickenedSurface}
    (h : L.IsDestabilisation L') : L'.descent < L.descent := by
  have hχ := L'.hasEulerChar_eulerChar.unique (h.hasEulerChar_add_two L.hasEulerChar_eulerChar)
  obtain ⟨C, p, q, f, g, -, -, -, -, -, -, -, -, -, e, -, -⟩ := h
  have hn : L.link.numComponents = L'.link.numComponents := by
    simpa using Fintype.card_congr e
  have := L'.eulerChar_le
  simp only [descent]
  omega

end Canon.LinkInThickenedSurface

end
