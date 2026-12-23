/-
Framed trivalent tangles with new names.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.FramedGraph
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Recoloured

/-!
# Framed trivalent tangles with new names

The vertices and the closed components of a framed trivalent tangle get new names. Isotopic tangles
stay isotopic.

## Main definition and result

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `Renaming.framedGraph`: a framed trivalent tangle with new names.
* `FramedGraph.IsIsotopic.rename`: isotopic tangles with new names.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB Set
open Published3 LatticeConjectures.Skein

namespace RefinedNotions.TrivalentIsotopy

variable {ρ : Renaming} {s t : List (TangleEnd Label)} (hs : ∀ a ∈ s, a.1 = .edge)
  (ht : ∀ a ∈ t, a.1 = .edge)

namespace Renaming

include hs ht in
theorem isFramedGraph_mapColouring {Γ : RibbonGraphB} {x : Γ.Colouring Label}
    {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsFramedGraph (boundary (row s)) (boundary (row t)) x γ ν κ) :
    IsFramedGraph (boundary (row s)) (boundary (row t)) (mapColouring ρ.isStrictOnObjects x) γ ν
      κ :=
  { h with
    free_end := fun b hb => by
      obtain ⟨top, a, ha, h1, h2, h3⟩ := h.free_end b hb
      have e : a.2.2.1 = .edge := by
        cases top
        exacts [eq_edge_of_mem_pts hs ha, eq_edge_of_mem_pts ht ha]
      refine ⟨top, a, ha, (congrArg ρ.label h1).trans ?_, h2, h3⟩
      rw [e]
      rfl }

/-- A framed trivalent tangle with new names. -/
noncomputable def framedGraph (ρ : Renaming)
    (G : FramedGraph (boundary (row s)) (boundary (row t))) :
    FramedGraph (boundary (row s)) (boundary (row t)) where
  __ := G
  colouring := mapColouring ρ.isStrictOnObjects G.colouring
  isFramedGraph := isFramedGraph_mapColouring hs ht G.isFramedGraph

/-- The figure of a framed trivalent tangle with new names. -/
theorem figure_framedGraph (G : FramedGraph (boundary (row s)) (boundary (row t))) :
    (ρ.framedGraph hs ht G).figure = mapSpaceFigure ρ.functor G.figure := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  · refine Eq.trans ?_ (Set.range_comp _ _)
    exact congrArg Set.range
      (funext fun c => Prod.ext rfl (mapColouring_arrow ρ.isStrictOnObjects _ c))

end Renaming

/-- **Isotopic tangles stay isotopic when they get new names.** -/
theorem FramedGraph.IsIsotopic.rename {G G' : FramedGraph (boundary (row s)) (boundary (row t))}
    (h : G.IsIsotopic G') (ρ : Renaming) :
    (ρ.framedGraph hs ht G).IsIsotopic (ρ.framedGraph hs ht G') := by
  induction h with
  | rel G G' h =>
    refine .rel _ _ (h.imp (fun h => ?_) ?_)
    · rw [Renaming.figure_framedGraph, Renaming.figure_framedGraph, h]
    · rintro ⟨γ, ν, κ, h, hγ, hν, hκ, e, e'⟩
      exact ⟨γ, ν, κ, fun t' ht' => Renaming.isFramedGraph_mapColouring hs ht (h t' ht'), hγ, hν,
        hκ, congrArg (ρ.framedGraph hs ht) e, congrArg (ρ.framedGraph hs ht) e'⟩
  | refl _ => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h h' => exact .trans _ _ _ h h'

end RefinedNotions.TrivalentIsotopy
