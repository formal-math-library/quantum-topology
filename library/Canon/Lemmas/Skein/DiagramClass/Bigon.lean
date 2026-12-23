/-
The class of a stated diagram of the bigon.
-/
import Canon.Lemmas.Skein.BigonArcs
import Canon.Lemmas.Skein.BigonCrossingDiagram
import Canon.Lemmas.Skein.DiagramClass.Class

/-!
# Stated diagrams of the bigon

The bigon is the strip `[0, 1] × ℝ` with its two boundary edges, the left edge `{0} × ℝ` and
the right edge `{1} × ℝ`.  In the direction that the orientation induces on the boundary the
left edge runs downwards and the right edge runs upwards, so the smooth function
`(x, y) ↦ (2 x - 1) y` increases along the boundary and is injective on each edge, and any two
different points of one edge are comparable.  Hence every stated diagram of the bigon has
exactly one class in the stated skein module.

## Main results

* `Skein.Bigon.fact_finrank_model`: the model space of the strip has dimension two.
* `Skein.Bigon.boundaryPrecedes_or_of_mem_boundary`: of two different points of one edge of the
  bigon one comes before the other.
* `Skein.Bigon.existsUnique_isDiagramClass`: every stated diagram of the bigon has exactly one
  class.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.Bigon

/-- The model space of the strip `[0, 1] × ℝ` has dimension two. -/
theorem fact_finrank_model : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2) :=
  ⟨by rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]⟩

/-- Two boundary points of the strip in one connected component of the boundary lie on the same
edge. -/
theorem fst_eq_of_connectedComponentIn_eq {v w : Icc (0 : ℝ) 1 × ℝ}
    (hv : v ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (hw : w ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (h : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) v =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) w) :
    (v.1 : ℝ) = w.1 := by
  rcases (mem_boundary_strip_iff v).1 hv with h0 | h1 <;>
    rcases (mem_boundary_strip_iff w).1 hw with h0' | h1'
  · rw [h0, h0']
  · exact absurd h (connectedComponentIn_boundary_ne h0 h1')
  · exact absurd h.symm (connectedComponentIn_boundary_ne h0' h1)
  · rw [h1, h1']

/-- **The edges of the bigon are lines.**  Of two different points of one boundary edge of the
bigon one comes before the other in the direction of the boundary: on the left edge the higher
one comes first, on the right edge the lower one. -/
theorem boundaryPrecedes_or_of_mem_boundary :
    ∀ v ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      ∀ w ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ), v ≠ w →
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) v =
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) w →
      BoundaryPrecedes orientation v w ∨ BoundaryPrecedes orientation w v := by
  intro v hv w hw hne hc
  have hfst := fst_eq_of_connectedComponentIn_eq hv hw hc
  have hsnd : v.2 ≠ w.2 := fun e => hne (Prod.ext (Subtype.ext hfst) e)
  rcases (mem_boundary_strip_iff v).1 hv with h0 | h1
  · have ev : v = StripCorner.leftPt v.2 := Prod.ext (Subtype.ext h0) rfl
    have ew : w = StripCorner.leftPt w.2 := Prod.ext (Subtype.ext (hfst ▸ h0)) rfl
    rw [ev, ew]
    rcases lt_or_gt_of_ne hsnd with hlt | hgt
    · exact Or.inr (StripCorner.boundaryPrecedes_left hlt)
    · exact Or.inl (StripCorner.boundaryPrecedes_left hgt)
  · have ev : v = StripCorner.rightPt v.2 := Prod.ext (Subtype.ext h1) rfl
    have ew : w = StripCorner.rightPt w.2 := Prod.ext (Subtype.ext (hfst ▸ h1)) rfl
    rw [ev, ew]
    rcases lt_or_gt_of_ne hsnd with hlt | hgt
    · exact Or.inl (StripCorner.boundaryPrecedes_right hlt)
    · exact Or.inr (StripCorner.boundaryPrecedes_right hgt)

/-- The function `(x, y) ↦ (2 x - 1) y` of the strip is smooth. -/
theorem contMDiff_edgeHeight :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : Icc (0 : ℝ) 1 × ℝ => (2 * (p.1 : ℝ) - 1) * p.2 := by
  have h1 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ) := contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have h2 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : Icc (0 : ℝ) 1 × ℝ => p.2 := contMDiff_snd
  exact ((contMDiff_const.mul h1).sub contMDiff_const).mul h2

/-- The function `(x, y) ↦ (2 x - 1) y` increases along the boundary of the bigon, in the
direction induced by the orientation. -/
theorem edgeHeight_lt_of_boundaryPrecedes {v w : Icc (0 : ℝ) 1 × ℝ}
    (h : BoundaryPrecedes orientation v w) :
    (2 * (v.1 : ℝ) - 1) * v.2 < (2 * (w.1 : ℝ) - 1) * w.2 := by
  have hfst := fst_eq_of_boundaryPrecedes h
  have hv : (v.1 : ℝ) = 0 ∨ (v.1 : ℝ) = 1 := by
    obtain ⟨ψ, hψ, x, -, y, -, hx, -, -, e, -⟩ := h
    rw [← mem_boundary_strip_iff, ← e]
    exact (hψ.2.2.2 x).2 hx
  rcases hv with h0 | h1
  · have hlt := snd_lt_snd_of_boundaryPrecedes_left h h0
    rw [← hfst, h0]
    linarith
  · have hlt := StripCorner.snd_lt_snd_of_boundaryPrecedes_right h h1
    rw [← hfst, h1]
    linarith

variable {R : Type*} [CommRing R] {r : Rˣ}
  {D : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}

attribute [local instance] fact_finrank_model

/-- **Every stated diagram of the bigon has exactly one class** in the stated skein module. -/
theorem existsUnique_isDiagramClass (hD : D.IsInDiagramPosition) :
    ∃! x : StatedSkein orientation R r, StatedSkein.IsDiagramClass orientation R r D x :=
  StatedSkein.existsUnique_isDiagramClass contMDiff_edgeHeight
    (fun _ _ h => edgeHeight_lt_of_boundaryPrecedes h)
    (fun v hv w hw hc h => by
      have hfst := fst_eq_of_connectedComponentIn_eq hv hw hc
      refine Prod.ext (Subtype.ext hfst) ?_
      rw [← hfst] at h
      rcases (mem_boundary_strip_iff v).1 hv with h0 | h1
      · rw [h0] at h
        linarith
      · rw [h1] at h
        linarith)
    boundaryPrecedes_or_of_mem_boundary hD

end Skein.Bigon
