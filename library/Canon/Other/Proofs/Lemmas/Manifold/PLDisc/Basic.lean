import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Acyclic
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Real.Basic

/-!
# Triangulated discs in a real vector space

A finite set of triangles on abstract vertices, placed by a vertex map, is embedded when each
triangle is affinely independent and any two meet in the hull of their common vertices. It spans
a closed polygon when, as a surface, it is connected, has every edge in at most two triangles and
no first homology mod 2, and the edges in a single triangle are the edges of the polygon.

## Main definitions

* `Canon.PLDisc.IsEmbedded`: an embedded set of triangles.
* `Canon.PLDisc.IsSpanningDisc`: a disc spanning a polygon.
-/

namespace Canon.PLDisc

open Finset TriangleSurface

variable {α E : Type*} [DecidableEq α] [AddCommGroup E] [Module ℝ E]

/-- Triangles placed by the vertex map `x`, none degenerate, any two meeting in the hull of
their common vertices. -/
structure IsEmbedded (T : Finset (Finset α)) (x : α → E) : Prop where
  card_eq : ∀ t ∈ T, t.card = 3
  affineIndependent : ∀ t ∈ T, AffineIndependent ℝ fun v : t => x v
  convexHull_inter : ∀ s ∈ T, ∀ t ∈ T,
    convexHull ℝ (x '' (s : Set α)) ∩ convexHull ℝ (x '' (t : Set α)) ⊆
      convexHull ℝ (x '' ((s ∩ t : Finset α) : Set α))

/-- An embedded disc of triangles whose boundary edges are the edges of the closed polygon
`p 0, …, p m = p 0`. -/
structure IsSpanningDisc (T : Finset (Finset α)) (x : α → E) (m : ℕ) (p : ℕ → E) : Prop
    extends IsEmbedded T x where
  degree_le : ∀ e ∈ edges T, degree T e ≤ 2
  connected : IsConnected T
  acyclic : IsAcyclic T
  boundary_image : (fun e : Finset α => x '' (e : Set α)) '' (boundary T : Set (Finset α)) =
    (fun i => ({p i, p (i + 1)} : Set E)) '' Set.Iio m

namespace IsEmbedded

variable {T : Finset (Finset α)} {x : α → E}

/-- A vertex lies in the hull of some of the vertices of its triangle only as one of them. -/
theorem mem_of_mem_convexHull (h : IsEmbedded T x) {s u : Finset α} (hs : s ∈ T) (hu : u ⊆ s)
    {v : α} (hv : v ∈ s) (hx : x v ∈ convexHull ℝ (x '' (u : Set α))) : v ∈ u := by
  classical
  have himg : x '' (u : Set α) = (fun w : s => x w) '' {w | (w : α) ∈ u} := by
    ext y
    exact ⟨fun ⟨w, hw, e⟩ => ⟨⟨w, hu hw⟩, hw, e⟩, fun ⟨w, hw, e⟩ => ⟨w, hw, e⟩⟩
  rw [himg] at hx
  exact ((h.affineIndependent s hs).mem_affineSpan_iff ⟨v, hv⟩ {w : s | (w : α) ∈ u}).1
    (convexHull_subset_affineSpan _ hx)

/-- The vertex map of an embedded set of triangles is injective on its vertices. -/
theorem injOn (h : IsEmbedded T x) : Set.InjOn x (vertices T : Set α) := by
  intro v hv w hw e
  obtain ⟨s, hs, hvs⟩ := mem_vertices.1 (mem_coe.1 hv)
  obtain ⟨t, ht, hwt⟩ := mem_vertices.1 (mem_coe.1 hw)
  have hx : x v ∈ convexHull ℝ (x '' ((s ∩ t : Finset α) : Set α)) :=
    h.convexHull_inter s hs t ht
      ⟨subset_convexHull ℝ _ ⟨v, hvs, rfl⟩, subset_convexHull ℝ _ ⟨w, hwt, e.symm⟩⟩
  have hvt := (mem_inter.1 (h.mem_of_mem_convexHull hs inter_subset_left hvs hx)).2
  exact congrArg Subtype.val ((h.affineIndependent t ht).injective (a₁ := ⟨v, hvt⟩)
    (a₂ := ⟨w, hwt⟩) e)

end IsEmbedded

end Canon.PLDisc
