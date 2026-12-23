/-
Least polyhedral copies of the surfaces of a level.
-/
import Canon.Bridge.Proofs.Manifold3.CuspComplexity
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerInputs

/-!
# Least polyhedral copies

A smooth witness surface in the component of a level datum has copies in the polyhedron: polyhedral
bands across the earlier rims, the frontier of the cusp part and the sides, carried to it by
homeomorphisms of the component. A copy is weighed
by its rim circles outside the cusp part and then by its points on the frontier of the cusp part
and on the sides. A surface is measured by its complexity and then by the least weight of its
copies, so a least copy of a least surface is least among its images under homeomorphisms of the
polyhedron.

## Main definitions

* `Manifold3.Hyperbolisation.cutWeight`
* `Manifold3.Hyperbolisation.IsCopy`
* `Manifold3.Hyperbolisation.copyComplexity`
* `Manifold3.Hyperbolisation.surfaceMeasure`

## Main results

* `Manifold3.Hyperbolisation.exists_isCopy`
* `Manifold3.Hyperbolisation.IsCopy.cutWeight_le_piecewiseAffine`
* `Manifold3.Hyperbolisation.exists_leastCopy`
* `Manifold3.Hyperbolisation.cutWeight_le_of_minimal_disc`
* `Manifold3.Hyperbolisation.cutWeight_le_of_minimal_surface`
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex
open NormalSurfaces NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The rim circles of a surface of a level outside the cusp part and, last, its points on the
frontier of the cusp part and on the sides. -/
def cutWeight (A C L S : Set E) : ℕ ×ₗ ℕ :=
  toLex (rimsOutside (Subtype.val ⁻¹' C : Set A) (Subtype.val ⁻¹' S),
    ((C ∩ outerBoundary A C ∪ L) ∩ S).ncard)

/-- A transverse band has finitely many points on the frontier of the cusp part and on the sides. -/
theorem IsTowerLevel.finite_crossings {A C L P S H : Set E} (h : IsTowerLevel A C L P)
    (ht : IsTransverseBand S H P) : ((C ∩ outerBoundary A C ∪ L) ∩ S).Finite :=
  ht.1.subset (inter_subset_inter_left _ (union_subset h.frontier_subset h.sides_subset_graph))

/-- The frontier of the cusp part of a level is a compact polyhedron. -/
theorem IsTowerLevel.isCompactPolyhedron_frontier [FiniteDimensional ℝ E] {A C L P : Set E}
    (h : IsTowerLevel A C L P) : IsCompactPolyhedron (C ∩ outerBoundary A C) :=
  Canon.CommonTriangulation.isCompactPolyhedron_inter h.cusp
    (Canon.CommonTriangulation.isCompactPolyhedron_closure_diff
    (Canon.CommonTriangulation.isCompactPolyhedron_boundary h.isCompactPolyhedron h.isManifold)
    h.cusp h.cusp_subset)

variable {Inv : LevelProperty} {X : Type} [TopologicalSpace X]

/-- A polyhedral band in the polyhedron of a datum, across the earlier rims, the frontier of the
cusp part and the sides, to which a homeomorphism of the component carries a surface. -/
structure IsCopy (d : LevelDatum Inv X) (T : Set X) (S H : Set d.E) : Prop where
  band : IsPolyhedralBand d.carrier S H
  transverse : IsTransverseBand S H d.graph
  transverse_frontier : IsTransverseBand S H (d.cusp ∩ outerBoundary d.carrier d.cusp)
  transverse_sides : IsTransverseBand S H d.sides
  exists_homeomorph : ∃ g : connectedComponent d.point ≃ₜ d.carrier,
    g '' (Subtype.val ⁻¹' T) = Subtype.val ⁻¹' S

/-- An image of a copy by a homeomorphism of the polyhedron is a copy if it is a transverse band. -/
theorem IsCopy.of_homeomorph {d : LevelDatum Inv X} {T : Set X} {S H S' H' : Set d.E}
    (h : IsCopy d T S H) (hb : IsPolyhedralBand d.carrier S' H')
    (ht : IsTransverseBand S' H' d.graph)
    (hQ : IsTransverseBand S' H' (d.cusp ∩ outerBoundary d.carrier d.cusp))
    (hL : IsTransverseBand S' H' d.sides) (e : d.carrier ≃ₜ d.carrier)
    (he : e '' (Subtype.val ⁻¹' S) = Subtype.val ⁻¹' S') : IsCopy d T S' H' := by
  obtain ⟨g, hg⟩ := h.exists_homeomorph
  exact ⟨hb, ht, hQ, hL, g.trans e, (image_comp e g _).trans (by rw [hg, he])⟩

/-- The least weight of the copies of a surface, and `⊤` if it has none. -/
def copyComplexity (d : LevelDatum Inv X) (T : Set X) : WithTop (ℕ ×ₗ ℕ) :=
  wellFounded_lt.min (insert ⊤ ((fun p : Set d.E × Set d.E =>
    (cutWeight d.carrier d.cusp d.sides p.1 : WithTop (ℕ ×ₗ ℕ))) '' {p | IsCopy d T p.1 p.2}))
    (insert_nonempty _ _)

/-- The complexity of a surface, refined by the least weight of its copies. -/
def surfaceMeasure (d : LevelDatum Inv X) (T : Set X) : (ℕ ×ₗ ℕ) ×ₗ WithTop (ℕ ×ₗ ℕ) :=
  toLex (surfaceComplexity T, copyComplexity d T)

/-- The least weight is at most that of each copy. -/
theorem copyComplexity_le {d : LevelDatum Inv X} {T : Set X} {S H : Set d.E}
    (h : IsCopy d T S H) :
    copyComplexity d T ≤ (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)) :=
  not_lt.1 (wellFounded_lt.not_lt_min (insert ⊤ ((fun p : Set d.E × Set d.E =>
      (cutWeight d.carrier d.cusp d.sides p.1 : WithTop (ℕ ×ₗ ℕ))) '' {p | IsCopy d T p.1 p.2}))
    (mem_insert_of_mem _ ⟨(S, H), h, rfl⟩))

/-- A surface with a copy has a copy of least weight. -/
theorem IsCopy.exists_least {d : LevelDatum Inv X} {T : Set X} {S H : Set d.E}
    (h : IsCopy d T S H) : ∃ S' H' : Set d.E, IsCopy d T S' H' ∧
      copyComplexity d T = (cutWeight d.carrier d.cusp d.sides S' : WithTop (ℕ ×ₗ ℕ)) := by
  rcases wellFounded_lt.min_mem (insert ⊤ ((fun p : Set d.E × Set d.E =>
      (cutWeight d.carrier d.cusp d.sides p.1 : WithTop (ℕ ×ₗ ℕ))) '' {p | IsCopy d T p.1 p.2}))
    (insert_nonempty _ _) with h' | ⟨p, hp, hp'⟩
  · exact absurd ((copyComplexity_le h).trans_lt (WithTop.coe_lt_top _)) (h'.ge.not_gt)
  · exact ⟨p.1, p.2, hp, hp'.symm⟩

/-- The images of a least copy are no lighter. -/
theorem IsCopy.cutWeight_le_image {d : LevelDatum Inv X} {T : Set X} {S H S' H' : Set d.E}
    (h : IsCopy d T S H)
    (hmin : copyComplexity d T = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)))
    (hb : IsPolyhedralBand d.carrier S' H') (ht : IsTransverseBand S' H' d.graph)
    (hQ : IsTransverseBand S' H' (d.cusp ∩ outerBoundary d.carrier d.cusp))
    (hL : IsTransverseBand S' H' d.sides) (e : d.carrier ≃ₜ d.carrier)
    (he : e '' (Subtype.val ⁻¹' S) = Subtype.val ⁻¹' S') :
    cutWeight d.carrier d.cusp d.sides S ≤ cutWeight d.carrier d.cusp d.sides S' :=
  WithTop.coe_le_coe.1 (hmin.symm.trans_le (copyComplexity_le (h.of_homeomorph hb ht hQ hL e he)))

/-- Piecewise-affine images of a least copy are no lighter. -/
theorem IsCopy.cutWeight_le_piecewiseAffine {d : LevelDatum Inv X} {T : Set X} {S H : Set d.E}
    (h : IsCopy d T S H)
    (hmin : copyComplexity d T = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)))
    {f : d.E → d.E} (hf : Canon.IsPiecewiseAffineBijOn f d.carrier d.carrier)
    (ht : IsTransverseBand (f '' S) (f '' H) d.graph)
    (hQ : IsTransverseBand (f '' S) (f '' H) (d.cusp ∩ outerBoundary d.carrier d.cusp))
    (hL : IsTransverseBand (f '' S) (f '' H) d.sides) :
    cutWeight d.carrier d.cusp d.sides S ≤ cutWeight d.carrier d.cusp d.sides (f '' S) := by
  obtain ⟨hb, e, -, he⟩ := h.band.image d.level.isCompactPolyhedron hf d.level.isManifold
  exact h.cutWeight_le_image hmin hb ht hQ hL e he

variable [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [CompactSpace X]

/-- **Copies exist.** A connected witness surface with a frame has a copy in the polyhedron of each
datum on its component. -/
theorem exists_isCopy (hor : Canon.IsOrientableManifold 3 X) {S₀ : Set X} (hS₀ : IsCompact S₀)
    (D : Canon.CutFrame S₀) (hw : IsTopologicalHaken.IsWitness S₀) (hc : IsConnected S₀)
    (d : LevelDatum Inv X) (hsub : S₀ ⊆ connectedComponent d.point) :
    ∃ S H : Set d.E, IsCopy d S₀ S H := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) X
  obtain ⟨S, H, hb, ht, hQ, hL, g, hg, -⟩ := exists_polyhedralBand hor hS₀ D hw hc
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ isConnected_connectedComponent hsub
    d.level.isCompactPolyhedron d.model d.level.graph
    (d.level.graph_subset.trans (setBoundary_subset _)) d.level.isCompactPolyhedron_frontier
    d.level.frontier_subset d.level.sides d.level.sides_subset_graph isCompact_empty
    (empty_subset _) (empty_subset _) (Y := ∅)
    isOpen_empty (fun _ h => absurd h (notMem_empty _))
  exact ⟨S, H, hb, ht, hQ, hL, g, hg⟩

/-- **A least copy.** A connected witness surface with a frame has a copy of least weight, no
heavier than its transverse images under homeomorphisms of the polyhedron. -/
theorem exists_leastCopy (hor : Canon.IsOrientableManifold 3 X) {S₀ : Set X} (hS₀ : IsCompact S₀)
    (D : Canon.CutFrame S₀) (hw : IsTopologicalHaken.IsWitness S₀) (hc : IsConnected S₀)
    (d : LevelDatum Inv X) (hsub : S₀ ⊆ connectedComponent d.point) :
    ∃ S H : Set d.E, IsCopy d S₀ S H ∧
      copyComplexity d S₀ = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)) ∧
      ∀ (S' H' : Set d.E) (e : d.carrier ≃ₜ d.carrier), IsPolyhedralBand d.carrier S' H' →
        IsTransverseBand S' H' d.graph →
        IsTransverseBand S' H' (d.cusp ∩ outerBoundary d.carrier d.cusp) →
        IsTransverseBand S' H' d.sides →
        e '' (Subtype.val ⁻¹' S) = Subtype.val ⁻¹' S' →
        cutWeight d.carrier d.cusp d.sides S ≤ cutWeight d.carrier d.cusp d.sides S' := by
  obtain ⟨S, H, h⟩ := exists_isCopy hor hS₀ D hw hc d hsub
  obtain ⟨S', H', h', hmin⟩ := h.exists_least
  exact ⟨S', H', h', hmin, fun S'' H'' e hb ht hQ hL he =>
    h'.cutWeight_le_image hmin hb ht hQ hL e he⟩

omit [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X]

/-- A least copy of a disc that is least for the weight of copies is no heavier than the copies of
the discs that it is compared with. -/
theorem cutWeight_le_of_minimal_disc {d : LevelDatum Inv X} {S₀ T : Set X} {S S' H' : Set d.E}
    (hmin : copyComplexity d S₀ = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)))
    (hle : copyComplexity d S₀ ≤ copyComplexity d T) (h' : IsCopy d T S' H') :
    cutWeight d.carrier d.cusp d.sides S ≤ cutWeight d.carrier d.cusp d.sides S' :=
  WithTop.coe_le_coe.1 (hmin.symm.trans_le (hle.trans (copyComplexity_le h')))

/-- A surface that is least for the measure is least for the complexity. -/
theorem surfaceComplexity_le_of_surfaceMeasure_le {d : LevelDatum Inv X} {S₀ T : Set X}
    (hle : surfaceMeasure d S₀ ≤ surfaceMeasure d T) :
    surfaceComplexity S₀ ≤ surfaceComplexity T := by
  rcases Prod.Lex.le_iff.1 hle with h | ⟨h, -⟩
  exacts [le_of_lt h, h.le]

/-- A least copy of a surface that is least for the measure is no heavier than the copies of the
surfaces of no larger complexity that it is compared with. -/
theorem cutWeight_le_of_minimal_surface {d : LevelDatum Inv X} {S₀ T : Set X}
    {S S' H' : Set d.E}
    (hmin : copyComplexity d S₀ = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)))
    (hle : surfaceMeasure d S₀ ≤ surfaceMeasure d T)
    (hχ : surfaceComplexity T ≤ surfaceComplexity S₀) (h' : IsCopy d T S' H') :
    cutWeight d.carrier d.cusp d.sides S ≤ cutWeight d.carrier d.cusp d.sides S' := by
  rcases Prod.Lex.le_iff.1 hle with h | ⟨-, h⟩
  · exact absurd hχ (not_le.2 h)
  · exact cutWeight_le_of_minimal_disc hmin h h'

end Manifold3.Hyperbolisation

end
