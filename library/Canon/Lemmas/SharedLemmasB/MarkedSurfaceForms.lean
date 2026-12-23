/-
Marked surfaces, generalized marked surfaces and e-surfaces.
-/
import Canon.Lemmas.Manifold.BoundaryLocallyConnected
import Canon.Skein.GeneralizedMarkedSurface
import Canon.Skein.MarkedSurface
import Canon.Surface.ESurface

/-!
# The forms of a marked surface

A marked surface (`Skein.MarkedSurface`) has finitely many marked points on its boundary.  It is the
same as a pointed surface (`Skein.PointedSurface`) without marked points in the interior, and on a
compact connected surface the same as a generalized marked surface
(`Skein.GeneralizedMarkedSurface`) that is a marked surface.  An e-surface (`Surface.ESurface`) is a
marked surface that is compact and has exactly one marked point on each boundary circle; that its
marked points are finite in number follows from compactness.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.MarkedSurfaceForms

/-- An e-surface has finitely many marked points. -/
theorem finite_markedPoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (X : Surface.ESurface I S) : X.markedPoints.Finite := by
  have := X.compactSpace
  have hc : IsCompact (I.boundary S) :=
    (I.isClosed_boundary (M := S) (n := ∞) (by simp)).isCompact
  obtain ⟨t, ht, htF⟩ := hc.elim_nhdsWithin_subcover
    (fun x => connectedComponentIn (I.boundary S) x) fun x hx =>
      Manifold.connectedComponentIn_boundary_mem_nhdsWithin (mem_connectedComponentIn hx)
  have hfin : (⋃ x ∈ t, {p | p ∈ X.markedPoints ∧
      p ∈ connectedComponentIn (I.boundary S) x}).Finite := by
    refine t.finite_toSet.biUnion fun x hx => ?_
    obtain ⟨q, -, hq⟩ := X.existsUnique_markedPoint x (ht x hx)
    exact (Set.finite_singleton q).subset fun p hp => hq p hp
  refine hfin.subset fun p hp => ?_
  obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.1 (htF (X.markedPoints_subset hp))
  exact Set.mem_iUnion₂.2 ⟨x, hx, hp, hpx⟩

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- **A marked surface is a pointed surface with all its marked points on the boundary.** -/
noncomputable def markedEquivPointed : (Σ B : Set F, Skein.MarkedSurface F B) ≃
    {S : Skein.PointedSurface F // S.IsMarkedOnBoundary} where
  toFun M := ⟨⟨M.2.orientation, M.2.finite.toFinset⟩, fun p hp =>
    M.2.subset_boundary (M.2.finite.mem_toFinset.1 hp)⟩
  invFun S := ⟨S.1.marked, S.1.orientation, S.1.marked.finite_toSet, fun p hp => S.2 p hp⟩
  left_inv := by
    rintro ⟨B, o, hB, hb⟩
    have key : ∀ (B' : Set F) (h₁ : B'.Finite) (h₂ : B' ⊆ (𝓡∂ 2).boundary F), B' = B →
        (⟨B', o, h₁, h₂⟩ : Σ B : Set F, Skein.MarkedSurface F B) = ⟨B, o, hB, hb⟩ := by
      rintro _ _ _ rfl
      rfl
    exact key _ _ _ hB.coe_toFinset
  right_inv := by
    rintro ⟨⟨o, P⟩, hP⟩
    simp

/-- On a compact connected surface a pointed surface is a generalized marked surface. -/
def pointedEquivGeneralized [hc : CompactSpace F] [hF : ConnectedSpace F] :
    Skein.PointedSurface F ≃ Skein.GeneralizedMarkedSurface F where
  toFun S := ⟨S, hc, hF⟩
  invFun S := S.toPointedSurface
  left_inv _ := rfl
  right_inv _ := rfl

/-- **On a compact connected surface the two notions of a marked surface agree.** -/
noncomputable def markedEquivGeneralized [CompactSpace F] [ConnectedSpace F] :
    (Σ B : Set F, Skein.MarkedSurface F B) ≃
      {S : Skein.GeneralizedMarkedSurface F // S.IsMarkedSurface} :=
  markedEquivPointed.trans (pointedEquivGeneralized.subtypeEquiv fun _ => Iff.rfl)

/-- **An e-surface is a compact marked surface with exactly one marked point on each boundary
circle.** -/
def eSurfaceEquivMarked : Surface.ESurface (𝓡∂ 2) F ≃
    {M : Σ B : Set F, Skein.MarkedSurface F B // CompactSpace F ∧ ∀ x ∈ (𝓡∂ 2).boundary F,
      ∃! p, p ∈ M.1 ∧ p ∈ connectedComponentIn ((𝓡∂ 2).boundary F) x} where
  toFun X := ⟨⟨X.markedPoints, X.orientation, finite_markedPoints X, X.markedPoints_subset⟩,
    X.compactSpace, X.existsUnique_markedPoint⟩
  invFun M := ⟨M.1.2.orientation, finrank_euclideanSpace_fin, inferInstance, M.2.1, M.1.1,
    M.1.2.subset_boundary, M.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SharedLemmasB.MarkedSurfaceForms
