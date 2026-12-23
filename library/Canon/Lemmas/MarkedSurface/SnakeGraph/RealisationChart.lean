/-
The development over the triangles of a realisation.
-/
import Canon.Lemmas.Cluster.Farey.TaggedStart
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique

/-!
# The development over the triangles of a realisation

The triangles cut out by labelled arcs lift to a triangulation of a Farey set whose arcs are the
orbits of the arcs.

## Main results

* `MarkedSurface.Realisation.exists_lift_arcsAt`: the lift with the arcs at their labels.
-/

open Set FareySet FareySet.IdealTriangulation
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {κ : Type*} {A : κ → Arc (𝓡∂ 2) M}

/-- **The lift of the triangles of a realisation has the arcs at their labels.** -/
theorem Realisation.exists_lift_arcsAt (R : Realisation o A) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → {x : S // x ∉ (↑M : Set S)}) (cusp : C → Filter E)
      (L : FareySet.IdealTriangulation G p cusp (κ ⊕ Fin R.segmentCount))
      (π : C × C × C → Fin R.faceCount × Fin 3),
      IsPositiveLift o L ∧
      IsCornerMap G L.label
        (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π ∧
      HasFaceLifts p cusp L.label
        (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π ∧
      L.ArcsAt (fun i => arcOrbit L (A i)) ⟨Sum.inl, Sum.inl_injective⟩ ∧
      ∀ {j}, ¬ L.IsInnerEdge j → Sum.elim some (fun _ => none) j = (none : Option κ) := by
  let T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin R.faceCount)
      (κ ⊕ Fin R.segmentCount) := R.triangulation
  have : ConnectedSpace {x : S // x ∉ (↑M : Set S)} := connectedSpace_notMem M
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, hπ, hL⟩ :=
    FareySet.IdealTriangulation.exists_lift_of_surface T₀
  have := L.isFareyAction
  have hin : ∀ i, L.IsInnerEdge (Sum.inl i) := fun i => by
    by_contra hi
    simpa using
      (R.isBoundaryEdge_iff (Sum.inl i)).1 ((isBoundaryEdge_iff_not_isInnerEdge L hπ _).2 hi)
  have hout : ∀ b, ¬ L.IsInnerEdge (Sum.inr b) := fun b =>
    (isBoundaryEdge_iff_not_isInnerEdge L hπ _).1 ((R.isBoundaryEdge_iff _).2 rfl)
  refine ⟨G, C, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, p, cusp, L, π, ⟨R.faceCount, T₀, π, hπ, hL, R.positive⟩, hπ, hL,
    ⟨fun i t ht => ?_, fun j hj => ?_⟩, fun {j} hj => ?_⟩
  · obtain ⟨s, hs⟩ := L.exists_label_eq (Sum.inl i)
    obtain ⟨hi, hsim, horb⟩ :=
      arcOrbit_eq_mk L (R.isRepresentative i) (hasCuspPair_closure_edgeSet L hπ hL (hin i) hs)
    obtain ⟨g, hg⟩ := Quotient.exact (ht.trans (congrArg Subtype.val horb))
    rw [← hg, L.label_smul] at hs
    exact hs
  · rcases j with i | b
    · exact ⟨i, rfl⟩
    · exact absurd hj (hout b)
  · rcases j with i | b
    · exact absurd (hin i) hj
    · rfl

end MarkedSurface
