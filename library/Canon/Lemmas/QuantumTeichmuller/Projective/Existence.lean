/-
Triangulations without self-folded triangle on an oriented punctured surface.
-/
import Canon.Lemmas.FareySet.OppositeOrder
import Canon.Lemmas.FareySet.OrientationDichotomy
import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.FareySet.SelfFoldedFlips
import Canon.Lemmas.FareySet.SurfaceFeed
import Canon.Lemmas.Surface.CurveGraph.Uniformization
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Teichmuller.Penner.IsotopySurface

/-!
# An oriented triangulation without self-folded triangle

A punctured surface of negative Euler characteristic has, for each of its orientations, a Farey
set whose cyclic order is counterclockwise for that orientation and an ideal triangulation on it
without self-folded triangle: a triangulation with all sides glued lifts to a Farey set, possibly
with the reversed order, and diagonal exchanges remove the self-folded triangles.

## Main results

* `FareySet.IdealTriangulation.exists_isNondegenerate`: diagonal exchanges remove the
  self-folded triangles of a triangulation all whose edges are inner.
* `Surface.IsPuncturedSurface.exists_isNondegenerate_inducesOrientation`: the existence.
-/

open scoped Manifold

namespace FareySet.IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E}

/-- If on a Farey set the edges of all triangulations are inner, one triangulation gives one
without self-folded triangle. -/
theorem exists_isNondegenerate [Fintype ι] [DecidableEq ι]
    (hin : ∀ (T : IdealTriangulation G p cusp ι) (i : ι), T.IsInnerEdge i)
    (T : IdealTriangulation G p cusp ι) :
    ∃ T' : IdealTriangulation G p cusp ι, T'.IsNondegenerate := by
  have := T.isFareyAction
  induction hN : (∑ j, T.cornerCount j j) using Nat.strong_induction_on generalizing T with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exact ⟨T, isNondegenerate_iff.2 fun i =>
        Finset.sum_eq_zero_iff.1 (hN.trans h0) i (Finset.mem_univ i)⟩
    · obtain ⟨α, T', -, hlt⟩ := exists_isFlip_sum_lt (hin T) (hN ▸ h0)
      exact ih _ (hN ▸ hlt) T' rfl

end FareySet.IdealTriangulation

namespace Surface

universe u

/-- **An oriented punctured surface has a triangulation without self-folded triangle on a Farey
set whose cyclic order induces the orientation.** -/
theorem IsPuncturedSurface.exists_isNondegenerate_inducesOrientation {S Sbar : Type u}
    [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
    {i : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface i g n) (hn : 1 ≤ n) (hgn : 2 < 2 * g + n)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E) (π : E → S)
      (cusp : C → Filter E) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (T : FareySet.IdealTriangulation G π cusp ι),
      T.IsNondegenerate ∧ FareySet.InducesOrientation o π cusp := by
  classical
  have hT := hS.isOfType
  have := hT.connectedSpace
  obtain ⟨ι, T₀, -⟩ := hT.exists_idealTriangulation_glued hn hgn
  obtain ⟨G, C, _, _, _, E, _, _, _, π, cusp, T, -, -, -⟩ :=
    FareySet.IdealTriangulation.exists_lift_of_surface T₀
  have : Finite ι := Finite.of_surjective (fun q : _ × Fin 3 => T₀.side q.1 q.2) fun e =>
    (T₀.side_surjective e).elim fun f h => h.elim fun k hk => ⟨(f, k), hk⟩
  have := Fintype.ofFinite ι
  rcases T.inducesOrientation_or_dual o with ho | ho
  · obtain ⟨T', hT'⟩ := T.exists_isNondegenerate fun U j => U.isInnerEdge_of_isOfType hT j
    exact ⟨G, C, ‹_›, ‹_›, ‹_›, E, ‹_›, ‹_›, ‹_›, π, cusp, ι, ‹_›, inferInstance, T', hT', ho⟩
  · obtain ⟨T⟩ := T.nonempty_dual
    obtain ⟨T', hT'⟩ := T.exists_isNondegenerate fun U j => U.isInnerEdge_of_isOfType hT j
    exact ⟨G, Cᵒᵈ, ‹_›, inferInstance, inferInstance, E, ‹_›, ‹_›, ‹_›, π, _, ι, ‹_›,
      inferInstance, T', hT', ho⟩

end Surface
