/-
Loops enclosing arcs are loops around orbits.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.CuspPuncture
import Canon.Lemmas.MarkedSurface.TaggedArc.FoldedFaceDisc
import Canon.Lemmas.MarkedSurface.TaggedArc.MonogonCusps

/-!
# Loops enclosing arcs

A loop encloses an arc and its end point exactly when its orbit is the loop around the orbit of
the arc: one way the monogon is lifted, the other way the two are the sides of a self-folded
triangle of a triangulation on the Farey set, whose disc is the monogon.

## Main results

* `MarkedSurface.isEnclosingLoop_iff`, `MarkedSurface.cutsOutOncePuncturedMonogon_iff`.
-/

open Filter Topology Set
open scoped Manifold unitInterval

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] [CompactSpace S]
  {M : Finset S} {G C E ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  (T : FareySet.IdealTriangulation G p cusp ι)

/-- The loop around the orbit of an arc encloses the arc. -/
theorem isEnclosingLoop_of_isLoopAround {l a : Arc (𝓡∂ 2) M} {q : FareySet.CuspOrbit C G}
    (h : FareySet.IsLoopAround (arcOrbit T l) (arcOrbit T a) q) :
    l.IsEnclosingLoop a (markedPoint T q) := by
  have := T.isFareyAction
  obtain ⟨b, u, g, rfl, hg, horb, ha, hl⟩ := h
  obtain ⟨hia, hsa⟩ := FareySet.ArcOrbit.isSimplePair_of_mk_eq ha.symm
  obtain ⟨hil, hsl⟩ := FareySet.ArcOrbit.isSimplePair_of_mk_eq hl.symm
  have ea : arcOrbit T a = FareySet.ArcOrbit.mk _ hia hsa := Subtype.ext ha
  have el : arcOrbit T l = FareySet.ArcOrbit.mk _ hil hsl := Subtype.ext hl
  have hc : (arcOrbit T a).Compatible (arcOrbit T l) := by
    rw [ea, el]
    exact FareySet.ArcOrbit.compatible_mk_iff.2
      ((hg.pairCompatible_loop_iff hsa.2 horb hsa).2 (Or.inl ⟨1, by simp⟩))
  obtain ⟨U, -, hU⟩ := T.exists_subset_arcs (X := {arcOrbit T a, arcOrbit T l})
    (pairwise_pair.mpr fun _ => ⟨hc, hc.symm⟩)
  have hbu : U.IsEdge s(b, u) :=
    (U.mk_mem_arcs_iff (hi := hia) (hs := hsa)).1 (ea ▸ hU (by simp))
  have hug : U.IsEdge s(u, g • u) :=
    (U.mk_mem_arcs_iff (hi := hil) (hs := hsl)).1 (el ▸ hU (by simp))
  obtain ⟨j, hj⟩ := U.isEdge_iff_exists.1 hbu
  obtain ⟨i, hi⟩ := U.isEdge_iff_exists.1 hug
  have hgj : U.label s(b, g • u) = some j := by
    rw [← hj]
    conv_lhs => rw [← hg.smul_eq, U.label_smul_mk]
  have hcor : FareySet.IdealTriangulation.IsCorner U.label b u (g • u) :=
    ⟨hg.sbtw, hbu, hug, by rw [Sym2.eq_swap, hgj]; rfl⟩
  obtain ⟨n, T₀, π, hπ, hL⟩ := exists_surface_hasFaceLifts U
  obtain ⟨e, he, hcirc, hsub, hmarks⟩ :=
    U.exists_isEmbedding_of_foldedCorner M.finite_toSet hπ hL hcor hj hgj hi
  refine ⟨?_, _, _, isRepresentative_closure_edgeSet_of_arcOrbit T U hπ hL el hi,
    isRepresentative_closure_edgeSet_of_arcOrbit T U hπ hL ea hj, e, he, hcirc, hsub, ?_⟩
  · rw [ends_eq_image_markedPoint T, ea, FareySet.ArcOrbit.ends_mk]
    exact mem_image_of_mem _ (mem_insert _ _)
  · rw [hmarks]
    rfl

/-- **A loop encloses an arc and its end point exactly when it is the loop around its orbit.** -/
theorem isEnclosingLoop_iff {l a : Arc (𝓡∂ 2) M} {b : S} :
    l.IsEnclosingLoop a b ↔
      ∃ q, markedPoint T q = b ∧ FareySet.IsLoopAround (arcOrbit T l) (arcOrbit T a) q :=
  ⟨isLoopAround_of_isEnclosingLoop T,
    fun ⟨_, hq, h⟩ => hq ▸ isEnclosingLoop_of_isLoopAround T h⟩

/-- **An arc cuts out a once-punctured monogon exactly when it is a loop around an orbit.** -/
theorem cutsOutOncePuncturedMonogon_iff {l : Arc (𝓡∂ 2) M} :
    l.CutsOutOncePuncturedMonogon ↔ ∃ o q, FareySet.IsLoopAround (arcOrbit T l) o q := by
  refine ⟨exists_isLoopAround_of_cutsOut T, fun ⟨o, q, h⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := arcOrbit_surjective T o
  obtain ⟨-, X, -, hX, -, e, he, hcirc, -, hb⟩ := isEnclosingLoop_of_isLoopAround T h
  exact ⟨X, hX, e, he, hcirc, by rw [hb, ncard_singleton]⟩

end MarkedSurface
