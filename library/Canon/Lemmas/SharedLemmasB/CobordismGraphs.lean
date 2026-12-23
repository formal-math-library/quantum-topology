/-
The two kinds of coloured ribbon graphs in a bordism agree.
-/
import Canon.Lemmas.SharedLemmasB.TwinsDecoratedCobordism

/-!
# Two kinds of ribbon graphs in a bordism

Ribbon graphs in a bordism between decorated surfaces occur twice: coloured by weight modules of
the unrolled quantum group, as `CGP.CobordismGraph`, and coloured by any category, as
`DGGPR.CobordismGraph`.  The base points and the classes of the surfaces play no role for a graph.
When they are forgotten and the framings of the marked points are reversed, the graphs are the
same, with the same drawing and the same embedding, and so is the relation of having the same
figure.

## Main definitions

* `SharedLemmasB.CobordismGraphs.equiv`: the bijection between the two kinds of graphs.

## Main statements

* `SharedLemmasB.CobordismGraphs.figure_eq_iff`: a map carries one figure onto another in the first
  sense exactly when it does in the second.
-/

open scoped Manifold
open BordismB SharedLemmasB.DecoratedCobordisms Checks.Cob QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace SharedLemmasB.CobordismGraphs

variable {r : ℕ} [NeZero r] {S S' : CGP.DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- A ribbon graph coloured by weight modules in the one sense is one in the other sense, between
the surfaces without base points and class, with the same drawing and the same embedding. -/
def equiv : CGP.CobordismGraph (S := S) (S' := S') W ≃
    DGGPR.CobordismGraph (S := colouredSurface S) (S' := colouredSurface S') W where
  toFun := coloured
  invFun T :=
    { bottom := T.bottom
      top := T.top
      diagram := T.diagram
      nhd := T.nhd
      chart := T.chart
      isOpen_nhd := T.isOpen_nhd
      support_subset_nhd := T.support_subset_nhd
      contMDiffOn_chart := T.contMDiffOn_chart
      injOn_chart := T.injOn_chart
      preservesAt_chart := T.preservesAt_chart
      bottom_end a ha := by
        obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := T.bottom_end a ha
        exact ⟨p, hp, h⟩
      marks_bottom p hp := T.marks_bottom _ ⟨p, hp, rfl⟩
      top_end a ha := by
        obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := T.top_end a ha
        exact ⟨p, hp, h⟩
      marks_top p hp := T.marks_top _ ⟨p, hp, rfl⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

variable (T : CGP.CobordismGraph (S := S) (S' := S') W)

/-- The coupons of a graph in the second sense are those in the first sense, each with all its
parametrisations. -/
theorem figure_coloured_snd : (coloured T).figure.2 = coupons T.figure.2 := by
  ext z
  refine ((coloured T).mem_figure_snd_iff z).trans ⟨?_, ?_⟩
  · rintro ⟨h, w, hw, e, hs⟩
    exact ⟨_, (T.mem_figure_snd_iff _).2 ⟨h, w, hw, rfl⟩, e, hs⟩
  · rintro ⟨_, h, e, hs⟩
    obtain ⟨hne, w, hw, rfl⟩ := (T.mem_figure_snd_iff _).1 h
    exact ⟨hne, w, hw, e, hs⟩

/-- A map carries the figure of a graph onto the figure of another one, up to the parametrisations
of the coupons, exactly when the corresponding graphs have corresponding figures. -/
theorem figure_eq_iff {R R' : CGP.DecoratedSurface r} {V : BordismB R.surface R'.surface}
    (T' : CGP.CobordismGraph (S := R) (S' := R') V) (j : W.carrier → V.carrier) :
    (coloured T).figure.map j = (coloured T').figure ↔ (T.figure.map j).IsSame T'.figure := by
  have h1 : ((coloured T).figure.map j).1 = (T.figure.map j).1 :=
    congrArg (Set.image _) (figure_coloured_fst T)
  have h2 : ((coloured T).figure.map j).2 = coupons (T.figure.map j).2 :=
    (congrArg (Set.image _) (figure_coloured_snd T)).trans (coupons_image j _).symm
  rw [Prod.ext_iff, h1, h2, figure_coloured_fst, figure_coloured_snd]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun w hw => ?_, fun w hw => ?_⟩, fun h => ?_⟩
  · obtain ⟨w', hw', e, hs⟩ := h.subset ⟨w, hw, rfl, .refl _⟩
    exact ⟨w', hw', e.symm, hs.symm⟩
  · exact h.superset ⟨w, hw, rfl, .refl _⟩
  · ext z
    constructor
    · rintro ⟨w, hw, e, hs⟩
      obtain ⟨w', hw', e', hs'⟩ := h.1 w hw
      exact ⟨w', hw', e.trans e'.symm, hs'.symm.trans hs⟩
    · rintro ⟨w, hw, e, hs⟩
      obtain ⟨w', hw', e', hs'⟩ := h.2 w hw
      exact ⟨w', hw', e.trans e', hs'.trans hs⟩

end SharedLemmasB.CobordismGraphs
