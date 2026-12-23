import Canon.Lemmas.RibbonDiagram.Sweep.TokensCup
import Canon.Lemmas.RibbonDiagram.Sweep.TokensCross
import Canon.Lemmas.RibbonDiagram.Sweep.TokensCurl
import Canon.Lemmas.RibbonDiagram.Sweep.TokensCap
import Canon.Lemmas.RibbonDiagram.Sweep.TokensCut

/-!
# The histories of the label model are the balanced ones

As long as no cap joins a region to itself, the histories of the label model are exactly the
balanced histories, once each: every region has one interval marked `true`, or one used corner
of a crossing, or is a side of the cut strand.
-/

universe u

namespace RibbonDiagramB

open SweepEvent

variable {C : Type u}

/-- An event that does not join a region to itself keeps the list of histories exact. -/
theorem Reach.exact_labelStep {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (e : SweepEvent C) (hfit : e.Fits x.1) (cuts : List ℕ)
    (hcuts : ∀ c ∈ cuts, c < r.fresh)
    (hself : (e.regionStep x r).selfMerges = r.selfMerges) {st : List LabelHist}
    (hst : r.Exact cuts st) : (e.regionStep x r).Exact cuts (e.labelStep st) := by
  cases e with
  | cross p o => exact h.exact_labelStep_cross p o hfit cuts hcuts hst
  | curl p o => exact h.exact_labelStep_curl p o hfit cuts hcuts hst
  | cup p V => exact h.exact_labelStep_cup p V hfit cuts hcuts hst
  | cap p => exact h.exact_labelStep_cap p hfit cuts hself hst

/-- Events that do not join a region to itself keep the list of histories exact. -/
theorem Reach.exact_labelRun {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (es : List (SweepEvent C)) (hfit : AllFit es x) (cuts : List ℕ)
    (hcuts : ∀ c ∈ cuts, c < r.fresh)
    (hself : (regionRun es x r).selfMerges = r.selfMerges) {st : List LabelHist}
    (hst : r.Exact cuts st) : (regionRun es x r).Exact cuts (labelRun es st) := by
  induction es generalizing x r st with
  | nil => exact hst
  | cons e es ih =>
    have h1 : r.selfMerges ≤ (e.regionStep x r).selfMerges := selfMerges_le_regionRun [e] x r
    have h2 : (e.regionStep x r).selfMerges ≤
        (regionRun es (e.draw x) (e.regionStep x r)).selfMerges :=
      selfMerges_le_regionRun es (e.draw x) (e.regionStep x r)
    have h3 : (regionRun es (e.draw x) (e.regionStep x r)).selfMerges = r.selfMerges := hself
    have h4 : r.fresh ≤ (e.regionStep x r).fresh := fresh_le_regionRun [e] x r
    exact ih (Reach.step e h hfit.1) hfit.2 (fun c hc => lt_of_lt_of_le (hcuts c hc) h4)
      (by omega) (h.exact_labelStep e hfit.1 cuts hcuts (by omega) hst)

/-- The histories of a sweep in which no cap joins a region to itself, cut at a strand, are the
balanced histories, once each. -/
theorem exact_labelRun_cut {es : List (SweepEvent C)}
    (hfit : AllFit es ([], (0, [], fun a => a, [], true)))
    (hself : (regionRun es ([], (0, [], fun a => a, [], true)) RegionState.init).selfMerges = 0)
    {t q : ℕ}
    (hq : q < (drawAll (es.take t) ([], (0, [], fun a => a, [], true))).1.length) :
    (regionRun es ([], (0, [], fun a => a, [], true)) RegionState.init).Exact
      [(regionRun (es.take t) ([], (0, [], fun a => a, [], true)) RegionState.init).row.getD q 0,
        (regionRun (es.take t) ([], (0, [], fun a => a, [], true)) RegionState.init).row.getD
          (q + 1) 0]
      (labelRun (es.drop t) (labelCut q (labelRun (es.take t) [([true], [])]))) := by
  have hfit' : AllFit (es.take t ++ es.drop t) ([], (0, [], fun a => a, [], true)) := by
    rw [List.take_append_drop]
    exact hfit
  obtain ⟨hfit1, hfit2⟩ := allFit_append.mp hfit'
  have hrun : regionRun es ([], (0, [], fun a => a, [], true)) RegionState.init =
      regionRun (es.drop t) (drawAll (es.take t) ([], (0, [], fun a => a, [], true)))
        (regionRun (es.take t) ([], (0, [], fun a => a, [], true)) RegionState.init) := by
    conv_lhs => rw [← List.take_append_drop t es]
    exact regionRun_append _ _ _ _
  have hreach := reach_drawAll Reach.init (es.take t) hfit1
  have hs1 := selfMerges_le_regionRun (es.take t)
    (([], (0, [], fun a => a, [], true)) : List (LinkStrand C) × LinkState C) RegionState.init
  have hs2 := selfMerges_le_regionRun (es.drop t)
    (drawAll (es.take t) ([], (0, [], fun a => a, [], true)))
    (regionRun (es.take t) ([], (0, [], fun a => a, [], true)) RegionState.init)
  rw [← hrun, hself] at hs2
  have hs0 : (regionRun (es.take t) (([], (0, [], fun a => a, [], true)) :
      List (LinkStrand C) × LinkState C) RegionState.init).selfMerges = 0 := by omega
  have hst1 := Reach.init.exact_labelRun (es.take t) hfit1 [] (by simp)
    (by rw [hs0]; rfl) RegionState.exact_init
  have hst2 := hreach.exact_labelCut hq hst1
  have hlen := hreach.length_row
  have hwf := hreach.wf
  rw [hrun]
  refine hreach.exact_labelRun (es.drop t) hfit2 _ ?_ (by rw [← hrun, hself, hs0]) hst2
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hwf.row_lt _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hwf.row_lt _ (List.getElem_mem _)

end RibbonDiagramB
