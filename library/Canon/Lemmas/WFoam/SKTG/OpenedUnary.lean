import Canon.Lemmas.WFoam.SKTG.Agreement
import Canon.Lemmas.WFoam.SKTG.OpenedSwitchLoop

/-!
# The operations with one input on the diagrams with the closed components cut open

On the diagrams on one graph each switch acts by a linear map of the arrow diagrams with the
closed components cut open, and so does each operation with one input on a kind of knotted
graphs as soon as this holds for the unzips.

## Main results

* `WFoamB.SKTG.exists_openedUnary`: the maps for all operations and kinds.
-/

namespace WFoamB

open Diagram

namespace SKTG

open ArrowSpace ArrowAlgebra IsFoamOf ChordRel ChordSpace

variable {K : Type*} [Field K]

/-- The opened `α` of a chord diagram. -/
theorem openedAlphaMap_of {d : Diagram Unit} (hd : IsChordDiagram d) :
    openedAlphaMap K (ChordSpace.of K d) =
      toOpened K (ArrowSpace.mk K true (Orientation.orientSum K (openLoops (toFoam d)))) := by
  rw [show ChordSpace.of K d = ChordSpace.mk K (Finsupp.single ⟨d, hd⟩ 1) from
    congrArg (ChordSpace.mk K) (chordSum_singleton ⟨d, hd⟩), openedAlphaMap_mk, openedAlpha,
    Finsupp.linearCombination_single, one_smul]

/-- The opened `α` of a list of chord diagrams. -/
theorem openedAlphaMap_mk_chordSum {ts : List (ℤ × Diagram Unit)}
    (h : ∀ t ∈ ts, IsChordDiagram t.2) :
    openedAlphaMap K (ChordSpace.mk K (chordSum K ts)) = (ts.map fun t => (t.1 : K) •
      toOpened K (ArrowSpace.mk K true
        (Orientation.orientSum K (openLoops (toFoam t.2))))).sum := by
  induction ts with
  | nil => simp [chordSum, ArrowRel.formalSum]
  | cons t ts ih =>
    have e : chordSum K (t :: ts) = (t.1 : K) • chordSum K [(1, t.2)] + chordSum K ts := by
      unfold chordSum ArrowRel.formalSum
      ext d
      simp [Finsupp.single_apply]
    rw [e, map_add, map_add, map_smul, map_smul, ← ChordSpace.of,
      openedAlphaMap_of (h t (List.mem_cons_self ..)),
      ih fun s hs => h s (List.mem_cons_of_mem _ hs), List.map_cons, List.sum_cons]

/-- A linear map acts as the operation `i` of foams on the arrow diagrams on the foam of the
graph `g`, where this operation applies to the graph and makes no closed component. -/
def ActsOnArrows (U : Opened K →ₗ[K] Opened K) : Op₁ → Diagram Unit → Prop
  | Sum.inl (Sum.inl ε), g => (g.strandAt ε).isSome → ∀ D : Diagram Unit, D.Valid → D.WenFree →
      SameEdges (openLoops (toFoam g)) D → U (toOpened K (ArrowSpace.of K true D)) =
        toOpened K (ArrowSpace.aux K true (Sum.inl (Sum.inl (flipEnd (foamType g) ε)))
          (ArrowSpace.of K true D))
  | Sum.inl (Sum.inr _), _ => True
  | Sum.inr ε, g => ∀ (v v' : ℕ) (w : List Mark), ε = End.leg v 0 →
      g.strandFrom ε = some (ε, w, End.leg v' 0) → Unzippable v v' g →
      (SKTG.unzipWith v v' [] [] g).loops.length = g.loops.length →
      ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges (openLoops (toFoam g)) D →
        U (toOpened K (ArrowSpace.of K true D)) =
          toOpened K (ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl ε)))
            (ArrowSpace.of K true D))

/-- A linear map acts as the operation `i` on the chord, arrow and Gauss diagrams on the graph
`g`, the last with the boxes `X`. -/
def ActsAs (X : BoxValues K) (U : Opened K →ₗ[K] Opened K) (i : Op₁) (g : Diagram Unit) : Prop :=
  (∀ d, IsChordDiagram d → SameEdges g d →
    U (openedAlphaMap K (ChordSpace.of K d)) =
      openedAlphaMap K (ChordSpace.mk K (chordSum K (chordUnary i d)))) ∧
  (∀ d : Diagram Bool, d.Valid → d.WenFree → SameEdges g d → ∀ m,
    U (openedValue K X d m) = openedValue K X (properOp (gaussUnary i) d) m) ∧
  ActsOnArrows U i g

/-- A switch of a valid diagram is valid. -/
theorem valid_gaussUnary_switch (e : Edge) {d : Diagram Bool} (hd : d.Valid) :
    (gaussUnary (Sum.inl e) d).Valid := by
  refine ⟨?_, hasChords_gaussUnary _ hd.2⟩
  rcases e with ε | k
  · show (switchWith not ε d).HasSkeleton
    unfold switchWith
    split
    · exact hd.1
    · refine ((valid_setVertices _ _ ?_).2 ((Diagram.valid_switch _ _ _).2 hd)).1
      rw [length_flipAt, length_flipAt]
      unfold Diagram.switch
      split <;> rfl
  · show (SKTG.switchLoop not k d).HasSkeleton
    unfold SKTG.switchLoop
    split
    · exact hd.1
    · exact hd.1

variable [CharZero K]

/-- **The switches act** on the diagrams on a graph. -/
theorem exists_actsAs_switch (e : Edge) (W : ℕ → Series K 2) (C : Series K 1) {g : Diagram Unit}
    (hg : IsChordDiagram g) :
    ∃ U : Opened K →ₗ[K] Opened K, ActsAs (BoxValues.standard W C) U (Sum.inl e) g := by
  have hn : g.ends ≤ 2 := by rcases hg.2.2.2 with h | h <;> omega
  rcases e with ε | k
  · by_cases hε : (g.strandAt ε).isSome
    · obtain ⟨U, hD, hα, hv⟩ := exists_openedSwitch (K := K) hg.1 hn hε
      refine ⟨U, fun d hd he => ?_, fun d hd hw he m => ?_, fun _ => hD⟩
      · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1
          ((he.isSome_strandAt ε).trans hε : (d.strandAt ε).isSome = true)
        rw [openedAlphaMap_of hd, hα d hd.1 hd.2.2.1 he, openedAlphaMap_mk_chordSum fun t ht =>
          isChordDiagram_of_mem_chordUnary _ hd ht]
        simp [chordUnary, chordSwitch, hs, wordAt]
      · rw [hv W C d hd hw he m]
        unfold properOp
        rw [proper_eq hd, if_pos (valid_gaussUnary_switch (Sum.inl ε) hd)]
        rfl
    · refine ⟨LinearMap.id, fun d hd he => ?_, fun d hd hw he m => ?_, fun h => absurd h hε⟩
      · have hs : d.strandAt ε = none :=
          Option.not_isSome_iff_eq_none.1 (by rw [he.isSome_strandAt]; exact hε)
        simp [chordUnary, chordSwitch, hs, ChordSpace.of]
      · have hs : d.strandAt ε = none :=
          Option.not_isSome_iff_eq_none.1 (by rw [he.isSome_strandAt]; exact hε)
        unfold properOp
        rw [proper_eq hd, if_pos (valid_gaussUnary_switch (Sum.inl ε) hd)]
        simp [gaussUnary, SKTG.switch, switchWith, hs]
  · by_cases hk : k < g.loops.length
    · obtain ⟨U, hα, hv⟩ := exists_openedSwitchLoop (K := K) hg.1 hn hk
      refine ⟨U, fun d hd he => ?_, fun d hd hw he m => ?_, trivial⟩
      · have hk' : k < d.loops.length := he.2.2.2.2.symm ▸ hk
        rw [openedAlphaMap_of hd, hα d hd.1 hd.2.2.1 he, openedAlphaMap_mk_chordSum fun t ht =>
          isChordDiagram_of_mem_chordUnary _ hd ht]
        simp [chordUnary, chordSwitchLoop, hk', List.getD_eq_getElem?_getD]
      · rw [hv W C d hd hw he m]
        unfold properOp
        rw [proper_eq hd, if_pos (valid_gaussUnary_switch (Sum.inr k) hd)]
        rfl
    · refine ⟨LinearMap.id, fun d hd he => ?_, fun d hd hw he m => ?_, trivial⟩
      · have hs : d.loops[k]? = none :=
          List.getElem?_eq_none (by rw [he.2.2.2.2]; omega)
        simp [chordUnary, chordSwitchLoop, hs, ChordSpace.of]
      · have hs : d.loops[k]? = none :=
          List.getElem?_eq_none (by rw [he.2.2.2.2]; omega)
        unfold properOp
        rw [proper_eq hd, if_pos (valid_gaussUnary_switch (Sum.inr k) hd)]
        simp [gaussUnary, SKTG.switchLoop, hs]

/-- **The maps for all operations with one input**, given those for the unzips. -/
theorem exists_openedUnary (W : ℕ → Series K 2) (C : Series K 1)
    (hunzip : ∀ (ε : End) (g : Diagram Unit), IsChordDiagram g → g.chords = [] →
      ∃ U : Opened K →ₗ[K] Opened K, ActsAs (BoxValues.standard W C) U (Sum.inr ε) g) :
    ∃ U : Op₁ × SKTG.Kind → Opened K →ₗ[K] Opened K,
      (∀ (i : Op₁ × SKTG.Kind) (m : ℕ), ∀ x ∈ ChordSpace K i.2 m,
        openedAlphaMap K (ChordSpace.aux K i.1 x) = U i (openedAlphaMap K x)) ∧
      (∀ (i : Op₁ × SKTG.Kind) (d : Diagram Bool), IsDiagram d → skeletonOf d = i.2.1 → ∀ m,
        openedValue K (BoxValues.standard W C) (gaussUnary i.1 d) m =
          U i (openedValue K (BoxValues.standard W C) d m)) ∧
      ∀ i : Op₁ × SKTG.Kind, ∃ g : Diagram Unit, (Quot.mk _ g : Skeleton) = i.2.1 ∧
        ActsAs (BoxValues.standard W C) (U i) i.1 g := by
  have hrep : ∀ s : SKTG.Kind, ∃ g : Diagram Unit, IsChordDiagram g ∧ g.chords = [] ∧
      (Quot.mk _ g : Skeleton) = s.1 := fun s => by
    obtain ⟨g, hg, e⟩ := exists_on_kind s
    exact ⟨g.skeleton, isChordDiagram_skeleton hg, rfl, e⟩
  choose g hg hgc hgs using hrep
  have hex : ∀ i : Op₁ × SKTG.Kind, ∃ U : Opened K →ₗ[K] Opened K,
      ActsAs (BoxValues.standard W C) U i.1 (g i.2) := by
    rintro ⟨e | ε, s⟩
    · exact exists_actsAs_switch e W C (hg s)
    · exact hunzip ε _ (hg s) (hgc s)
  choose U hU using hex
  refine ⟨U, fun i m x hx => ?_, fun i d hd hs m => ?_, fun i => ⟨g i.2, hgs i.2, hU i⟩⟩
  · induction hx using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | smul c a _ ha => simp only [map_smul, ha]
    | mem z hz =>
      obtain ⟨d, ⟨hd, he⟩, -, rfl⟩ := hz
      rw [ChordSpace.aux_of K i.1 hd, (hU i).1 d hd
        (sameEdges_of_skeleton_eq ((hgs i.2).trans he.symm))]
  · have hv := hd.1
    have hw : d.WenFree :=
      (of_skeleton_isChordSkeleton hv (hs ▸ exists_on_kind i.2)).2.1
    have he : SameEdges (g i.2) d := by
      refine sameEdges_of_skeleton_eq ((hgs i.2).trans ?_)
      rw [← hs]
      unfold skeletonOf
      rw [proper_eq hv]
    have h := (hU i).2.1 d hv hw he m
    rw [properOp, proper_eq hv, if_pos (hd.gaussUnary i.1).1] at h
    exact h.symm

end SKTG

end WFoamB
