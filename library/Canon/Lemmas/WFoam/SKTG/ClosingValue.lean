import Canon.Lemmas.WFoam.SKTG.ClosingDesc
import Canon.Lemmas.WFoam.SKTG.OpenedDesc
import Canon.Lemmas.WFoam.Eval.Wiring

/-!
# Joining ends and the values and sums over directions

A closing step that renames and joins tangle ends only commutes with the frame of the boxes of a
diagram and with directing its chords. So a linear map that is the closing step on the arrow
diagrams on one skeleton sends the values and the sums over directions of the diagrams on it to
those of the closed diagrams.

## Main definitions

* `WFoamB.Diagram.MovesTangles`: a renaming of the tangle ends only.

## Main results

* `WFoamB.ArrowSpace.map_orientSum_closing`, `WFoamB.ArrowSpace.map_value_closing`.
-/

namespace WFoamB

open Diagram ArrowFlow SKTG ChordRel

namespace Diagram

variable {σ : Type} {n : ℕ}

/-- A renaming of the ends that sends tangle ends to tangle ends and keeps the others. -/
def MovesTangles (f : End → End) : Prop :=
  (∀ i, ∃ j, f (End.tangle i) = End.tangle j) ∧ ∀ e, (∀ i, e ≠ End.tangle i) → f e = e

/-- Renaming tangle ends by numbers. -/
theorem movesTangles_map (g : ℕ → ℕ) : MovesTangles (End.map g id id) :=
  ⟨fun i => ⟨g i, rfl⟩, fun e he => by
    rcases e with i | ⟨v, l⟩ | c
    · exact absurd rfl (he i)
    · rfl
    · rfl⟩

/-- Only an end that is not a tangle end gets the name of such an end. -/
theorem MovesTangles.eq_of_apply {f : End → End} (hf : MovesTangles f) {x e : End}
    (he : ∀ i, e ≠ End.tangle i) (h : f x = e) : x = e := by
  by_cases hx : ∃ i, x = End.tangle i
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, hj⟩ := hf.1 i
    exact absurd (h.symm.trans hj) (he j)
  · rw [← h, hf.2 x fun i h' => hx ⟨i, h'⟩]

/-- The directions at the other ends stay. -/
theorem MovesTangles.isOut_mapEnds {f : End → End} (hf : MovesTangles f) (d : Diagram σ) {e : End}
    (he : ∀ i, e ≠ End.tangle i) : (d.mapEnds f).isOut e = d.isOut e := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, stops_mapEnds, List.mem_map]
  exact ⟨fun ⟨x, hx, hxe⟩ => hf.eq_of_apply he hxe ▸ hx, fun h => ⟨e, h, hf.2 e he⟩⟩

end Diagram

namespace ChordRel.Closing

variable {σ : Type} {P : Closing} {n : ℕ}

/-- Closing commutes with the frame of a labelling without slots at the tangle ends. -/
theorem finish_frameWith {ψ : WFoamB.Site → List (Fin n)}
    (ht : ∀ i, ψ (Sum.inr (End.tangle i)) = [])
    (hren : MovesTangles P.ren) (hfus : ∀ e ∈ P.fused, ∃ i, e = End.tangle i) {μ : End → End}
    (hμ : MovesTangles μ) (d : Diagram σ) :
    P.finish ((d.frameWith ψ).mapEnds μ) = (P.finish (d.mapEnds μ)).frameWith ψ := by
  rw [frameWith_eq_wordEnds, frameWith_eq_wordEnds]
  set h := fun ε => siteWord ψ (Sum.inr ε) with hh
  set φ := fun w : List Mark => (w.map Sum.inl).flatMap (siteWord ψ)
  have htan : ∀ i, h (End.tangle i) = [] := fun i => by simp [hh, siteWord, ht i]
  have key : ∀ {f : End → End}, MovesTangles f → ∀ e, h (f e) = h e := fun {f} hf e => by
    by_cases he : ∃ i, e = End.tangle i
    · obtain ⟨i, rfl⟩ := he
      obtain ⟨j, hj⟩ := hf.1 i
      rw [hj, htan, htan]
    · rw [hf.2 e fun i h' => he ⟨i, h'⟩]
  rw [mapEnds_wordEnds _ _ _ μ (key hμ)]
  set C := d.mapEnds μ
  have e : P.fused.foldr Diagram.fuse (C.wordEnds h φ (List.replicate n ())) =
      (P.fused.foldr Diagram.fuse C).wordEnds h φ (List.replicate n ()) := by
    revert hfus
    generalize P.fused = εs
    intro hfus
    induction εs with
    | nil => rfl
    | cons ε εs ih =>
      obtain ⟨i, rfl⟩ := hfus ε List.mem_cons_self
      rw [List.foldr_cons, List.foldr_cons, ih fun a ha => hfus a (List.mem_cons_of_mem _ ha),
        fuse_wordEnds _ _ _ (fun u v => by simp [φ, List.flatMap_append]) (htan i)]
  unfold finish
  rw [e, mapEnds_wordEnds _ _ _ P.ren (key hren)]
  rfl

end ChordRel.Closing

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] {G : Diagram Unit} {μ : End → End} {P : Closing}
  {Φ : Raw K true →ₗ[K] Raw K true}
  (hΦ : ∀ d : Diagram Unit, d.Valid → SameEdges G d →
    Φ (of K true d) = of K true (P.finish (d.mapEnds μ)) ∧ (P.finish (d.mapEnds μ)).Valid)

include hΦ

/-- **A closing step on the sum over the directions of the chords.** -/
theorem map_orientSum_closing {d : Diagram Unit} (hd : d.Valid) (h : SameEdges G d) :
    Φ (mk K true (Orientation.orientSum K d)) =
      mk K true (Orientation.orientSum K (P.finish (d.mapEnds μ))) := by
  rw [Orientation.mk_orientSum, Orientation.mk_orientSum, map_sum,
    show (P.finish (d.mapEnds μ)).chords = d.chords from Closing.chords_finish P _]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [(hΦ _ (Orientation.valid_flip hd T) (h.trans (sameEdges_mapMarks _ d))).1,
    ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks, ← bindMarks_mapEnds,
    Closing.finish_bindMarks]

/-- A closing step on a series inserted in a frame. -/
theorem map_fillSeries_closing {n : ℕ} {F : Diagram Unit} (hF : F.IsFrame n)
    (hFG : SameEdges G F) (X : Series K n) (m : ℕ) :
    Φ (fillSeries K true F X m) = fillSeries K true (P.finish (F.mapEnds μ)) X m := by
  have hfill : ∀ D : StrandDiagram n,
      (P.finish (F.mapEnds μ)).IsFrame n ∧
        Φ (of K true (D.fillIn F)) = of K true (D.fillIn (P.finish (F.mapEnds μ))) := fun D => by
    have he : P.finish ((D.fillIn F).mapEnds μ) = D.fillIn (P.finish (F.mapEnds μ)) := by
      unfold StrandDiagram.fillIn
      rw [mapEnds_reword, Closing.finish_reword P fun u v => by simp [List.flatMap_append]]
    obtain ⟨h1, h2⟩ := hΦ _ (StrandDiagram.valid_fillIn hF D)
      (hFG.trans ⟨rfl, rfl, rfl, List.Perm.of_eq (by
        simp [StrandDiagram.fillIn, Diagram.reword, Function.comp_def]), by
        simp [StrandDiagram.fillIn, Diagram.reword]⟩)
    rw [he] at h1 h2
    refine ⟨⟨?_, ?_, ?_⟩, h1⟩
    · have := h2.1
      unfold HasSkeleton at this ⊢
      simpa [StrandDiagram.fillIn, Diagram.reword, strandEnds, skeletonEnds,
        List.flatMap_map] using this
    · rw [Closing.chords_finish]
      exact hF.2.1
    · exact ((P.marks_finish_perm _).trans
        (List.Perm.of_eq (marks_mapEnds' μ F))).filter _ |>.trans hF.2.2
  have hc := GradedCompletion.component_mem (𝒜 := ArrowAlgebra.degreePart K n) m X
  rw [fillSeries, fillSeries]
  generalize GradedCompletion.component (ArrowAlgebra.degreePart K n) m X = y at hc
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul c a _ ha => simp only [map_smul, ha]
  | mem a ha =>
    obtain ⟨D, -, rfl⟩ := ha
    rw [fill_of K true hF, fill_of K true (hfill D).1]
    exact (hfill D).2

/-- **A closing step on a value.** -/
theorem map_value_closing (hμ : MovesTangles μ) (hren : MovesTangles P.ren)
    (hfus : ∀ e ∈ P.fused, ∃ i, e = End.tangle i) (hP : P.Ready (G.mapEnds μ))
    (hv : P.vertices = G.vertices) (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid)
    (h : SameEdges G d) :
    (P.finish (d.mapEnds μ)).Valid ∧
      ∀ m, Φ (value K true X d m) = value K true X (P.finish (d.mapEnds μ)) m := by
  classical
  set C := P.finish (d.mapEnds μ) with hC
  set e := Fintype.equivFin (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps))
  set ψ := fun x : Site => (d.slotAt x).map e with hψ
  have hlab := hd.isLabelling_slotAt.map e
  have hF := hlab.isFrame
  have ht : ∀ i, ψ (Sum.inr (End.tangle i)) = [] := fun i => rfl
  have hFG : SameEdges G (d.frameWith ψ) := h.trans
    ⟨rfl, rfl, rfl, List.Perm.of_eq (by simp [frameWith, Function.comp_def]), by simp [frameWith]⟩
  have hfin := Closing.finish_frameWith ht hren hfus hμ d
  have hsk : C.HasSkeleton := by
    set D := (StrandDiagram.empty (Fintype.card (BoxSlot
      (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)))).fillIn (d.frameWith ψ)
    have hs : SameEdges (d.frameWith ψ) D := ⟨rfl, rfl, rfl, List.Perm.of_eq (by
      simp [D, StrandDiagram.fillIn, Diagram.reword, Function.comp_def]), by
        simp [D, StrandDiagram.fillIn, Diagram.reword]⟩
    have h2 := ((hΦ D (StrandDiagram.valid_fillIn hF _) (hFG.trans hs)).2).1
    have he : P.finish (D.mapEnds μ) =
        (StrandDiagram.empty (Fintype.card (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length)
          (Fin d.caps)))).fillIn (C.frameWith ψ) := by
      simp only [D, StrandDiagram.fillIn]
      rw [mapEnds_reword, Closing.finish_reword P (fun u v => by simp [List.flatMap_append]),
        hfin]
    rw [he] at h2
    have e2 : ((StrandDiagram.empty (Fintype.card (BoxSlot (Fin d.chords.length ⊕
        Fin d.vertices.length) (Fin d.caps)))).fillIn (C.frameWith ψ)).strandEnds =
          C.strandEnds := by
      simp [StrandDiagram.fillIn, Diagram.reword, frameWith, strandEnds, List.flatMap_map]
    show C.strandEnds.Perm _
    rw [← e2]
    exact h2
  have hCv : C.Valid := ⟨hsk, ((P.marks_finish_perm _).filter _).trans (by
    rw [marks_mapEnds', Closing.chords_finish]
    exact hd.2)⟩
  refine ⟨hCv, fun m => ?_⟩
  have hc : C.chords = d.chords := Closing.chords_finish P _
  have hvs : C.vertices = d.vertices := hv.trans h.2.1.symm
  have hk : C.caps = d.caps := Closing.caps_finish P _
  have hout : ∀ ε, (∀ i, ε ≠ End.tangle i) → C.isOut ε = d.isOut ε := fun ε hε => by
    have hs := (h.mapEnds μ).starts_perm
    have ht' := (h.mapEnds μ).stops_perm
    have hr : P.Ready (d.mapEnds μ) := ⟨hs.nodup_iff.2 hP.1, ht'.nodup_iff.2 hP.2.1, hP.2.2.1,
      fun e he => ⟨hs.mem_iff.2 (hP.2.2.2 e he).1, ht'.mem_iff.2 (hP.2.2.2 e he).2⟩⟩
    have hnf : ε ∉ P.fused := fun hm => by
      obtain ⟨i, hi⟩ := hfus ε hm
      exact hε i hi
    rw [← hμ.isOut_mapEnds d hε, ← isOut_foldr_fuse hr.2.2.1 hr.1 hr.2.1 hr.2.2.2 hnf]
    exact hren.isOut_mapEnds _ hε
  have hval : value K true X C m =
      boxEval K true (X.two d) (X.one d) d.slotAt C m := by
    refine congrFun (value_eq_boxEval K true X
      (Equiv.sumCongr (finCongr (congrArg List.length hc).symm)
        (finCongr (congrArg List.length hvs).symm)) (finCongr hk.symm) ?_ ?_ ?_ ?_) m
    · refine ⟨hsk, ?_⟩
      have h' := hCv.isLabelling_slotAt.map
        (Equiv.sumCongr ((Equiv.sumCongr (finCongr (congrArg List.length hc))
          (finCongr (congrArg List.length hvs))).prodCongr (Equiv.refl _)) (finCongr hk))
      refine (congrArg Multiset.ofList (List.flatMap_congr fun x _ => ?_)).trans h'.2
      rcases x with ((c | c) | ⟨⟩) | (i | ⟨u, l⟩ | k) <;> unfold slotAt <;>
        simp only [hc, hvs, hk] <;> (try split_ifs) <;> simp
    · rintro (c | v)
      · simp [BoxValues.two, hc]
      · simp [BoxValues.two, hvs, hout (End.leg v.1 1) (fun i h => by cases h),
          hout (End.leg v.1 2) (fun i h => by cases h)]
    · intro k
      simp [BoxValues.one, hout (End.cap k.1) (fun i h => by cases h)]
    · intro n f
      congr 1
      funext x
      rcases x with ((c | c) | ⟨⟩) | (i | ⟨u, l⟩ | k) <;> unfold slotAt <;>
        simp only [hc, hvs, hk] <;> (try split_ifs) <;> simp
  rw [hval]
  show Φ (fillSeries K true (d.frameWith ψ) _ m) = fillSeries K true (C.frameWith ψ) _ m
  rw [← hfin]
  exact map_fillSeries_closing hΦ hF hFG _ m

end ArrowSpace

end WFoamB
