import Canon.Lemmas.WFoam.Eval.UnzipFrames
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscVertex

/-!
# Frames of unzipped capped edges

Taking the frame of sites commutes with the unzip of a capped edge: the slots at the inner and
outer leg of the vertex go, with the copies of the slot of the cap, to the two caps.

## Main results

* `WFoamB.Diagram.discUnzipWith_frameWith`: the frame of an unzipped capped edge.
* `WFoamB.Diagram.discUnzipFrom_of_wens`: the unzip of a capped edge whose marks are wens.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type} {n : ℕ}

/-- The configuration of the unzip of a capped edge of a diagram with its skeleton. -/
theorem exists_discFrame {d : Diagram σ} (hd : d.HasSkeleton) {v c : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hu : DiscUnzippable v c d) : ∃ y1 y2, DiscFrame v c d w y1 y2 := by
  obtain ⟨-, y1, y2, -, h1, h2⟩ := exists_of_discUnzippable hu
  exact ⟨y1, y2, hd, hs, h1, h2⟩

theorem DiscFrame.setChords {τ : Type} {d : Diagram σ} {v c : ℕ} {w : List Mark} {y1 y2 : Strand}
    (h : DiscFrame v c d w y1 y2) (cs : List τ) : DiscFrame v c (d.setChords cs) w y1 y2 :=
  ⟨h.skeleton, h.stem, h.inner, h.outer⟩

/-- **The frame of an unzipped capped edge.** The frame of the unzipped diagram, with the slots
`ψ'` at its sites, is the unzipped frame, when the slots at the inner and outer leg followed by
the words `a'` and `b'` of the copies in the frame are the copies `a` and `b` followed by the
slots at the two caps. -/
theorem discUnzipWith_frameWith {d : Diagram σ} (hd : d.HasSkeleton) {v c : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hu : DiscUnzippable v c d) {ψ ψ' : Site → List (Fin n)} {a b a' b' : List Mark}
    (hc : siteWord ψ (Sum.inr (End.leg v 1)) ++ a' =
      (a.map Sum.inl).flatMap (siteWord ψ) ++ siteWord ψ' (Sum.inr (End.cap c)))
    (hn : siteWord ψ (Sum.inr (End.leg v 2)) ++ b' =
      (b.map Sum.inl).flatMap (siteWord ψ) ++ siteWord ψ' (Sum.inr (End.cap d.caps)))
    (he : ∀ e, Away v c d.caps e →
      ψ' (Sum.inr (End.map id (shiftDown [v]) id e)) = ψ (Sum.inr e))
    (hm : ∀ x, ψ' (Sum.inl x) = ψ (Sum.inl x)) :
    discUnzipWith v c a' b' (d.frameWith ψ) = (discUnzipWith v c a b d).frameWith ψ' := by
  obtain ⟨y1, y2, h⟩ := exists_discFrame hd hs hu
  let g : Strand → Strand := fun s => (s.1, (strandSites s).flatMap (siteWord ψ), s.2.2)
  let g' : Strand → Strand := fun s => (s.1, (strandSites s).flatMap (siteWord ψ'), s.2.2)
  let G : List Mark → List Mark := fun u => (u.map Sum.inl).flatMap (siteWord ψ)
  have hF : d.frameWith ψ = (d.edit g G).setChords (List.replicate n ()) := rfl
  have hGG : (fun u : List Mark => (u.map Sum.inl).flatMap (siteWord ψ')) = G := funext fun u =>
    List.flatMap_congr fun z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
      simp only [siteWord, hm]
  have hR : (discGlue v c y1 y2 a b d).frameWith ψ' =
      ((discGlue v c y1 y2 a b d).edit g' G).setChords (List.replicate n ()) := by
    rw [← hGG]
    rfl
  have hG : ∀ u : List Mark, (u.map Sum.inl).flatMap (siteWord ψ') = (u.map Sum.inl).flatMap (siteWord ψ) :=
    congrFun hGG
  have hP : ∀ e, Away v c d.caps e →
      siteWord ψ' (Sum.inr (End.map id (shiftDown [v]) id e)) = siteWord ψ (Sum.inr e) :=
    fun e h => by simp only [siteWord, he e h]
  have hg := h.edit G (E := g) fun _ => ⟨rfl, rfl⟩
  have key : discGlue v c (g y1) (g y2) a' b' (d.edit g G) =
      (discGlue v c y1 y2 a b d).edit g' G := by
    refine (h.discGlue_edit (E := g) (E' := g') G (fun _ => ⟨rfl, rfl⟩) (fun t a1 a2 => ?_)
      ?_ ?_).symm
    · simp only [g, g', strandSites, List.cons_append, List.flatMap_cons, List.flatMap_append,
        List.flatMap_nil, hG, hP _ a1, hP _ a2]
    · simp only [g, g', strandSites, List.cons_append, List.flatMap_cons, List.flatMap_append,
        List.flatMap_nil, List.map_append, List.append_nil, List.append_assoc, hG,
        hP _ h.away_inner, h.stop_inner, hc]
    · simp only [g, g', strandSites, List.cons_append, List.flatMap_cons, List.flatMap_append,
        List.flatMap_nil, List.map_append, List.append_nil, List.append_assoc, hG,
        hP _ h.away_outer, h.stop_outer, hn]
  rw [hF, (hg.setChords (List.replicate n ())).discUnzipWith_eq, h.discUnzipWith_eq, hR, ← key]
  rfl

/-- The unzip of a capped edge with wens only copies these wens. -/
theorem discUnzipFrom_of_wens {d : Diagram Bool} (hd : d.Valid) {v c : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hw : ∀ x ∈ w, x = Mark.wen) (hu : DiscUnzippable v c d) :
    discUnzipFrom v d = discUnzipWith v c w w d := by
  obtain ⟨y1, y2, h⟩ := exists_discFrame hd.1 hs hu
  have hnil : w.filter (fun x => x ≠ Mark.wen) = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by simp [hw x hx]
  have hval : (discUnzipWith v c w w d).Valid :=
    ⟨hasSkeleton_discUnzipWith hd.1 hu.1 hu.2.1 hs w w,
      (hasChords_discUnzipWith hs c (by rw [List.filter_append, hnil]; rfl)).2 hd.2⟩
  rw [discUnzipFrom_of hs hu, doubled_of_wens v hw]
  have e : ∀ L : List Bool, discUnzipWith v c w w (d.setChords L) =
      (discUnzipWith v c w w d).setChords L := fun L => by
    rw [h.discUnzipWith_eq, (h.setChords L).discUnzipWith_eq]
    rfl
  rw [e, ← chords_discUnzipWith v c w w d]
  exact hval.compact_setChords_append _

end Diagram

end WFoamB
