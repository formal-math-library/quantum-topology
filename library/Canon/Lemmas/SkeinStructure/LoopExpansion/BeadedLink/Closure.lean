/-
Closing up pieces of the strands while a colour stays.
-/
import Canon.Lemmas.Jacobi.Wheeling.SiteEmb
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Expand
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.JoinColours

/-!
# Joining marked diagrams on pieces of strands

The strands are cut into pieces.  A diagram on the pieces gives one beside the colour of the
beads, without legs of that colour, and joining the pieces commutes with expanding the marks.

## Main definitions

* `SkeinStructure.LoopExpansion.Beads.besideColour k κ`: a diagram beside the new colour.
* `SkeinStructure.LoopExpansion.Beads.cutColour c`: the cutting with the colour as one piece.

## Main results

* `SkeinStructure.LoopExpansion.Beads.besideColour_of`: the diagram with no leg attached.
* `SkeinStructure.LoopExpansion.Beads.joinColours_expand`: joining commutes with expanding.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram

namespace SkeinStructure.LoopExpansion.Beads

variable {S T : Type}

section beside

variable (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- A diagram beside the new colour. -/
def besideColour : TangleSpace k κ →ₗ[k] TangleSpace k (withColour κ) :=
  TangleSpace.embedSites k κ (withColour κ) isPartialInv_some fun _ => rfl

/-- Without legs attached a diagram is the diagram beside the colour. -/
theorem iso_embedSites_attach (D : TangleDiagram S) :
    TangleDiagram.Iso (withColour κ) (D.embedSites isPartialInv_some) (attach D 0) := by
  have : IsEmpty (Bead (0 : HalfEdge D.V D.L → ℕ)) := ⟨fun b => b.2.elim0⟩
  refine TangleDiagram.Iso.of_pair (Equiv.sumEmpty D.V _).symm (Equiv.sumEmpty D.L _).symm
    (fun x => ?_) fun s => SiteKind.SameLegs.of_eq _ ?_
  · rcases x with ⟨v, i⟩ | l
    · change attachFun D.graph 0 (oldHalf 0 (Sum.inl (v, i))) = _
      rw [attachFun_oldHalf, enter, dif_neg (by simp), dif_neg (by simp)]
      change _ = halfEdgeEquiv _ _ (D.graph.pair (Sum.inl (v, i)))
      rcases D.graph.pair (Sum.inl (v, i)) with ⟨w, j⟩ | l' <;> rfl
    · change attachFun D.graph 0 (oldHalf 0 (Sum.inr l)) = _
      rw [attachFun_oldHalf, enter, dif_neg (by simp), dif_neg (by simp)]
      change _ = halfEdgeEquiv _ _ (D.graph.pair (Sum.inr l))
      rcases D.graph.pair (Sum.inr l) with ⟨w, j⟩ | l' <;> rfl
  · cases s with
    | none =>
      change (Finset.univ : Finset (Bead 0)).toList.map Sum.inr = _
      rw [Finset.univ_eq_empty, Finset.toList_empty]
      rfl
    | some s => rfl

/-- The value on a diagram. -/
theorem besideColour_of (D : TangleDiagram S) :
    besideColour k κ (TangleSpace.of k κ D) = term k κ D 0 :=
  (TangleSpace.embedSites_of ..).trans (TangleSpace.of_iso (iso_embedSites_attach κ D)).symm

end beside

/-- The cutting in which the new colour is one piece. -/
def cutColour (c : S → List T) : Option S → List (Option T)
  | none => [none]
  | some s => (c s).map some

/-- The new colour cuts with the pieces. -/
theorem isCutting_cutColour {c : S → List T} (hc : IsCutting c) : IsCutting (cutColour c) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | s)
    · exact List.nodup_singleton _
    · exact (hc.nodup s).map (Option.some_injective T)
  · rintro (_ | s) (_ | s') h a ha ha'
    · exact h rfl
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha'
      simp [cutColour] at ha
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
      simp [cutColour] at ha'
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      obtain ⟨t', ht', e⟩ := List.mem_map.1 ha'
      cases Option.some_injective T e
      exact hc.disjoint s s' (fun e' => h (congrArg some e')) ht ht'
  · rintro (_ | t)
    · exact ⟨none, List.mem_singleton_self _⟩
    · obtain ⟨s, hs⟩ := hc.cover t
      exact ⟨some s, List.mem_map_of_mem hs⟩

/-- Joining intervals to intervals beside the colour is a coloured joining. -/
theorem isColouredJoining_cutColour {c : S → List T} (hc : IsCutting c) :
    IsColouredJoining (withColour fun _ : T => SiteKind.interval)
      (withColour fun _ : S => SiteKind.interval) (cutColour c) := by
  refine ⟨isCutting_cutColour hc, ?_⟩
  rintro (_ | s)
  · exact Or.inl ⟨none, rfl, rfl, fun e => nomatch e⟩
  · refine Or.inr ⟨fun t ht => ?_, Or.inl rfl⟩
    obtain ⟨t', -, rfl⟩ := List.mem_map.1 ht
    rfl

/-- Joining the pieces and attaching legs commute. -/
theorem iso_join_attach {c : S → List T} (hc : IsCutting c) (κ : S → SiteKind)
    (D : TangleDiagram T) (n : HalfEdge D.V D.L → ℕ) :
    TangleDiagram.Iso (withColour κ) ((attach D n).join (cutColour c) (isCutting_cutColour hc))
      (attach (D.join c hc) n) := by
  refine TangleDiagram.Iso.of_same (V := D.V ⊕ Bead n) (L := D.L ⊕ Bead n) rfl
    (fun s => ?_) _ _ _ _ _ _ _ _
  cases s with
  | none =>
    exact (List.append_nil _).symm
  | some s =>
    change ((c s).flatMap D.legs).map Sum.inl = ((c s).map some).flatMap (attach D n).legs
    rw [List.map_flatMap, List.flatMap_map]
    rfl

variable (k : Type*) [CommRing k]

/-- **Joining the pieces commutes with expanding the marks.** -/
theorem joinColours_expand {c : S → List T} (hc : IsCutting c) (D : TangleDiagram T)
    (f : HalfEdge D.V D.L → PowerSeries k) (d : ℕ) :
    joinColours k (isColouredJoining_cutColour hc) (expand k (fun _ => SiteKind.interval) D f d) =
      expand k (fun _ => SiteKind.interval) (D.join c hc) f d := by
  unfold expand
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul]
  exact congrArg _ ((joinColours_of k _ (attach D n)).trans
    (TangleSpace.of_iso (iso_join_attach hc _ D n)).symm)

end SkeinStructure.LoopExpansion.Beads

end
