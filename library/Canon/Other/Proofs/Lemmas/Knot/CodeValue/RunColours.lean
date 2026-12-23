import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Context
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Erased
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlotVertex

/-!
# The runs between the visits of a crossing as colours

Away from a crossing `c` each strand gets a colour of its own for every run between two visits
of `c`. In these colours the other crossings of the code are vertices, and from their good state
one hole serves for everything that can be put at `c`.

## Main result

* `Canon.LinkDiagram.exists_hole_runs`
-/

noncomputable section

namespace Canon

namespace CodeValue

variable {κ X : Type} {e f : X → End κ}

/-- Goodness does not see a change of the names of equal ends. -/
theorem IsGood.of_rename_id (hφ : ∀ y, e y = f y) {G : Edges e} {G' : Edges f}
    (hG : ∀ y, G.partner y = G'.partner y) {S : State f} (hS : IsGood G' S) :
    IsGood G (renameState id hφ S) := by
  obtain rfl : e = f := funext hφ
  obtain rfl : G = G' := by
    obtain ⟨p, h₁, h₂, h₃⟩ := G
    obtain ⟨p', h₁', h₂', h₃'⟩ := G'
    obtain rfl : p = p' := Equiv.ext hG
    rfl
  rwa [show renameState id hφ S = S from (Multiset.map_congr rfl fun q _ =>
    renameClass_eq_self hφ fun z _ => rfl).trans (Multiset.map_id' S)]

end CodeValue

namespace LinkDiagram

open SlicedTangle CodeValue

variable (D : LinkDiagram) {κ : Type} [D.Colouring κ] (c : Fin D.numCrossings)

variable (κ) in
/-- A colour for each run between two visits of `c`, and the colours of the free circles. -/
abbrev RunColour : Type := Quotient (D.throughSetoid ({c}ᶜ : Finset _)) ⊕ κ

variable (κ) in
/-- The end at a slot, coloured by its run. -/
def runEnd (x : Fin D.numCrossings × Fin 4) : CodeValue.End (D.RunColour κ c) :=
  (Sum.inl (Quotient.mk _ x), D.isOutgoing x)

/-- The colour of a run. -/
def runColour : D.RunColour κ c → κ :=
  Sum.elim (Quotient.lift D.colour fun _ _ h => D.colour_eq_of_through _ h) id

/-- A slot and the other end of its edge are of one run. -/
theorem through_edge (x : Fin D.numCrossings × Fin 4) :
    D.throughSetoid ({c}ᶜ : Finset _) x (D.edge x) :=
  .rel _ _ (Or.inl rfl)

/-- Opposite slots away from `c` are of one run. -/
theorem through_opposite {d : Fin D.numCrossings} (hd : d ≠ c) (k : Fin 4) :
    D.throughSetoid ({c}ᶜ : Finset _) (d, k) (d, k + 2) :=
  .rel _ _ (Or.inr (by simp [UnorientedDiagram.passThrough, UnorientedDiagram.opposite, hd]))

variable (κ) in
omit [D.Colouring κ] in
theorem runEnd_opposite {d : Fin D.numCrossings} (hd : d ≠ c) (k : Fin 4) :
    D.runEnd κ c (d, k + 2) = (D.runEnd κ c (d, k)).flip :=
  Prod.ext (congrArg Sum.inl (Quotient.sound (D.through_opposite c hd k)).symm)
    (D.isOutgoing_opposite (d, k))

variable (κ) in
/-- The edges in the colours of the runs. -/
def runEdges : Edges (D.runEnd κ c) where
  partner := D.edge
  partner_partner := D.edge_edge
  partner_ne := D.edge_ne
  flip x := Prod.ext (congrArg Sum.inl (Quotient.sound (D.through_edge c x)).symm)
    (D.edge_outgoing x)

variable (κ) in
/-- A crossing other than `c` in the colours of the runs. -/
def runVertex (d : Fin D.numCrossings) (hd : d ≠ c) : Vertex (D.runEnd κ c) where
  slots := [(d, 0), (d, 3), (d, 2), (d, 1)]
  word := crossingWord (D.runEnd κ c (d, 3)) (D.runEnd κ c (d, 0)) true
  isPath := by
    have h₂ : D.runEnd κ c (d, 2) = (D.runEnd κ c (d, 0)).flip := D.runEnd_opposite κ c hd 0
    have h₁ : D.runEnd κ c (d, 1) = (D.runEnd κ c (d, 3)).flip := D.runEnd_opposite κ c hd 3
    simpa [h₁, h₂] using isPath_crossingWord (D.runEnd κ c (d, 3)) (D.runEnd κ c (d, 0)) true

/-- A free circle in the colours of the runs. -/
def runCircle (k : κ) : Vertex (D.runEnd κ c) where
  slots := []
  word := [⟨[], .cup (Sum.inr k, true), []⟩, ⟨[], .cap (Sum.inr k, true), []⟩]
  isPath := by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

/-- Everything but `c`, in the colours of the runs. -/
def runRest : Multiset (Vertex (D.runEnd κ c)) :=
  ({c}ᶜ : Finset _).attach.val.map (fun d => D.runVertex κ c d.1
    (by simpa using Finset.mem_compl.1 d.2)) + D.circleColours.map (D.runCircle c)

/-- The runs in the colours of the code are its slot ends. -/
theorem redirect_runEnd (x : Fin D.numCrossings × Fin 4) :
    redirectEnd (D.runColour c) (fun _ => false) (D.runEnd κ c x) = D.slotEnd x :=
  Prod.ext rfl (Bool.false_xor _)

/-- The crossing `c` read from its slot `0`, on the ends of the runs in the colours of the code. -/
def runCrossing : Vertex (redirectEnd (D.runColour c) (fun _ => false) ∘ D.runEnd κ c) :=
  (D.slotVertex c 0).rename id (D.redirect_runEnd c)

theorem slots_runCrossing : (D.runCrossing c).slots = [(c, 0), (c, 3), (c, 2), (c, 1)] :=
  List.map_id _

/-- The state of the code, renamed, is `c` and the other vertices in the colours of the runs. -/
theorem renameState_codeState :
    renameState id (D.redirect_runEnd c) D.codeState = (D.runCrossing c).cls ::ₘ
      (D.runRest c).map fun v => (v.redirect (D.runColour c) fun _ => false).cls := by
  rw [D.codeState_eq {c}, restState, runRest, renameState, Multiset.map_add, Multiset.map_add,
    Multiset.map_add, Finset.singleton_val, Multiset.map_singleton, Multiset.map_singleton,
    Multiset.singleton_add]
  refine congrArg₂ Multiset.cons ?_ (congrArg₂ (· + ·) ?_ ?_)
  · rw [D.cls_crossingVertex c 0]
    rfl
  · conv_lhs => rw [← Finset.attach_map_val (s := ({c}ᶜ : Finset _)), Finset.map_val]
    simp only [Multiset.map_map, Function.comp_def]
    refine Multiset.map_congr rfl fun d _ => ?_
    rw [Function.Embedding.coe_subtype, D.cls_crossingVertex d.1 0]
    refine Quotient.sound (.of_iso (.of_eq (List.map_id _) ?_))
    simp [Vertex.rename, slotVertex, slotWord, runVertex, crossingWord, cupsWord, Slice.whisker,
      Slice.redirect, Generator.redirect, redirectEnd_flip, redirect_runEnd]
  · simp only [Multiset.map_map, Function.comp_def]
    refine Multiset.map_congr rfl fun k _ => Quotient.sound (.of_iso (.of_eq rfl ?_))
    simp [Vertex.rename, circleVertex, runCircle, Slice.redirect, Generator.redirect, redirectEnd,
      runColour]

/-- One hole of a planar code at `c` serves for all fillings, with any colours and directions
got run by run; the crossing itself in it gives a value of the code. -/
theorem exists_hole_runs (hP : D.IsPlanar) :
    ∃ H : Hole (D.runEnd κ c) [(c, 0), (c, 3), (c, 2), (c, 1)], H.slots = [] ∧
      (∀ {κ' : Type} (g : D.RunColour κ c → κ') (s : D.RunColour κ c → Bool)
        (W : Vertex (redirectEnd g s ∘ D.runEnd κ c))
        (hW : W.slots = [(c, 0), (c, 3), (c, 2), (c, 1)]),
        Value ((D.runEdges κ c).redirect g s)
          (W.cls ::ₘ (D.runRest c).map fun v => (v.redirect g s).cls)
          ((H.redirect g s).plug W hW).word) ∧
      D.HasValue ((H.redirect (D.runColour c) fun _ => false).plug (D.runCrossing c)
        (D.slots_runCrossing c)).word ∧
      ∀ {M : Type} [CommMonoid M] (F : Slice (D.RunColour κ c) (NoCoupon _) → M),
        IsCrossingWeight F →
        H.weight F = ((D.runRest c).map fun v => (v.word.map F).prod).prod := by
  have hgood : IsGood ((D.runEdges κ c).redirect (D.runColour c) fun _ => false)
      ((D.runCrossing c).cls ::ₘ
        (D.runRest c).map fun v => (v.redirect (D.runColour c) fun _ => false).cls) :=
    D.renameState_codeState c ▸
      IsGood.of_rename_id (D.redirect_runEnd c) (fun _ => rfl) (codeState_isGood hP)
  obtain ⟨H, h₁, h₂, h₃⟩ := exists_hole (D.runColour c) (fun _ => false) (D.runCrossing c)
    (D.runRest c) hgood
  revert H
  generalize hl : (D.runCrossing c).slots = l
  obtain rfl := hl.symm.trans (D.slots_runCrossing c)
  intro H h₁ h₂ h₃
  exact ⟨H, h₁, h₂, Value.of_rename (G' := D.codeEdges)
    (G := (D.runEdges κ c).redirect (D.runColour c) fun _ => false) id (D.redirect_runEnd c) Function.injective_id (fun _ => rfl)
    (h₂ (D.runColour c) (fun _ => false) (D.runCrossing c) (D.slots_runCrossing c)) D.codeState
    (D.renameState_codeState c), h₃⟩

end LinkDiagram

end Canon
