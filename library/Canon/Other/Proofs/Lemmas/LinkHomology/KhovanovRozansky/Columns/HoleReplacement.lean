import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.DiscCut

/-!
# Replacements between diagrams cut alike that differ over one hole

Diagrams cut along one arc diagram round a disc into pieces that are the same but at one hole
differ over that hole only: with least markings of the pieces they give a replacement whose inside
is the pair of pieces at the hole.

## Main definitions

* `DiscCut.SharesPiecesOff`: the pieces are the same but at one hole;
* `DiscCut.holeReplacement`, `DiscCut.holeTangle`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.DiscCut

open BarNatan

variable {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D D' D'' : LinkDiagram}
  (C : DiscCut A D) (C' : DiscCut A D') (C'' : DiscCut A D'') (i₀ : Fin (1 + N))

/-- The least markings of the pieces are the least markings. -/
lemma pieceMarkings_eq (i : Fin (1 + N)) : C.pieceMarkings i = Marking.minimal (C.tangle i) := by
  induction i using Fin.addCases with
  | left z =>
    obtain rfl : z = 0 := Subsingleton.elim _ _
    exact atDisc_disc _ _
  | right x => exact atDisc_outside _ _ x

instance (i : Fin (1 + N)) : IsEmpty (C.pieceMarkings i).MarklessCircle := by
  rw [pieceMarkings_eq]
  infer_instance

/-- The pieces are the same but at one hole, and the strands cross its rim alike. -/
def SharesPiecesOff : Prop :=
  (∀ i, i ≠ i₀ → C'.tangle i = C.tangle i) ∧ (C'.tangle i₀).isInward = (C.tangle i₀).isInward

variable {C C' C'' i₀}

lemma SharesPiecesOff.isInward_tangle_eq (h : C.SharesPiecesOff C' i₀) (i : Fin (1 + N)) :
    (C'.tangle i).isInward = (C.tangle i).isInward := by
  by_cases hi : i = i₀
  · exact hi ▸ h.2
  · rw [h.1 i hi]

variable (h : C.SharesPiecesOff C' i₀)

open scoped Classical in
/-- Nothing at the hole, the other pieces matched. -/
def holeMatchings (i : Fin (1 + N)) : MarkingMatching (C.pieceMarkings i) (C'.pieceMarkings i) :=
  if hi : i = i₀ then ⊥
  else cast (by simp only [pieceMarkings_eq]) (MarkingMatching.minimal (h.1 i hi))

lemma holeMatchings_self : holeMatchings h i₀ = ⊥ :=
  dif_pos rfl

lemma isFull_holeMatchings {i : Fin (1 + N)} (hi : i ≠ i₀) :
    (holeMatchings h i).IsFull ∧ (holeMatchings h i).symm.IsFull := by
  rw [holeMatchings, dif_neg hi]
  exact MarkingMatching.isFull_cast _ (pieceMarkings_eq C i) (pieceMarkings_eq C' i) _
    (MarkingMatching.isFull_minimal _)

/-- The replacement: inside is all that is at the hole. -/
def holeReplacement : DiagramMatching D D' :=
  (C.filling.lift C'.filling h.isInward_tangle_eq (funext fun o => o.elim0)
    (holeMatchings h)).toReplacement C.filling.circleMarks_pos C'.filling.circleMarks_pos

/-- The inside of the replacement is the pair of pieces at the hole. -/
def holeTangle :
    InnerTangle (holeReplacement h) (C.pieceMarkings i₀) (C'.pieceMarkings i₀) :=
  C.filling.innerTangle C'.filling h.isInward_tangle_eq (funext fun o => o.elim0)
    (holeMatchings h) i₀ (holeMatchings_self h) fun _ hi => isFull_holeMatchings h hi

end Canon.LinkHomology.KhovanovRozansky.DiscCut

end
