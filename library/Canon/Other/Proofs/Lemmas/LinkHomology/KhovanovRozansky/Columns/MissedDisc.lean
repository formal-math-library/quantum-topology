import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Replacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Total
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlanarStep

/-!
# The replacement of a column over a disc that nothing meets

When the pieces of a cut are matched completely, so is the diagram. So if both pieces of a column
over its disc are empty, the replacement of the column has nothing inside.

## Main definitions

* `MarkingMatching.MatchesAll`: every crossing, mark and arc of the first code is matched.

## Main results

* `LinkCobordism.ColumnCut.isTotal_replacement_of_missed`: over a missed disc nothing is inside.
-/

noncomputable section

open Set

namespace Canon

namespace LinkHomology.KhovanovRozansky

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {ν : Marking D} {ν' : Marking D'}

/-- Every crossing, mark and arc of the first code is matched. -/
def MarkingMatching.MatchesAll (M : MarkingMatching ν ν') : Prop :=
  (∀ c, (M.crossings c).isSome) ∧ (∀ m, (M.marks m).isSome) ∧ ∀ j, (M.arcs j).isSome

/-- A code without crossings, free circles and boundary has a marking without marks and arcs. -/
lemma Marking.isEmpty_of_isEmpty [IsEmpty (Fin D.numCrossings)] (hf : D.numFreeCircles = 0)
    (hb : b = 0) (μ : Marking D) :
    IsEmpty μ.InternalMark ∧ IsEmpty (Fin μ.arcs.length) := by
  subst hb
  have : IsEmpty (Fin D.numFreeCircles) := by rw [hf]; infer_instance
  have : IsEmpty μ.InternalMark := by
    refine ⟨?_⟩
    rintro (⟨⟨y | i, -⟩, -⟩ | ⟨f, -⟩)
    exacts [isEmptyElim y.1, i.elim0, isEmptyElim f]
  refine ⟨inferInstance, ⟨fun j => ?_⟩⟩
  obtain ⟨item, -, -⟩ := μ.exists_arcItem
  rcases item j with ⟨y | i, -⟩ | m
  exacts [isEmptyElim y.1, i.elim0, isEmptyElim m]

namespace MarkingMatching

lemma matchesAll_of_isEmpty (M : MarkingMatching ν ν') [IsEmpty (Fin D.numCrossings)]
    [IsEmpty ν.InternalMark] [IsEmpty (Fin ν.arcs.length)] : M.MatchesAll :=
  ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩

lemma matchesAll_minimal {T T' : VirtualTangleDiagram b} (h : T' = T) :
    (minimal h).MatchesAll ∧ (minimal h).symm.MatchesAll := by
  subst h
  exact ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma matchesAll_cast {μ₁ : Marking D} {μ₁' : Marking D'} (M : MarkingMatching ν ν')
    (e : μ₁ = ν) (e' : μ₁' = ν') (h : MarkingMatching ν ν' = MarkingMatching μ₁ μ₁')
    (hM : M.MatchesAll ∧ M.symm.MatchesAll) :
    (cast h M).MatchesAll ∧ (cast h M).symm.MatchesAll := by
  subst e e'
  exact hM

end MarkingMatching

lemma isSome_congrPEquiv {α α' β β' : Type*} (e : α ≃ α') (e' : β ≃ β') {f : α ≃. β}
    (hf : ∀ a, (f a).isSome) (x : α') : (congrPEquiv e e' f x).isSome := by
  obtain ⟨a, rfl⟩ := e.surjective x
  rw [congrPEquiv_apply, Option.isSome_map]
  exact hf a

lemma isSome_sigmaPEquiv {ι : Type*} {α α' : ι → Type*} {f : ∀ i, α i ≃. α' i}
    (hf : ∀ i a, (f i a).isSome) (x : Σ i, α i) : (sigmaPEquiv f x).isSome := by
  show ((f x.1 x.2).map _).isSome
  rw [Option.isSome_map]
  exact hf x.1 x.2

lemma isSome_sumPEquiv {α α' β β' : Type*} {f : α ≃. α'} {g : β ≃. β'}
    (hf : ∀ a, (f a).isSome) (hg : ∀ a, (g a).isSome) (x : α ⊕ β) :
    (sumPEquiv f g x).isSome := by
  rcases x with a | a
  · show ((f a).map _).isSome
    rw [Option.isSome_map]
    exact hf a
  · show ((g a).map _).isSome
    rw [Option.isSome_map]
    exact hg a

/-- If the pieces are matched completely then so is the cut diagram. -/
lemma FilledMarking.matchesAll_lift {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
    {T T' : ∀ i, VirtualTangleDiagram (k i)} {E E' : VirtualTangleDiagram l}
    {c : BarNatan.Cut A T E} {c' : BarNatan.Cut A T' E'}
    {hdir : A.IsDirected (fun i => (T i).isInward) E.isInward}
    {hdir' : A.IsDirected (fun i => (T' i).isInward) E'.isInward}
    {μ : ∀ i, Marking (T i)} {μ' : ∀ i, Marking (T' i)}
    (F : FilledMarking c hdir μ) (F' : FilledMarking c' hdir' μ')
    (hin : ∀ i, (T' i).isInward = (T i).isInward) (hl : E'.isInward = E.isInward)
    {M : ∀ i, MarkingMatching (μ i) (μ' i)} (hM : ∀ i, (M i).MatchesAll) :
    (F.lift F' hin hl M).MatchesAll :=
  ⟨isSome_congrPEquiv _ _ (isSome_sigmaPEquiv fun i => (hM i).1),
    isSome_congrPEquiv _ _ (isSome_sumPEquiv (fun _ => rfl)
      (isSome_sumPEquiv (fun _ => rfl) (isSome_sigmaPEquiv fun i => (hM i).2.1))),
    isSome_congrPEquiv _ _ (isSome_sumPEquiv (isSome_sigmaPEquiv fun i => (hM i).2.2)
      (isSome_sumPEquiv (fun _ => rfl) fun _ => rfl))⟩

/-- A replacement by a matching that matches all on both sides has nothing inside. -/
lemma MarkingMatching.isTotal_toReplacement {E E' : LinkDiagram} {μ : LinkMarking E}
    {μ' : LinkMarking E'} {M : MarkingMatching μ μ'} (h : ∀ f, 0 < μ.circleMarks f)
    (h' : ∀ f, 0 < μ'.circleMarks f) (hM : M.MatchesAll) (hM' : M.symm.MatchesAll) :
    (M.toReplacement h h').IsTotal :=
  ⟨hM.1, hM'.1, hM.2.1, hM'.2.1, hM.2.2, hM'.2.2⟩

end LinkHomology.KhovanovRozansky

namespace LinkCobordism.ColumnCut

open LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
  {X Y : DrawnDiagram} (K : T.ColumnCut centre radius a b X.drawing Y.drawing)

/-- Over a disc that the surface misses at both ends the replacement has nothing inside. -/
theorem isTotal_replacement_of_missed (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hout : ∀ p ∈ T.carrier, p.2 ∈ ({a, b} : Set ℝ) → shadowPoint p ∉ roundDisc centre radius) :
    K.replacement.IsTotal := by
  have hfill := K.isFilling (Fin.castAdd K.numOutside 0)
  have hfill' := K.isFilling' (Fin.castAdd K.numOutside 0)
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_left,
      PictureHole.map] at hfill hfill'
  have hends : K.numEnds (Fin.castAdd K.numOutside 0) = 0 :=
    (Fintype.card_fin _).symm.trans <| Fintype.card_eq_zero_iff.2 ⟨fun j => by
      have he := hfill.isPiece.isRimList
      obtain ⟨i, s, hs, -⟩ := he.1 j
      refine hout _ (hX.1.ge (mem_iUnion.2 ⟨i, s, rfl⟩) :
        ((X.link.curve i s, a) : SpaceTime) ∈ _) (Or.inl rfl) ?_
      show _ ≤ radius ^ 2
      rw [hs]
      exact (he.sq_add_sq j).le⟩
  obtain ⟨hc, hf⟩ := isEmpty_crossings_of_missed hX
    (fun p hp hpt => hout p hp (Or.inl hpt)) hfill
  obtain ⟨hc', hf'⟩ := isEmpty_crossings_of_missed hY
    (fun p hp hpt => hout p hp (Or.inr hpt)) hfill'
  refine MarkingMatching.isTotal_toReplacement _ _
    (FilledMarking.matchesAll_lift _ _ _ _ fun i => ?_) ?_
  · induction i using Fin.addCases with
    | left z =>
      obtain rfl : z = 0 := Subsingleton.elim _ _
      obtain ⟨h₁, h₂⟩ := Marking.isEmpty_of_isEmpty hf hends
        (K.pieceMarkings (Marking.minimal _) (Fin.castAdd K.numOutside 0))
      exact MarkingMatching.matchesAll_of_isEmpty _
    | right x =>
      rw [pieceMatchings, atDisc_outside]
      exact (MarkingMatching.matchesAll_cast _ (atDisc_outside _ _ x) (atDisc_outside _ _ x) _
        (MarkingMatching.matchesAll_minimal _)).1
  · unfold matchingWith
    rw [FilledMarking.symm_lift]
    refine FilledMarking.matchesAll_lift _ _ _ _ fun i => ?_
    induction i using Fin.addCases with
    | left z =>
      obtain rfl : z = 0 := Subsingleton.elim _ _
      obtain ⟨h₁, h₂⟩ := Marking.isEmpty_of_isEmpty hf' hends
        (K.pieceMarkings' (Marking.minimal _) (Fin.castAdd K.numOutside 0))
      exact MarkingMatching.matchesAll_of_isEmpty _
    | right x =>
      rw [pieceMatchings, atDisc_outside]
      exact (MarkingMatching.matchesAll_cast _ (atDisc_outside _ _ x) (atDisc_outside _ _ x) _
        (MarkingMatching.matchesAll_minimal _)).2

end LinkCobordism.ColumnCut

end Canon
