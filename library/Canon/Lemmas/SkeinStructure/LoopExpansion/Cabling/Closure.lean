import Canon.Lemmas.Jacobi.ComposeLaws
import Canon.Lemmas.StrandChord.Closures
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CircleClass
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Product

/-!
# Closing chord diagrams on strands

When the strands are pieces of `k` circles, closing a chord diagram on the strands and passing to
Jacobi diagrams on the circles is passing to Jacobi diagrams on the strands and joining these
pieces.

## Main statements

* `SkeinStructure.LoopExpansion.circleClass_closures`: the comparison.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi StrandChord

variable {R : Type*} [CommRing R] {ι : Type} [DecidableEq ι] {k : ℕ}
  {comp : ι → Fin k} {o : Fin k → List ι}

/-- Equality of places on the closed curves is decidable. -/
local instance decidableEqPlace : DecidableEq (Fin k ×ₗ ℕ ×ₗ ℕᵒᵈ) := inferInstance

omit [DecidableEq ι] in
/-- A piece lies in the list of its circle only. -/
theorem comp_eq_of_mem (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s)) {i : Fin k} {s : ι}
    (hs : s ∈ o i) : comp s = i := by
  by_contra h
  exact hc.disjoint _ _ h (ho s) hs

/-- The class on circles of the closure of one chord diagram. -/
theorem circleClass_closuresClass (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    (hJ : IsJoining (fun _ : ι => SiteKind.interval) (fun _ : Fin k => SiteKind.circle) o)
    (D : Diagram ι) :
    circleClass R k (D.closuresClass R comp o) =
      TangleSpace.join R _ _ o hJ (diagramClass R _ D) := by
  have hU := isChordSet_of_isValid D.isValid_chords
  have hU' := isChordSet_image_walksKey (comp := comp) ho D.isValid_chords
  have hinj := walksKey_injective (comp := comp) ho
  set φ := walksKey comp o with hφ
  set T := strandTangle (ChordDiagram.partner D.chords) hU.partner_involutive hU.partner_ne
    Subtype.val Subtype.val_injective with hT
  set J := T.join o hc with hJdef
  have : IsEmpty J.V := inferInstanceAs (IsEmpty (Fin 0))
  have hlegs : ∀ i, J.legs i = (o i).flatMap fun s =>
      strandList (fun z : {z // z ∈ ChordDiagram.chordPoints D.chords} => z.1)
        Subtype.val_injective s := fun i => rfl
  have hlist := isStrandList_strandList
    (fun z : {z // z ∈ ChordDiagram.chordPoints D.chords} => z.1) Subtype.val_injective
  -- the points of a circle in their order
  have hsort : ∀ i, (((ChordDiagram.chordPoints (D.chords.image (Sym2.map φ))).filter
      fun z => walksCirc z = i).sort (· ≤ ·)) = (J.legs i).map fun z => φ z.1 := by
    intro i
    refine ChordDiagram.sort_eq_of_pairwise_lt (List.pairwise_map.2 ?_) fun y => ?_
    · rw [hlegs]
      refine List.pairwise_flatMap.2 ⟨fun s hs => ?_, ?_⟩
      · refine (hlist s).sorted.imp_of_mem fun {a b} ha hb hab => ?_
        have ea := ((hlist s).mem_iff a).1 ha
        have eb := ((hlist s).mem_iff b).1 hb
        exact (walksKey_lt_walksKey (x := a.1) (y := b.1) (by rw [ea, eb])).2
          (Or.inr ⟨by rw [ea, eb], hab⟩)
      · refine List.pairwise_iff_getElem.2 fun p q hp hq hpq a ha b hb => ?_
        have ea := ((hlist _).mem_iff a).1 ha
        have eb := ((hlist _).mem_iff b).1 hb
        have ca : comp a.1.1 = i := comp_eq_of_mem hc ho (ea ▸ List.getElem_mem hp)
        have cb : comp b.1.1 = i := comp_eq_of_mem hc ho (eb ▸ List.getElem_mem hq)
        refine (walksKey_lt_walksKey (x := a.1) (y := b.1) (ca.trans cb.symm)).2 (Or.inl ?_)
        rw [ca, ea, eb, (hc.nodup i).idxOf_getElem p hp, (hc.nodup i).idxOf_getElem q hq]
        exact hpq
    · rw [ChordDiagram.chordPoints_image, Finset.mem_filter, Finset.mem_image, List.mem_map]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [hlegs] at hz
        obtain ⟨s, hs, hzs⟩ := List.mem_flatMap.1 hz
        refine ⟨⟨z.1, z.2, rfl⟩, comp_eq_of_mem hc ho ?_⟩
        rw [((hlist s).mem_iff z).1 hzs]
        exact hs
      · rintro ⟨⟨z, hz, rfl⟩, hi⟩
        refine ⟨⟨z, hz⟩, ?_, rfl⟩
        rw [hlegs]
        exact List.mem_flatMap.2 ⟨z.1, (show comp z.1 = i from hi) ▸ ho z.1,
          ((hlist _).mem_iff _).2 rfl⟩
  -- the word is read along the joined pieces
  set c : J.L → ℕ := fun z => (ChordDiagram.lineLetters (D.chords.image (Sym2.map φ))).idxOf
    (ChordDiagram.chordsAt (D.chords.image (Sym2.map φ)) (φ z.1)) with hcdef
  have hword : ChordDiagram.linesWord walksCirc (D.chords.image (Sym2.map φ)) =
      fun i => (J.legs i).map c := by
    funext i
    rw [ChordDiagram.linesWord, ChordDiagram.linesLetters, hsort i, List.map_map, List.map_map]
    rfl
  have hcode : ChordDiagram.IsCode fun i => (J.legs i).map c := by
    rw [← hword]
    exact hU'.isCode_linesLetters_map walksCirc _ fun s hs t _ h => (List.idxOf_inj hs).1 h
  have hletter : ∀ l : J.L, ChordDiagram.chordsAt (D.chords.image (Sym2.map φ)) (φ l.1) ∈
      ChordDiagram.lineLetters (D.chords.image (Sym2.map φ)) := fun l => by
    refine List.mem_map.2 ⟨φ l.1, (Finset.mem_sort _).2 ?_, rfl⟩
    rw [ChordDiagram.chordPoints_image]
    exact Finset.mem_image_of_mem φ l.2
  have hiff : ∀ l l' : J.L, l ≠ l' →
      (c l = c l' ↔ ChordDiagram.partner D.chords l = l') := by
    intro l l' hne
    have he : c l = c l' ↔
        ChordDiagram.chordsAt D.chords l.1 = ChordDiagram.chordsAt D.chords l'.1 := by
      rw [hcdef]
      simp only
      rw [List.idxOf_inj (hletter l), ChordDiagram.chordsAt_image hinj.injOn l.2,
        ChordDiagram.chordsAt_image hinj.injOn l'.2]
      exact (Finset.image_injective (Sym2.map.injective hinj)).eq_iff
    rw [he]
    constructor
    · intro h
      have hl := ChordDiagram.mk_partner_mem D.chords l
      have hm : l'.1 ∈ (s(l.1, (ChordDiagram.partner D.chords l).1) : Sym2 (ι × ℕ)) := by
        have h' : (s(l.1, (ChordDiagram.partner D.chords l).1) : Sym2 (ι × ℕ)) ∈
            ChordDiagram.chordsAt D.chords l'.1 := by
          rw [← h, hU.chordsAt_eq hl (Sym2.mem_mk_left _ _)]
          exact Finset.mem_singleton_self _
        exact (Finset.mem_filter.1 h').2
      rcases Sym2.mem_iff.1 hm with e | e
      · exact absurd (Subtype.ext e.symm) hne
      · exact (Subtype.ext e).symm
    · rintro rfl
      exact (hU.chordsAt_partner l).symm
  have e : D.closuresClass R comp o = ChordDiagram.Space.ofWords R fun i => (J.legs i).map c :=
    congrArg (ChordDiagram.Space.ofWords R) hword
  rw [e, circleClass_ofWords_map_legs R J c (fun l l' hne => ?_) hcode, diagramClass,
    chordTangleClass, dif_pos D.isValid_chords, TangleSpace.join_of]
  refine (hiff l l' hne).trans ⟨fun h => ?_, fun h => Sum.inr_injective h⟩
  exact congrArg Sum.inr h

/-- **Closing and joining**: the class on circles of the closure of chord diagrams on strands is
the joined class of these on the strands. -/
theorem circleClass_closures (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    (hJ : IsJoining (fun _ : ι => SiteKind.interval) (fun _ : Fin k => SiteKind.circle) o)
    (x : ChordAlgebra R ι) :
    circleClass R k (ChordAlgebra.closures R comp o x) =
      TangleSpace.join R _ _ o hJ (strandClass R _ (fun _ => Or.inl rfl) x) := by
  induction x using ChordAlgebra.induction_smul_of with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of r D =>
    simp only [map_smul, ChordAlgebra.closures_of R ho, strandClass_of,
      circleClass_closuresClass hc ho hJ]

end SkeinStructure.LoopExpansion

end
