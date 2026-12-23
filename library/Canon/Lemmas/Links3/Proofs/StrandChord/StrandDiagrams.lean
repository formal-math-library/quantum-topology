import Canon.Lemmas.Links3.Proofs.StrandChord.WordChords
import Canon.Other.Proofs.FiniteType.ChordProduct

/-!
# The two kinds of chord diagrams on strands

A chord diagram on strands is written by the names of the chords along each strand, or by the pairs
of ends that are joined.

## Main results

* `Published3.Links.StrandWord.diagramEquiv`: the bijection between the two kinds of diagrams.
* `Published3.Links.StrandWord.toDiagram_stack`: it carries stacking to stacking.
-/

namespace Published3.Links.StrandWord

open Finset StrandChord StrandChord.Diagram Canon.FiniteType

variable {ι α β : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq α] [DecidableEq β] {m n k : ℕ}

/-- There are as many chords as names. -/
theorem card_chords [Fintype α] {w : ι → List α} (h : ∀ a, ∑ i, (w i).count a = 2) :
    (chords w).card = Fintype.card α := by
  choose x y hxy hz using fun a => exists_pair (h a)
  refine (card_bij (s := univ) (fun a _ => s(x a, y a)) (fun a _ => mk_mem_chords.2
    ⟨hxy a, a, (hz a _).2 (.inl rfl), (hz a _).2 (.inr rfl)⟩) (fun a _ b _ hab => ?_)
    fun c hc => ?_).symm
  · have h : x a ∈ s(x b, y b) := hab ▸ Sym2.mem_mk_left _ _
    exact Option.some.inj (((hz a _).2 (.inl rfl)).symm.trans ((hz b _).2 (Sym2.mem_iff.1 h)))
  · induction c using Sym2.ind with
    | _ u v =>
      obtain ⟨hne, a, hu, hv⟩ := mk_mem_chords.1 hc
      exact ⟨a, mem_univ a, (Sym2.mem_and_mem_iff hne).1
        ⟨Sym2.mem_iff.2 ((hz a u).1 hu), Sym2.mem_iff.2 ((hz a v).1 hv)⟩⟩

/-- Every name occurs twice along the strands of a chord word. -/
theorem count_word (w : ChordWord (Skeleton.strands m) α) (a : α) :
    ∑ i, (w.word (.inr i)).count a = 2 := by
  rw [← w.count_eq_two a, Fintype.sum_sum_type]
  exact (zero_add _).symm

/-- The official chord diagram of a chord word. -/
def wordDiagram (w : ChordWord (Skeleton.strands m) α) : Diagram (Fin m) :=
  ofRaw (chords fun i => w.word (.inr i))

/-- The chords of the official diagram of a chord word. -/
theorem chords_wordDiagram (w : ChordWord (Skeleton.strands m) α) :
    (wordDiagram w).chords = chords fun i => w.word (.inr i) :=
  chords_ofRaw fun _ a _ => count_word w a

/-- Chord words give the same official diagram exactly when they draw the same diagram. -/
theorem wordDiagram_eq_iff {w : ChordWord (Skeleton.strands m) α}
    {w' : ChordWord (Skeleton.strands m) β} : wordDiagram w = wordDiagram w' ↔ w.Equivalent w' := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_equiv_of_chords_eq (count_word w) (count_word w')
      (by rw [← chords_wordDiagram, ← chords_wordDiagram, h])
    exact ⟨e, fun | .inl i => i.elim0 | .inr i => he i⟩
  · rintro ⟨e, he⟩
    have he (i : Fin m) : w'.word (.inr i) = (w.word (.inr i)).map e := (he (.inr i)).symm
    rw [wordDiagram, wordDiagram, funext he, chords_map e.injective]

/-- The official chord diagram of a chord diagram on strands. -/
def toDiagram (D : ChordDiagram (Skeleton.strands m) n) : Diagram (Fin m) :=
  Quotient.liftOn D wordDiagram fun _ _ => wordDiagram_eq_iff.2

/-- The official diagram of the diagram drawn by a chord word. -/
theorem toDiagram_mk (w : ChordWord (Skeleton.strands m) (Fin n)) :
    toDiagram (.mk w) = wordDiagram w := rfl

/-- The official diagram of the diagram drawn by a chord word with any names. -/
theorem toDiagram_diagram [Fintype α] (w : ChordWord (Skeleton.strands m) α)
    (h : Fintype.card α = n) : toDiagram (w.diagram h) = wordDiagram w :=
  wordDiagram_eq_iff.2 (w.equivalent_relabel _).symm

/-- The official diagram has the same number of chords. -/
theorem degree_toDiagram (D : ChordDiagram (Skeleton.strands m) n) : (toDiagram D).degree = n := by
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  rw [toDiagram_mk, degree, chords_wordDiagram, card_chords (count_word w), Fintype.card_fin]

/-- The bijection between the chord diagrams on strands with `n` chords of the two kinds. -/
noncomputable def diagramEquiv (m n : ℕ) :
    ChordDiagram (Skeleton.strands m) n ≃ {D : Diagram (Fin m) // D.degree = n} :=
  .ofBijective (fun D => ⟨toDiagram D, degree_toDiagram D⟩) ⟨fun D D' h => by
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨w', rfl⟩ := ChordDiagram.mk_surjective D'
      exact ChordDiagram.mk_eq_mk.2 (wordDiagram_eq_iff.1 (Subtype.ext_iff.1 h)), fun ⟨D, hD⟩ => by
      obtain ⟨w, hw, h⟩ := exists_chords_eq D (D.chords.equivFinOfCardEq hD)
      refine ⟨.mk ⟨fun c => c.elim (fun _ => []) w, fun a => ?_⟩, Subtype.ext (ext_chords ?_)⟩
      · rw [Fintype.sum_sum_type]
        exact (zero_add _).trans (hw a)
      · exact (chords_wordDiagram _).trans h⟩

/-- The bijection sends a diagram to its official diagram. -/
@[simp]
theorem coe_diagramEquiv (D : ChordDiagram (Skeleton.strands m) n) :
    (diagramEquiv m n D : Diagram (Fin m)) = toDiagram D := rfl

/-- The official diagram of the inverse of the bijection. -/
@[simp]
theorem toDiagram_diagramEquiv_symm (D : {D : Diagram (Fin m) // D.degree = n}) :
    toDiagram ((diagramEquiv m n).symm D) = D :=
  congrArg Subtype.val ((diagramEquiv m n).apply_symm_apply D)

omit [DecidableEq ι] [Fintype ι] [DecidableEq α] [DecidableEq β] in
/-- The names of the lower ends of one family of words on top of another. -/
theorem letter_append_inr {u : ι → List α} {v : ι → List β} {z : ι × ℕ} {a : α} :
    letter (fun i => (u i).map (.inr : α → β ⊕ α) ++ (v i).map .inl) z = some (.inr a) ↔
      letter u z = some a := by
  simp only [letter, List.getElem?_append, List.length_map, List.getElem?_map]
  split_ifs with h
  · simp
  · simp [List.getElem?_eq_none (not_lt.1 h)]

omit [DecidableEq ι] [Fintype ι] [DecidableEq α] [DecidableEq β] in
/-- The names of the upper ends of one family of words on top of another. -/
theorem letter_append_inl {u : ι → List α} {v : ι → List β} {z : ι × ℕ} {b : β} :
    letter (fun i => (u i).map (.inr : α → β ⊕ α) ++ (v i).map .inl) z = some (.inl b) ↔
      ∃ x : ι × ℕ, letter v x = some b ∧ (x.1, x.2 + (u x.1).length) = z := by
  obtain ⟨i, k⟩ := z
  simp only [letter, List.getElem?_append, List.length_map, List.getElem?_map, Prod.exists,
    Prod.mk.injEq]
  split_ifs with h
  · simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, false_iff]
    rintro ⟨i, k, -, rfl, rfl⟩
    omega
  · simp only [Option.map_eq_some_iff, Sum.inl.injEq, exists_eq_right]
    refine ⟨fun h' => ⟨i, k - (u i).length, h', rfl, by omega⟩, ?_⟩
    rintro ⟨i, k, h', rfl, rfl⟩
    rwa [Nat.add_sub_cancel]

/-- The chords of one family of words on top of another. -/
theorem chords_append (u : ι → List α) (v : ι → List β) :
    chords (fun i => (u i).map (.inr : α → β ⊕ α) ++ (v i).map .inl) =
      chords u ∪ (chords v).image (Sym2.map fun x => (x.1, x.2 + (u x.1).length)) := by
  have hinj : Function.Injective fun x : ι × ℕ => (x.1, x.2 + (u x.1).length) := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1] at h2
    exact Prod.ext h1 (Nat.add_right_cancel h2)
  ext c
  induction c using Sym2.ind with
  | _ x y =>
    rw [mem_union, mk_mem_chords, mk_mem_chords, mem_image, Sum.exists, and_or_left, or_comm]
    refine or_congr (and_congr_right fun _ => exists_congr fun a =>
      and_congr letter_append_inr letter_append_inr) ⟨?_, ?_⟩
    · rintro ⟨hne, b, hx, hy⟩
      obtain ⟨x, hx', rfl⟩ := letter_append_inl.1 hx
      obtain ⟨y, hy', rfl⟩ := letter_append_inl.1 hy
      exact ⟨s(x, y), mk_mem_chords.2 ⟨fun h => hne (h ▸ rfl), b, hx', hy'⟩, rfl⟩
    · rintro ⟨d, hd, h⟩
      induction d using Sym2.ind with
      | _ x' y' =>
        obtain ⟨hne, b, hx, hy⟩ := mk_mem_chords.1 hd
        have hx := letter_append_inl (u := u).2 ⟨x', hx, rfl⟩
        have hy := letter_append_inl (u := u).2 ⟨y', hy, rfl⟩
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hinj.ne hne, b, hx, hy⟩, ⟨hinj.ne hne.symm, b, hy, hx⟩]

/-- The number of ends on a strand of the diagram of a family of words. -/
theorem count_ofRaw_chords {w : ι → List α}
    (h : ∀ z a, letter w z = some a → ∑ i, (w i).count a = 2) (i : ι) :
    (ofRaw (chords w)).count i = (w i).length := by
  refine eq_of_forall_lt_iff fun k => ?_
  rw [← mem_points_iff, chords_ofRaw h, points_chords h, mem_ends]
  simp [letter, ← Option.isSome_iff_exists]

/-- **Stacking agrees.** -/
theorem toDiagram_stack (D : ChordDiagram (Skeleton.strands m) n)
    (D' : ChordDiagram (Skeleton.strands m) k) :
    toDiagram (D.stack D') = toDiagram D * toDiagram D' := by
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  obtain ⟨w', rfl⟩ := ChordDiagram.mk_surjective D'
  refine ext_chords ?_
  rw [ChordDiagram.stack_mk, toDiagram_diagram, chords_mul, toDiagram_mk, toDiagram_mk]
  have hcount (i : Fin m) : (wordDiagram w').count i = (w'.word (.inr i)).length :=
    count_ofRaw_chords (fun _ a _ => count_word w' a) i
  simp only [chords_wordDiagram, hcount]
  exact chords_append _ _

end Published3.Links.StrandWord
