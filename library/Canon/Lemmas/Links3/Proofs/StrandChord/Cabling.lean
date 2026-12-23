import Canon.Lemmas.Links3.Proofs.StrandChord.ChordLifts
import Canon.Lemmas.Links3.Proofs.StrandChord.ChordSeries
import Canon.Lemmas.StrandChord.GluePull
import Canon.StrandChord.StrandDoubling

/-!
# The two kinds of operations on the strands of chord diagrams

Pulling chord diagrams back along a map of strands is the official cabling; hence the doublings, the
deletions and the permutations of strands agree with the official ones, on the spaces of chord
diagrams and on series.

## Main results

* `Published3.Links.StrandWord.officialClass_pullStrands`: pulling back is the official cabling.
* `Published3.Links.StrandWord.seriesEquiv_pullStrands`: the same for series.
-/

namespace Published3.Links.StrandWord

open Finset StrandChord StrandChord.Diagram Canon.FiniteType

variable {R : Type*} [CommRing R] {m m' n : ℕ}

/-- The official class of a family of words in which every name occurs twice. -/
theorem officialClass_classOf {v : (Skeleton.strands m).Component → List (Fin n)}
    (h : ∀ a, ∑ c, (v c).count a = 2) : officialClass R m n (ChordWord.classOf R n v) =
      ChordAlgebra.of R (Fin m) (ofRaw (chords fun i => v (.inr i))) := by
  rw [ChordWord.classOf_word_fin ⟨v, h⟩, officialClass_ofDiagram]
  rfl

/-- **Pulling back along a map of strands is the official cabling.** -/
theorem officialClass_pullStrands (f : Fin m' → Fin m)
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    officialClass R m' n (FramedChordSpace.pullStrands f x) =
      ChordAlgebra.pull R (fun i => some (f i)) (officialClass R m n x) := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [FramedChordSpace.pullStrands_ofDiagram, ChordDiagram.pullSum_mk, officialClass_ofDiagram,
      ChordAlgebra.pull_of, toDiagram_mk, ← map_lifts, map_multiset_sum, Multiset.map_map,
      Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun v hv =>
      officialClass_classOf fun a => (ChordWord.count_lifts hv a).trans (w.count_eq_two a))
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- **Doubling a strand is the official doubling.** -/
theorem officialClass_doubleStrand (i : Fin m) (x : FramedChordSpace R (Skeleton.strands m) n) :
    officialClass R (m + 1) n (FramedChordSpace.doubleStrand i x) =
      ChordAlgebra.double R i (officialClass R m n x) :=
  officialClass_pullStrands _ x

/-- The chords of a chord word whose strands are moved along an injection. -/
theorem chords_extendWord (e : Fin m ↪ Fin m') (w : ChordWord (Skeleton.strands m) (Fin n)) :
    chords (fun i => (w.extendStrands e).word (.inr i)) =
      (chords fun i => w.word (.inr i)).image (Sym2.map (Prod.map e id)) := by
  refine chords_eq_image (l := letter fun i => w.word (.inr i))
    (e.injective.prodMap Function.injective_id).injOn (fun z b => ?_) fun _ _ => mk_mem_chords
  obtain ⟨j, k⟩ := z
  by_cases h : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := h
    simp [letter, ChordWord.extendStrands, ChordWord.extendWord, e.injective.extend_apply]
  · simp only [letter, ChordWord.extendStrands, ChordWord.extendWord, Sum.elim_inr,
      Function.extend_apply' _ _ _ h, List.getElem?_nil, reduceCtorEq, false_iff]
    rintro ⟨z, -, hz⟩
    exact h ⟨z.1, congrArg Prod.fst hz⟩

/-- **Moving the strands along an injection is the official cabling** along its partial inverse. -/
theorem officialClass_extendStrands (e : Fin m ↪ Fin m') {f : Fin m' → Option (Fin m)}
    (hf : ∀ j i, f j = some i ↔ e i = j) (x : FramedChordSpace R (Skeleton.strands m) n) :
    officialClass R m' n (FramedChordSpace.extendStrands e x) =
      ChordAlgebra.pull R f (officialClass R m n x) := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [FramedChordSpace.extendStrands_ofDiagram, ChordDiagram.extendStrands_mk,
      officialClass_ofDiagram, officialClass_ofDiagram, toDiagram_mk, toDiagram_mk, wordDiagram,
      chords_extendWord, ChordAlgebra.pull_of, Diagram.lifts, rawLifts_of_injective hf,
      chords_wordDiagram]
    simp
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- **Pulling series back along a map of strands is the official cabling.** -/
theorem seriesEquiv_pullStrands (f : Fin m' → Fin m) (x : ChordSeries R m) :
    seriesEquiv R m' (ChordSeries.pullStrands f x) =
      CompletedChordAlgebra.pull R (fun i => some (f i)) (seriesEquiv R m x) := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_seriesEquiv, ChordSeries.component_pullStrands, officialClass_pullStrands,
    CompletedChordAlgebra.pull, GradedCompletion.component_map, component_seriesEquiv]

/-- **Doubling a strand of series is the official doubling.** -/
theorem seriesEquiv_doubleStrand (i : Fin m) (x : ChordSeries R m) :
    seriesEquiv R (m + 1) (ChordSeries.doubleStrand i x) =
      CompletedChordAlgebra.double R i (seriesEquiv R m x) :=
  seriesEquiv_pullStrands _ x

/-- **Deleting a strand of series is the official deletion.** -/
theorem seriesEquiv_deleteStrand (i : Fin (m + 1)) (x : ChordSeries R (m + 1)) :
    seriesEquiv R m (ChordSeries.deleteStrand i x) =
      CompletedChordAlgebra.delete R i (seriesEquiv R (m + 1) x) :=
  seriesEquiv_pullStrands _ x

/-- **Moving the strands of series along an injection is the official cabling** along its partial
inverse. -/
theorem seriesEquiv_extendStrands (e : Fin m ↪ Fin m') {f : Fin m' → Option (Fin m)}
    (hf : ∀ j i, f j = some i ↔ e i = j) (x : ChordSeries R m) :
    seriesEquiv R m' (ChordSeries.extendStrands e x) =
      CompletedChordAlgebra.pull R f (seriesEquiv R m x) := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_seriesEquiv, ChordSeries.component_extendStrands, officialClass_extendStrands e hf,
    CompletedChordAlgebra.pull, GradedCompletion.component_map, component_seriesEquiv]

/-- **Permuting the strands of series is the official permutation.** -/
theorem seriesEquiv_permuteStrands (σ : Equiv.Perm (Fin m)) (x : ChordSeries R m) :
    seriesEquiv R m (ChordSeries.permuteStrands σ x) =
      CompletedChordAlgebra.permute R σ (seriesEquiv R m x) :=
  seriesEquiv_extendStrands _
    (fun _ _ => Option.some_inj.trans (σ.symm_apply_eq.trans eq_comm)) x

end Published3.Links.StrandWord
