import Canon.Other.Proofs.FiniteType.SingleChord
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.ThreeStrandWeight

/-!
# Small weight systems on strands

The number of chords joining two given strands, in order one, with its behaviour under the
operations on strands, and the weight on three strands in order two as a linear map.
-/

noncomputable section

namespace Canon.FiniteType

open ChordWord FramedChordSpace

variable {K : Type*} [CommRing K] {m : ℕ}

theorem ofDiagram_eq_of_word {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    (W : FramedChordSpace K (Skeleton.strands m) n →ₗ[K] M)
    (F : ((Skeleton.strands m).Component → List (Fin n)) → M)
    (hF : ∀ w, W (ofDiagram K (.mk w)) = F w.word)
    (v : (Skeleton.strands m).Component → List (Fin n)) (hv : ∀ a, ∑ c, (v c).count a = 2) :
    W (classOf K n v) = F v := by
  rw [classOf_word_fin ⟨v, hv⟩, hF]

/-- In order one: one if the chord has its ends on the strands `i` and `j`, zero otherwise. -/
def joins (i j : Fin m) (v : (Skeleton.strands m).Component → List (Fin 1)) : K :=
  if ∀ s, (v (.inr s)).length = (if s = i then 1 else 0) + if s = j then 1 else 0 then 1 else 0

theorem joins_congr (i j : Fin m) {w w' : ChordWord (Skeleton.strands m) (Fin 1)}
    (h : w.Equivalent w') : (joins i j w.word : K) = joins i j w'.word := by
  obtain ⟨e, he⟩ := h
  have hlen : ∀ s, (w'.word (.inr s)).length = (w.word (.inr s)).length := fun s => by
    have := (he (.inr s)).perm.length_eq
    simpa using this.symm
  simp [joins, hlen]

theorem satisfiesFourTerm_of_order_one {M : Type*} [AddCommGroup M]
    (f : ChordDiagram (Skeleton.strands m) 1 → M) : SatisfiesFourTerm f := fun T =>
  absurd (Subsingleton.elim _ _) T.fixedChord_ne_movingChord

/-- The number of chords joining the strands `i` and `j`, in order one. -/
def joinWeight (i j : Fin m) : FramedChordSpace K (Skeleton.strands m) 1 →ₗ[K] K :=
  lift (fun D => Quotient.liftOn D (fun w => joins i j w.word) fun _ _ => joins_congr i j)
    (satisfiesFourTerm_of_order_one _)

theorem joinWeight_singleChord (i j k l : Fin m) :
    joinWeight (K := K) i j (ofDiagram K (.mk (ChordWord.singleChord k l))) =
      if ∀ s, ((if s = k then 1 else 0) + if s = l then 1 else 0) =
        ((if s = i then 1 else 0) + if s = j then 1 else 0 : ℕ) then 1 else 0 := by
  rw [joinWeight, lift_ofDiagram]
  show joins i j (ChordWord.singleChord k l).word = _
  simp [joins, ChordWord.singleChord, apply_ite List.length]

/-- The weight of order two on three strands, with values in `K`. -/
def triangleWeight : FramedChordSpace K (Skeleton.strands 3) 2 →ₗ[K] K :=
  lift (fun D => (ThreeStrands.weight D : K)) fun T => by
    simpa using congrArg (Int.cast : ℤ → K) (ThreeStrands.satisfiesFourTerm_weight T)

/-- The words of two single chords stacked, the first one on top. -/
def stackedWords (i j k l : Fin 3) : Fin 3 → List (Fin 2) := fun s =>
  (((ChordWord.singleChord i j).stack (ChordWord.singleChord k l)).relabel finSumFinEquiv).word
    (.inr s)

theorem triangleWeight_stack (i j k l : Fin 3) :
    triangleWeight (K := K) (stack (ofDiagram K (.mk (ChordWord.singleChord i j)))
        (ofDiagram K (.mk (ChordWord.singleChord k l)))) =
      (ThreeStrands.signOf (stackedWords i j k l) : K) := by
  rw [stack_ofDiagram]
  refine (lift_ofDiagram _ _ _).trans ?_
  rw [ChordDiagram.stack_mk, ChordWord.diagram_eq_mk _ _ finSumFinEquiv, ThreeStrands.weight_mk]
  rfl

variable {n : ℕ}

theorem FramedChordSpace.extendStrands_singleChord (ι : Fin m ↪ Fin n) (i j : Fin m) :
    FramedChordSpace.extendStrands ι (ofDiagram K (.mk (ChordWord.singleChord i j))) =
      ofDiagram K (.mk (ChordWord.singleChord (ι i) (ι j))) := by
  rw [extendStrands_ofDiagram, ChordDiagram.extendStrands_mk]
  refine congrArg _ (congrArg _ (ChordWord.ext (funext fun c => ?_)))
  rcases c with c | c
  · exact c.elim0
  · by_cases hc : ∃ s, ι s = c
    · obtain ⟨s, rfl⟩ := hc
      simp [ChordWord.extendStrands, extendWord, ChordWord.singleChord, ι.injective.extend_apply,
        ι.injective.eq_iff]
    · have hci : c ≠ ι i := fun e => hc ⟨i, e.symm⟩
      have hcj : c ≠ ι j := fun e => hc ⟨j, e.symm⟩
      simp [ChordWord.extendStrands, extendWord, ChordWord.singleChord,
        Function.extend_apply' _ _ _ hc, hci, hcj]

theorem component_zero_extendStrands {x : ChordSeries K m} (hx : GradedCompletion.component 0 x = 1)
    (ι : Fin m ↪ Fin n) : GradedCompletion.component 0 (ChordSeries.extendStrands ι x) = 1 := by
  rw [← ChordSeries.lof_component, ChordSeries.component_extendStrands, ChordSeries.component,
    LinearMap.comp_apply, hx, show DirectSum.component K ℕ _ 0 (1 : ChordSum K m) =
      FramedChordSpace.one from DirectSum.component.lof_self K
        (M := FramedChordSpace K (Skeleton.strands m)) 0 FramedChordSpace.one,
    FramedChordSpace.extendStrands_one]
  rfl

theorem component_zero_pullStrands {x : ChordSeries K m} (hx : GradedCompletion.component 0 x = 1)
    (g : Fin n → Fin m) : GradedCompletion.component 0 (ChordSeries.pullStrands g x) = 1 := by
  rw [← ChordSeries.lof_component, ChordSeries.component_pullStrands, ChordSeries.component,
    LinearMap.comp_apply, hx, show DirectSum.component K ℕ _ 0 (1 : ChordSum K m) =
      FramedChordSpace.one from DirectSum.component.lof_self K
        (M := FramedChordSpace K (Skeleton.strands m)) 0 FramedChordSpace.one,
    FramedChordSpace.pullStrands_one]
  rfl

theorem joinWeight_pullStrands (g : Fin n → Fin m) (i j : Fin n) (a b : Fin m) :
    joinWeight i j (FramedChordSpace.pullStrands g
        (FramedChordSpace.ofDiagram K (.mk (ChordWord.singleChord a b)))) =
      ((ChordWord.lifts g (ChordWord.singleChord a b).word).map (joins i j)).sum := by
  rw [FramedChordSpace.pullStrands_ofDiagram, ChordDiagram.pullSum_mk, map_multiset_sum,
    Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun v hv => ?_)
  refine ofDiagram_eq_of_word (M := K) (joinWeight i j) (joins i j) (fun w => ?_) v fun c =>
    (ChordWord.count_lifts hv c).trans ((ChordWord.singleChord a b).count_eq_two c)
  rw [joinWeight, FramedChordSpace.lift_ofDiagram]
  rfl

end Canon.FiniteType
