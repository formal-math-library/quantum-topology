import Canon.Other.Proofs.FiniteType.ChordAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.LiftEnds
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Operations on chord diagrams on strands

Diagrams on strands are moved along maps between the sets of strands: forwards along an
injection, adding strands without chords and permuting strands, and backwards along any map,
replacing each strand by the strands over it and summing over all lifts of the chord ends.
Strand deletion and strand doubling are special cases of the latter.
-/

noncomputable section

namespace Canon.FiniteType

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] {R : Type*}
  [CommRing R] {m m' n i j : ℕ}

namespace ChordWord

/-- The words of `w` carried by the strands in the image of `ι`, the other strands empty. -/
def extendWord (ι : Fin m ↪ Fin m') (w : (Skeleton.strands m).Component → List α) :
    (Skeleton.strands m').Component → List α :=
  Sum.elim (fun c => c.elim0) (Function.extend ι (fun s => w (.inr s)) fun _ => [])

/-- The chord word with the strands moved along `ι` and bare strands added. -/
def extendStrands (ι : Fin m ↪ Fin m') (w : ChordWord (Skeleton.strands m) α) :
    ChordWord (Skeleton.strands m') α where
  word := extendWord ι w.word
  count_eq_two a := by
    rw [← w.count_eq_two a, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))
      fun k _ hk => ?_).symm.trans (by simp [extendWord, ι.injective.extend_apply])
    have : ¬∃ s, ι s = k := fun ⟨s, hs⟩ => hk (hs ▸ Finset.mem_map_of_mem ι (Finset.mem_univ s))
    simp [extendWord, Function.extend_apply' _ _ _ this]

/-- The chord ends of a diagram on strands, each tagged by its strand, listed strand by strand. -/
def ends (w : (Skeleton.strands m).Component → List α) : List (Fin m × α) :=
  (List.finRange m).flatMap fun s => (w (.inr s)).map fun a => (s, a)

/-- All lifts of the chord ends along a map of strands: each end on a strand goes to one of the
strands over it, the order along each strand being kept. -/
def lifts (f : Fin m' → Fin m) (w : (Skeleton.strands m).Component → List α) :
    Multiset ((Skeleton.strands m').Component → List α) :=
  (liftEnds f (ends w)).map fun v => Sum.elim (fun c => c.elim0) v

omit [Fintype α] in
theorem count_lifts {f : Fin m' → Fin m} {w : (Skeleton.strands m).Component → List α}
    {v : (Skeleton.strands m').Component → List α} (hv : v ∈ lifts f w) (a : α) :
    ∑ c, (v c).count a = ∑ c, (w c).count a := by
  obtain ⟨v, hv', rfl⟩ := Multiset.mem_map.1 hv
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Sum.elim_inr,
    count_liftEnds hv' a, ends]
  rw [List.map_flatMap, List.count_flatMap]
  simp [Function.comp_def, Fin.sum_univ_def, List.map_map]

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
theorem lifts_map (f : Fin m' → Fin m) (e : α → β) (w : (Skeleton.strands m).Component → List α) :
    lifts f (fun c => (w c).map e) = (lifts f w).map fun v c => (v c).map e := by
  have : ends (fun c => (w c).map e) = (ends w).map fun p => (p.1, e p.2) := by
    simp [ends, List.map_flatMap, List.map_map, Function.comp_def]
  rw [lifts, lifts, this, liftEnds_map, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ => funext fun c => ?_
  rcases c with c | c
  · exact c.elim0
  · rfl

end ChordWord

namespace ChordDiagram

open ChordWord

/-- The diagram with its strands moved along the injection `ι`, the other strands bare. -/
def extendStrands (ι : Fin m ↪ Fin m') (D : ChordDiagram (Skeleton.strands m) n) :
    ChordDiagram (Skeleton.strands m') n :=
  Quotient.liftOn D (fun w => ChordDiagram.mk (w.extendStrands ι))
    fun w w' ⟨e, h⟩ => ChordDiagram.mk_eq_mk.2 ⟨e, fun c => .of_eq (by
      rcases c with c | c
      · exact c.elim0
      · by_cases hc : ∃ s, ι s = c
        · obtain ⟨s, rfl⟩ := hc
          simpa [ChordWord.extendStrands, extendWord, ι.injective.extend_apply,
            Skeleton.SameOrder] using h (.inr s)
        · simp [ChordWord.extendStrands, extendWord, Function.extend_apply' _ _ _ hc])⟩

theorem extendStrands_mk (ι : Fin m ↪ Fin m') (w : ChordWord (Skeleton.strands m) (Fin n)) :
    (mk w).extendStrands ι = mk (w.extendStrands ι) := rfl

/-- The sum of the classes of all lifts of the diagram along the map `f` of strands. -/
def pullSum (R : Type*) [CommRing R] (f : Fin m' → Fin m)
    (D : ChordDiagram (Skeleton.strands m) n) : FramedChordSpace R (Skeleton.strands m') n :=
  Quotient.liftOn D
    (fun w => ((lifts f w.word).pmap (fun v hv => FramedChordSpace.ofDiagram R (.mk ⟨v, hv⟩))
      fun v hv a => (count_lifts hv a).trans (w.count_eq_two a)).sum)
    fun w w' ⟨e, h⟩ => by
      simp only [← classOf_word_fin, Multiset.pmap_eq_map]
      rw [← show (fun c => (w.word c).map e) = w'.word from funext fun c => by
        rcases c with c | c
        · exact c.elim0
        · simpa [Skeleton.SameOrder] using h (.inr c), lifts_map, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun v _ =>
        classOf_congr e fun c => .refl _)

theorem pullSum_mk (f : Fin m' → Fin m) (w : ChordWord (Skeleton.strands m) (Fin n)) :
    (mk w).pullSum R f = ((lifts f w.word).map (classOf R n)).sum := by
  rw [← Multiset.pmap_eq_map (p := fun v => ∀ a, ∑ c, (v c).count a = 2) (H := fun v hv a =>
    (count_lifts hv a).trans (w.count_eq_two a))]
  exact congrArg _ (Multiset.pmap_congr _ fun v _ hv _ => (classOf_word_fin ⟨v, hv⟩).symm)

end ChordDiagram

namespace FramedChordSpace

open ChordWord

theorem satisfiesFourTerm_extendStrands (ι : Fin m ↪ Fin m') :
    SatisfiesFourTerm fun D : ChordDiagram (Skeleton.strands m) n =>
      ofDiagram R (D.extendStrands ι) := fun T => by
  refine (T.sum_fixedEnds (fun D => ofDiagram R (D.extendStrands ι))
    (fun v => classOf R n (extendWord ι v))
    fun w => classOf_word_fin (w.extendStrands ι)).trans ?_
  have hcount : ∀ b, ∑ c, (extendWord ι T.word c).count b = ∑ c, (T.word c).count b := by
    intro b
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))
      fun k _ hk => ?_).symm.trans (by simp [extendWord, ι.injective.extend_apply])
    have : ¬∃ s, ι s = k := fun ⟨s, hs⟩ =>
      hk (hs ▸ Finset.mem_map_of_mem ι (Finset.mem_univ s))
    simp [extendWord, Function.extend_apply' _ _ _ this]
  refine Eq.trans ?_ (sum_travel_classOf_eq_zero (R := R) (extendWord ι T.word) T.fixedChord
    T.movingChord T.fixedChord_ne_movingChord (Fintype.card_fin n) fun b => by
      rw [hcount, T.count_eq])
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))
    fun k _ hk => ?_)
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show extendWord ι T.word (.inr (ι s)) = T.word (.inr s) by
      simp [extendWord, ι.injective.extend_apply]]
    refine congrArg _ (funext fun r => congrArg _ (funext fun c => ?_))
    rcases c with c | c
    · exact c.elim0
    by_cases hc : ∃ t, ι t = c
    · obtain ⟨t, rfl⟩ := hc
      by_cases hts : t = s
      · subst hts; simp [extendWord, ι.injective.extend_apply]
      · simp [extendWord, ι.injective.extend_apply, hts, ι.injective.ne hts]
    · have : c ≠ ι s := fun h => hc ⟨s, h.symm⟩
      simp [extendWord, Function.extend_apply' _ _ _ hc, this]
  · have : ¬∃ s, ι s = k := fun ⟨s, hs⟩ =>
      hk (hs ▸ Finset.mem_map_of_mem ι (Finset.mem_univ s))
    rw [show extendWord ι T.word (.inr k) = [] by
      simp [extendWord, Function.extend_apply' _ _ _ this]]
    rfl

/-- Strands moved along an injection `ι`: strand `s` becomes strand `ι s` with its chords, and
the strands outside the image are bare. For a permutation this is conjugation by the permuting
diagram that joins the bottom of place `s` to the top of place `ι s`; for the shifts it is
`id ⊗ D` and `D ⊗ id`.


-/
def extendStrands (ι : Fin m ↪ Fin m') :
    FramedChordSpace R (Skeleton.strands m) n →ₗ[R] FramedChordSpace R (Skeleton.strands m') n :=
  lift (fun D => ofDiagram R (D.extendStrands ι)) (satisfiesFourTerm_extendStrands ι)

@[simp] theorem extendStrands_ofDiagram (ι : Fin m ↪ Fin m')
    (D : ChordDiagram (Skeleton.strands m) n) :
    extendStrands ι (ofDiagram R D) = ofDiagram R (D.extendStrands ι) :=
  lift_ofDiagram _ _ _

theorem satisfiesFourTerm_pullSum (f : Fin m' → Fin m) :
    SatisfiesFourTerm fun D : ChordDiagram (Skeleton.strands m) n => D.pullSum R f := fun T => by
  refine (T.sum_fixedEnds (fun D => D.pullSum R f) (fun v => ((lifts f v).map (classOf R n)).sum)
    fun w => (ChordDiagram.pullSum_mk f w).symm).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, lifts, Multiset.map_map,
    Function.comp_def]
  refine Eq.trans ?_ (Multiset.sum_eq_zero (s := (liftEnds f (ends T.word)).map fun v =>
    ∑ c, travel T.fixedChord T.movingChord (v c) fun r =>
      classOf R n (Sum.elim (fun c => c.elim0) (Function.update v c r))) fun x hx => ?_)
  · have key := travelEnds_liftEnds (f := f) T.fixedChord T.movingChord (ends T.word)
      fun x : Fin m' → List (Fin n) => classOf R n
        (Sum.elim (fun c => c.elim0) x : (Skeleton.strands m').Component → List (Fin n))
    refine Eq.trans ?_ key
    rw [ends, travelEnds_flatMap (List.nodup_finRange m), Fin.sum_univ_def]
    refine congrArg List.sum (List.map_congr_left fun s _ => congrArg _ (funext fun r => ?_))
    refine congrArg (fun L => Multiset.sum (Multiset.map _ (liftEnds f L))) ?_
    refine List.flatMap_congr fun t _ => ?_
    by_cases hts : t = s <;> simp [hts]
  · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hx
    refine Eq.trans ?_ (sum_travel_classOf_eq_zero (R := R)
      (Sum.elim (fun c => c.elim0) v : (Skeleton.strands m').Component → _) T.fixedChord
      T.movingChord T.fixedChord_ne_movingChord (Fintype.card_fin n) fun b => by
        rw [count_lifts (Multiset.mem_map_of_mem _ hv) b, T.count_eq])
    rw [Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Sum.elim_inr]
    refine Finset.sum_congr rfl fun s _ => congrArg _ (funext fun r => congrArg _ ?_)
    funext c
    rcases c with c | c
    · exact c.elim0
    by_cases hcs : c = s <;> simp [hcs]

/-- The pull-back of a diagram along a map `f` of strands: each strand `s` is replaced by the
strands `j` with `f j = s`, numbered as they stand, and one sums over all lifts of the chord
ends to them. A strand with nothing over it kills every diagram with an end on it.


-/
def pullStrands (f : Fin m' → Fin m) :
    FramedChordSpace R (Skeleton.strands m) n →ₗ[R] FramedChordSpace R (Skeleton.strands m') n :=
  lift (fun D => D.pullSum R f) (satisfiesFourTerm_pullSum f)

@[simp] theorem pullStrands_ofDiagram (f : Fin m' → Fin m)
    (D : ChordDiagram (Skeleton.strands m) n) :
    pullStrands f (ofDiagram R D) = D.pullSum R f :=
  lift_ofDiagram _ _ _

/-- Deletion `ε_i` of the strand `i`: a diagram with a chord end on that strand goes to zero, any
other loses the strand.



-/
def deleteStrand (i : Fin (m + 1)) :
    FramedChordSpace R (Skeleton.strands (m + 1)) n →ₗ[R]
      FramedChordSpace R (Skeleton.strands m) n :=
  pullStrands i.succAbove

/-- Doubling `Δ_i` of the strand `i`: it becomes the two neighbours `i` and `i + 1`, and one sums
over all ways to lift its chord ends to one of the two.



-/
def doubleStrand (i : Fin m) :
    FramedChordSpace R (Skeleton.strands m) n →ₗ[R]
      FramedChordSpace R (Skeleton.strands (m + 1)) n :=
  pullStrands i.predAbove

/-- The permutation of strands: the chords of strand `s` move to strand `σ s`. This is
conjugation `D ↦ σ D σ⁻¹` by the permuting diagram joining bottom point `s` to top point `σ s`.



-/
def permuteStrands (σ : Equiv.Perm (Fin m)) :
    FramedChordSpace R (Skeleton.strands m) n →ₗ[R] FramedChordSpace R (Skeleton.strands m) n :=
  extendStrands σ.toEmbedding

end FramedChordSpace

namespace FramedChordSpace

open ChordWord

theorem extendStrands_one (ι : Fin m ↪ Fin m') :
    extendStrands ι (one : FramedChordSpace R (Skeleton.strands m) 0) = one := by
  rw [one, extendStrands_ofDiagram, ChordDiagram.empty, ChordDiagram.extendStrands_mk]
  refine congrArg (ofDiagram R) (congrArg ChordDiagram.mk (ChordWord.ext (funext fun c => ?_)))
  rcases c with c | c
  · exact c.elim0
  · by_cases hc : ∃ s, ι s = c
    · obtain ⟨s, rfl⟩ := hc
      simp [ChordWord.extendStrands, extendWord, ChordWord.empty]
    · simp [ChordWord.extendStrands, extendWord, ChordWord.empty]

theorem extendStrands_stack (ι : Fin m ↪ Fin m') (a : FramedChordSpace R (Skeleton.strands m) i)
    (b : FramedChordSpace R (Skeleton.strands m) j) :
    extendStrands ι (stack a b) = stack (extendStrands ι a) (extendStrands ι b) := by
  induction a using induction_on with
  | diagram D =>
    induction b using induction_on with
    | diagram D' =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective D'
      simp only [stack_ofDiagram, extendStrands_ofDiagram, ChordDiagram.extendStrands_mk,
        ChordDiagram.stack_mk]
      rw [ChordWord.diagram, ChordDiagram.extendStrands_mk, ChordWord.diagram]
      refine congrArg (ofDiagram R) (congrArg ChordDiagram.mk (ChordWord.ext (funext fun c => ?_)))
      rcases c with c | c
      · exact c.elim0
      · by_cases hc : ∃ s, ι s = c
        · obtain ⟨s, rfl⟩ := hc
          simp [ChordWord.extendStrands, ChordWord.stack, extendWord, ι.injective.extend_apply]
        · simp [ChordWord.extendStrands, ChordWord.stack, extendWord,
            Function.extend_apply' _ _ _ hc]
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul r x hx => simp only [map_smul, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

theorem pullStrands_one (f : Fin m' → Fin m) :
    pullStrands f (one : FramedChordSpace R (Skeleton.strands m) 0) = one := by
  have h : lifts f (ChordWord.empty (Skeleton.strands m)).word =
      {(ChordWord.empty (Skeleton.strands m')).word} := by
    simp only [lifts, ends, ChordWord.empty, List.map_nil, List.flatMap_def, List.map_const',
      List.flatten_replicate_nil, liftEnds, Multiset.map_singleton, Multiset.singleton_inj]
    funext c
    rcases c with c | c
    · exact c.elim0
    · rfl
  rw [one, pullStrands_ofDiagram, ChordDiagram.empty, ChordDiagram.pullSum_mk, h]
  simp [classOf_word_fin, ← ChordDiagram.empty.eq_def, one]

theorem stack_multiset_sum {κ κ' : Type*} (A : Multiset κ) (B : Multiset κ')
    (F : κ → FramedChordSpace R (Skeleton.strands m) i)
    (G : κ' → FramedChordSpace R (Skeleton.strands m) j) :
    stack (A.map F).sum (B.map G).sum = (A.bind fun a => B.map fun b => stack (F a) (G b)).sum := by
  induction A using Multiset.induction with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, map_add, LinearMap.add_apply, ih,
      Multiset.cons_bind, Multiset.sum_add]
    rw [map_multiset_sum, Multiset.map_map]
    rfl

theorem stack_classOf {v : (Skeleton.strands m).Component → List (Fin i)}
    {v' : (Skeleton.strands m).Component → List (Fin j)}
    (hv : ∀ a, ∑ c, (v c).count a = 2) (hv' : ∀ a, ∑ c, (v' c).count a = 2) :
    stack (classOf R i v) (classOf R j v') =
      classOf R (i + j) fun c => (v' c).map .inr ++ (v c).map (.inl : Fin i → Fin i ⊕ Fin j) := by
  rw [classOf_word_fin ⟨v, hv⟩, classOf_word_fin ⟨v', hv'⟩, stack_ofDiagram]
  exact (classOf_word _ _).symm

theorem pullStrands_stack (f : Fin m' → Fin m) (a : FramedChordSpace R (Skeleton.strands m) i)
    (b : FramedChordSpace R (Skeleton.strands m) j) :
    pullStrands f (stack a b) = stack (pullStrands f a) (pullStrands f b) := by
  induction a using induction_on with
  | diagram D =>
    induction b using induction_on with
    | diagram D' =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective D'
      let e : Fin i ⊕ Fin j ≃ Fin (i + j) := Fintype.equivFinOfCardEq (by simp)
      simp only [stack_ofDiagram, ChordDiagram.stack_mk, ChordWord.diagram, pullStrands_ofDiagram,
        ChordDiagram.pullSum_mk]
      rw [show ((u.stack v).relabel e).word =
        fun c => ((v.word c).map (.inr : Fin j → Fin i ⊕ Fin j) ++
          (u.word c).map (.inl : Fin i → Fin i ⊕ Fin j)).map e from rfl, lifts_map,
        Multiset.map_map, stack_multiset_sum]
      have hsplit : ends (fun c => (v.word c).map (.inr : Fin j → Fin i ⊕ Fin j) ++
          (u.word c).map .inl) = (List.finRange m).flatMap fun s =>
            ((v.word (.inr s)).map (.inr : Fin j → Fin i ⊕ Fin j) ++
              (u.word (.inr s)).map (.inl : Fin i → Fin i ⊕ Fin j)).map fun x => (s, x) := rfl
      rw [lifts, hsplit, liftEnds_flatMap_append (List.nodup_finRange m), liftEnds_append,
        show (List.finRange m).flatMap (fun s => ((v.word (.inr s)).map
            (.inr : Fin j → Fin i ⊕ Fin j)).map fun a => (s, a)) =
          (ends v.word).map fun p => (p.1, (.inr p.2 : Fin i ⊕ Fin j)) by
          simp [ends, List.map_flatMap, List.map_map, Function.comp_def],
        show (List.finRange m).flatMap (fun s => ((u.word (.inr s)).map
            (.inl : Fin i → Fin i ⊕ Fin j)).map fun a => (s, a)) =
          (ends u.word).map fun p => (p.1, (.inl p.2 : Fin i ⊕ Fin j)) by
          simp [ends, List.map_flatMap, List.map_map, Function.comp_def],
        liftEnds_map, liftEnds_map]
      simp only [lifts, Multiset.map_map, Multiset.bind_map, Multiset.map_bind]
      refine congrArg _ (Multiset.bind_congr fun a ha => Multiset.map_congr rfl fun b hb => ?_)
      have hv : ∀ x, ∑ c, ((Sum.elim (fun c => c.elim0) a :
          (Skeleton.strands m').Component → List (Fin i)) c).count x = 2 := fun x =>
        (count_lifts (Multiset.mem_map_of_mem _ ha) x).trans (u.count_eq_two x)
      have hv' : ∀ x, ∑ c, ((Sum.elim (fun c => c.elim0) b :
          (Skeleton.strands m').Component → List (Fin j)) c).count x = 2 := fun x =>
        (count_lifts (Multiset.mem_map_of_mem _ hb) x).trans (v.count_eq_two x)
      simp only [Function.comp_apply]
      rw [stack_classOf hv hv']
      refine classOf_congr e.symm fun c => .of_eq ?_
      rcases c with c | c
      · exact c.elim0
      · simp [List.map_map, Function.comp_def]
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul r x hx => simp only [map_smul, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

end FramedChordSpace

namespace ChordSeries

open FramedChordSpace

/-- Moving strands along an injection, on series of chord diagrams. -/
def extendStrands (ι : Fin m ↪ Fin m') : ChordSeries R m →ₐ[R] ChordSeries R m' :=
  mapHom (fun _ => FramedChordSpace.extendStrands ι) (extendStrands_one ι)
    fun _ _ => extendStrands_stack ι

/-- Pulling back along a map of strands, on series of chord diagrams. -/
def pullStrands (f : Fin m' → Fin m) : ChordSeries R m →ₐ[R] ChordSeries R m' :=
  mapHom (fun _ => FramedChordSpace.pullStrands f) (pullStrands_one f)
    fun _ _ => pullStrands_stack f

/-- Deletion `ε_i` of a strand, on series of chord diagrams.



-/
def deleteStrand (i : Fin (m + 1)) : ChordSeries R (m + 1) →ₐ[R] ChordSeries R m :=
  pullStrands i.succAbove

/-- Doubling `Δ_i` of a strand, on series of chord diagrams.



-/
def doubleStrand (i : Fin m) : ChordSeries R m →ₐ[R] ChordSeries R (m + 1) :=
  pullStrands i.predAbove

/-- Permutation of strands on series: the chords of strand `s` move to strand `σ s`.



-/
def permuteStrands (σ : Equiv.Perm (Fin m)) : ChordSeries R m →ₐ[R] ChordSeries R m :=
  extendStrands σ.toEmbedding

@[simp] theorem component_extendStrands (ι : Fin m ↪ Fin m') (x : ChordSeries R m) (n : ℕ) :
    component R m' n (extendStrands ι x) =
      FramedChordSpace.extendStrands ι (component R m n x) :=
  component_mapHom _ _ _ x n

@[simp] theorem component_pullStrands (f : Fin m' → Fin m) (x : ChordSeries R m) (n : ℕ) :
    component R m' n (pullStrands f x) =
      FramedChordSpace.pullStrands f (component R m n x) :=
  component_mapHom _ _ _ x n

end ChordSeries

end Canon.FiniteType
