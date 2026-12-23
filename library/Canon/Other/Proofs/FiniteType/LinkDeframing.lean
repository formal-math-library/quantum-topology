import Canon.Other.Proofs.FiniteType.ChordSpace
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.KinkBlocks

/-!
# Deframing chord diagrams on several circles

The embedding of unframed into framed chord diagrams on any skeleton: in the class of a diagram,
every set of chords with both ends on one component is traded for kinks on their components, with
sign. On one circle it is the deframing projector of the algebra of chord diagrams.
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {X : Skeleton} {n : ℕ} {α β : Type*} [DecidableEq α]
  [DecidableEq β] [Fintype α] [Fintype β]

attribute [local instance 2000] instBEqOfDecidableEq

namespace ChordWord

/-- The chords with both ends on one component. -/
def selfChords (w : X.Component → List α) : Finset α :=
  Finset.univ.filter fun a => ∃ d, (w d).count a = 2

/-- The words with the chords in `J` taken out and put back as kinks at the end of the component
on which they stood. -/
def shrink (J : Finset α) (w : X.Component → List α) (d : X.Component) : List α :=
  (w d).filter (· ∉ J) ++ kinks (J.filter (· ∈ w d)).toList

/-- The term of the deframing that shrinks the chords in `J`: zero unless all of them have both
ends on one component. -/
def shrinkTerm (R : Type*) [CommRing R] (n : ℕ) (J : Finset α) (w : X.Component → List α) :
    FramedChordSpace R X n :=
  if J ⊆ selfChords w then (-1 : R) ^ J.card • classOf R n (shrink J w) else 0

/-- Shrinking keeps every chord with two ends. -/
theorem count_shrink {J : Finset α} {w : X.Component → List α} (h : J ⊆ selfChords w)
    (hw : ∀ b ∈ J, ∑ d, (w d).count b = 2) (b : α) :
    ∑ d, (shrink J w d).count b = ∑ d, (w d).count b := by
  by_cases hb : b ∈ J
  · obtain ⟨c, hc⟩ := (Finset.mem_filter.1 (h hb)).2
    have hz : ∀ d, d ≠ c → b ∉ w d := fun d hd hm => by
      have := hw b hb
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hc] at this
      have := Finset.single_le_sum (f := fun d => (w d).count b) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨hd, Finset.mem_univ d⟩)
      have := List.count_pos_iff.2 hm
      omega
    have hmem : b ∈ w c := List.count_pos_iff.1 (by omega)
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [shrink, List.count_append, count_kinks,
      List.count_eq_zero.2 (fun h' => by simpa [hb] using (List.mem_filter.1 h').2)]
    by_cases hd : d = c
    · subst hd
      rw [List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp [hb, hmem]), hc]
    · simp [List.count_eq_zero.2, hz d hd]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [shrink, List.count_append, count_kinks, List.count_filter (by simp [hb]),
      List.count_eq_zero.2 (fun h' => hb (Finset.mem_filter.1 (Finset.mem_toList.1 h')).1)]
    simp

/-- Equal orders give equal shrunk terms. -/
theorem shrinkTerm_congr (hn : Fintype.card α = n) {J : Finset α}
    {w w' : X.Component → List α} (hp : ∀ d, (w d).Perm (w' d))
    (ho : ∀ d, X.SameOrder d ((w d).filter (· ∉ J)) ((w' d).filter (· ∉ J)))
    (hw : ∀ b, ∑ d, (w d).count b = 2) : shrinkTerm R n J w = shrinkTerm R n J w' := by
  have hs : selfChords w' = selfChords w :=
    Finset.filter_congr fun a _ => by simp only [(hp _).count_eq]
  unfold shrinkTerm
  rw [hs]
  split_ifs with h
  · refine congrArg _ (classOf_kinks_congr hn ho (fun d => ?_) fun b => ?_)
    · rw [Finset.filter_congr fun a _ => (hp d).mem_iff]
    · exact (count_shrink h (fun b _ => hw b) b).trans (hw b)
  · rfl

/-- Self chords, renamed. -/
theorem selfChords_map (e : α ≃ β) (w : X.Component → List α) :
    selfChords (fun d => (w d).map e) = (selfChords w).map e.toEmbedding := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  simp [selfChords, count_map e.injective]

/-- Shrunk terms do not depend on names. -/
theorem shrinkTerm_map (e : α ≃ β) (hn : Fintype.card α = n) (J : Finset α)
    {w : X.Component → List α} (hw : ∀ b, ∑ d, (w d).count b = 2) :
    shrinkTerm R n J w = shrinkTerm R n (J.map e.toEmbedding) fun d => (w d).map e := by
  unfold shrinkTerm
  rw [selfChords_map, Finset.card_map]
  simp only [Finset.map_subset_map]
  split_ifs with h
  · refine congrArg _ ?_
    have hperm : ∀ d, ((J.filter (· ∈ w d)).toList.map e).Perm
        ((J.map e.toEmbedding).filter (· ∈ (w d).map e)).toList := fun d => by
      refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map e.injective)
        (Finset.nodup_toList _)).2 fun b => ?_
      obtain ⟨a, rfl⟩ := e.surjective b
      simp
    refine (classOf_congr e fun d => .of_eq ?_).trans
      (classOf_kinks_congr ((Fintype.card_congr e).symm.trans hn)
        (u := fun d => ((w d).map e).filter (· ∉ J.map e.toEmbedding))
        (fun d => .refl _) hperm fun b => ?_)
    · rw [shrink, List.map_append, map_kinks, List.filter_map]
      simp [Function.comp_def]
    · obtain ⟨a, rfl⟩ := e.surjective b
      refine Eq.trans ?_ ((count_shrink h (fun b _ => hw b) a).trans (hw a))
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← map_kinks, List.filter_map, ← List.map_append, count_map e.injective, shrink]
      simp [Function.comp_def]
  · rfl

end ChordWord

namespace ChordDiagram

open ChordWord

/-- The deframing of a word: the sum of its shrinking terms over all sets of chords. -/
def deframeWord (R : Type*) [CommRing R] (w : ChordWord X (Fin n)) : FramedChordSpace R X n :=
  ∑ J : Finset (Fin n), shrinkTerm R n J w.word

/-- The deframing of a word depends only on the diagram. -/
theorem deframeWord_congr {w w' : ChordWord X (Fin n)} (h : w.Equivalent w') :
    deframeWord R w = deframeWord R w' := by
  obtain ⟨e, h⟩ := h
  refine Fintype.sum_equiv e.finsetCongr _ _ fun J => ?_
  rw [shrinkTerm_map e (Fintype.card_fin n) J w.count_eq_two, Equiv.finsetCongr_apply]
  refine shrinkTerm_congr (Fintype.card_fin n) (fun d => (h d).perm) (fun d => ?_)
    (w.relabel e).count_eq_two
  rcases d with d | d
  · exact isRotated_filter _ (h (.inl d))
  · exact congrArg _ (h (.inr d))

/-- The deframing of a diagram: the sum over the sets `J` of its chords with both ends on one
component of `(-1) ^ |J|` times the diagram with the chords in `J` shrunk to kinks. -/
def deframeOnComponents (R : Type*) [CommRing R] (D : ChordDiagram X n) :
    FramedChordSpace R X n :=
  Quotient.liftOn D (deframeWord R) fun _ _ h => deframeWord_congr h

/-- The deframing respects the four-term relation. -/
theorem satisfiesFourTerm_deframeOnComponents :
    SatisfiesFourTerm (deframeOnComponents R : ChordDiagram X n → _) := fun T => by
  rw [T.sum_fixedEnds (deframeOnComponents R) (fun w => ∑ J : Finset (Fin n), shrinkTerm R n J w)
    fun w => rfl]
  simp only [travel_finset_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun J _ => ?_
  set a := T.fixedChord
  set m := T.movingChord
  have ham : a ≠ m := T.fixedChord_ne_movingChord
  -- inserting the moving end anywhere gives a chord word
  have hins : ∀ d (l : List (Fin n)), l.Perm (m :: T.word d) →
      ∀ b, ∑ e, (Function.update T.word d l e).count b = 2 := fun d l hl b => by
    rw [sum_count_update, hl.count_eq, List.count_cons]
    have := (T.count_eq b : _ = if b = m then 1 else 2)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)] at this
    by_cases hb : b = m
    · subst hb
      rw [if_pos rfl] at this
      simp at this ⊢
      omega
    · rw [if_neg hb] at this
      simp [Ne.symm hb] at this ⊢
      omega
  by_cases hJ : a ∈ J ∨ m ∈ J
  · refine Finset.sum_eq_zero fun d _ => travel_eq_zero_of_swap fun u v e => ?_
    have hperm : (u ++ a :: m :: v).Perm (u ++ m :: a :: v) :=
      List.Perm.append_left u (List.Perm.swap m a v)
    refine shrinkTerm_congr (Fintype.card_fin n) (fun f => ?_) (fun f => .of_eq ?_)
      (hins d _ ?_)
    · by_cases hf : f = d
      · subst hf; simpa using hperm
      · simp [hf]
    · by_cases hf : f = d
      · subst hf
        rcases hJ with hJ | hJ <;> simp [List.filter_cons, hJ]
      · simp [hf]
    · rw [e]
      exact (List.Perm.append_left u (List.Perm.swap m a v)).trans List.perm_middle
  rw [not_or] at hJ
  by_cases hs : ∀ b ∈ J, ∃ d, (T.word d).count b = 2
  swap
  · refine Finset.sum_eq_zero fun d _ => travel_eq_zero_of_swap fun u v e => ?_
    have hzero : ∀ l : List (Fin n), l.Perm (m :: T.word d) →
        shrinkTerm R n J (Function.update T.word d l) = 0 := fun l hl => if_neg fun hsub => hs
      fun b hb => by
        obtain ⟨f, hf⟩ := (Finset.mem_filter.1 (hsub hb)).2
        refine ⟨f, ?_⟩
        have hbm : b ≠ m := fun h => hJ.2 (h ▸ hb)
        by_cases hfd : f = d
        · subst hfd
          simpa [hl.count_eq, hbm, Ne.symm hbm] using hf
        · simpa [hfd] using hf
    rw [hzero _ (e ▸ (List.Perm.append_left u (List.Perm.swap m a v)).trans List.perm_middle),
      hzero _ (e ▸ List.perm_middle)]
  set K : X.Component → List (Fin n) := fun d => kinks (J.filter (· ∈ T.word d)).toList
  have hK : ∀ b, b ∉ J → ∀ d, b ∉ K d := fun b hb d h => hb
    (Finset.mem_filter.1 (Finset.mem_toList.1 (mem_kinks.1 h))).1
  have hterm : ∀ d, ∀ i ≤ (T.word d).length,
      shrinkTerm R n J (Function.update T.word d ((T.word d).insertIdx i m)) =
        (-1 : R) ^ J.card • classOf R n (Function.update (shrink J T.word) d
          (((T.word d).insertIdx i m).filter (· ∉ J) ++ K d)) := fun d i hi => by
    have hperm := List.perm_insertIdx m (T.word d) hi
    refine (if_pos fun b hb => ?_).trans ?_
    rotate_left
    · refine congrArg _ (congrArg _ (funext fun f => ?_))
      by_cases hf : f = d
      · subst hf
        rw [shrink, Function.update_self, Function.update_self]
        refine congrArg _ (congrArg _ (congrArg _ (Finset.filter_congr fun b hb => ?_)))
        exact ⟨fun h => (List.mem_cons.1 (hperm.mem_iff.1 h)).resolve_left fun h' => hJ.2 (h' ▸ hb),
          fun h => hperm.mem_iff.2 (List.mem_cons_of_mem _ h)⟩
      · rw [Function.update_of_ne hf, shrink, shrink, Function.update_of_ne hf]
    · obtain ⟨f, hf⟩ := hs b hb
      refine Finset.mem_filter.2 ⟨Finset.mem_univ b, f, ?_⟩
      by_cases hfd : f = d
      · subst hfd
        simpa [hperm.count_eq, (fun h => hJ.2 (h ▸ hb) : b ≠ m),
          Ne.symm (fun h => hJ.2 (h ▸ hb) : b ≠ m)] using hf
      · simpa [hfd] using hf
  let ψ : FramedChordSpace R X n →+ FramedChordSpace R X n :=
    DistribSMul.toAddMonoidHom _ ((-1 : R) ^ J.card)
  have hfilt : ∀ d, shrink J T.word d = (T.word d).filter (· ∉ J) ++ K d := fun d => rfl
  refine (Finset.sum_congr rfl fun d _ => (travel_congr (g' := fun r => ψ (classOf R n (Function.update
    (shrink J T.word) d (r.filter (· ∉ J) ++ K d)))) (hterm d)).trans ?_).trans
    ((map_sum ψ _ _).symm.trans ((congrArg ψ (sum_travel_classOf_eq_zero (R := R)
      (shrink J T.word) a m ham (Fintype.card_fin n) fun b => ?_)).trans ψ.map_zero))
  · refine (travel_map_addHom ψ a m (T.word d) fun r =>
      classOf R n (Function.update (shrink J T.word) d (r.filter (· ∉ J) ++ K d))).trans ?_
    refine congrArg ψ ?_
    rw [travel_filter J hJ.1 hJ.2 _ fun r =>
      classOf R n (Function.update (shrink J T.word) d (r ++ K d)), hfilt d, travel_append,
      travel_eq_zero (hK a hJ.1 d), add_zero]
  · rw [← T.count_eq b]
    refine count_shrink (fun b' hb' => Finset.mem_filter.2 ⟨Finset.mem_univ _, hs b' hb'⟩)
      (fun b' hb' => ?_) b
    rw [T.count_eq, if_neg]
    rintro rfl
    exact hJ.2 hb'

/-- Shrinking an isolated chord besides others changes the sign only. -/
theorem shrinkTerm_insert {w : ChordWord X (Fin n)} {a : Fin n} {c : X.Component}
    {u v s : List (Fin n)} (hc : w.word c = u ++ [a] ++ v ++ [a] ++ s)
    (hv : ∀ b ∈ v, v.count b = 2) {J : Finset (Fin n)} (ha : a ∉ J) :
    shrinkTerm R n (insert a J) w.word = -shrinkTerm R n J w.word := by
  have h2 := w.count_eq_two a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hc] at h2
  simp only [List.count_append, List.count_singleton_self] at h2
  have hout : a ∉ u ∧ a ∉ v ∧ a ∉ s := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      (have := List.count_pos_iff.2 h; omega)
  have hoff : ∀ d, d ≠ c → a ∉ w.word d := fun d hd hm => by
    have := Finset.single_le_sum (f := fun d => (w.word d).count a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.2 ⟨hd, Finset.mem_univ d⟩)
    have := List.count_pos_iff.2 hm
    omega
  have hself : a ∈ selfChords w.word := Finset.mem_filter.2 ⟨Finset.mem_univ a, c, by
    simp [hc, List.count_eq_zero.2 hout.1, List.count_eq_zero.2 hout.2.1,
      List.count_eq_zero.2 hout.2.2]⟩
  unfold shrinkTerm
  simp only [Finset.insert_subset_iff, hself, true_and]
  split_ifs with h
  swap
  · simp
  rw [Finset.card_insert_of_notMem ha, pow_succ, mul_comm, neg_one_mul, neg_smul]
  refine congrArg _ (congrArg _ ?_)
  set p : List (Fin n) → List (Fin n) := fun l => l.filter (· ∉ J)
  have hp : ∀ l, a ∉ l → l.filter (· ∉ insert a J) = p l := fun l hl =>
    List.filter_congr fun x hx => by
      have hxa : x ≠ a := fun e => hl (e ▸ hx)
      simp [hxa]
  set K : X.Component → List (Fin n) := fun d => (J.filter (· ∈ w.word d)).toList
  have hcount : ∀ b, ∑ d, (Function.update (shrink J w.word) c
      (p u ++ a :: (p v ++ (a :: (p s ++ kinks (K c))))) d).count b = 2 := fun b => by
    refine Eq.trans ?_ ((count_shrink h (fun b _ => w.count_eq_two b) b).trans (w.count_eq_two b))
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d = c
    · subst hd
      rw [Function.update_self, shrink, hc]
      simp [p, K, List.filter_append, ha, hc]
    · rw [Function.update_of_ne hd]
  have hpv : ∀ b ∈ p v, (p v).count b = 2 := fun b hb => by
    simp only [p]
    rw [List.count_filter (p := fun x => decide (x ∉ J)) (List.mem_filter.1 hb).2]
    exact hv b (List.mem_filter.1 hb).1
  have hle : ∀ b, (p u ++ a :: (p v ++ (a :: (p s ++ kinks (K c))))).count b ≤ 2 := fun b => by
    have := hcount b
    rw [sum_count_update] at this
    omega
  have ha' : a ∉ p s ++ kinks (K c) := fun h' => by
    have h3 := List.count_pos_iff.2 h'
    have h4 := hle a
    simp only [List.count_append, List.count_cons_self] at h3 h4
    omega
  have hperm : (p u ++ a :: (p v ++ (a :: (p s ++ kinks (K c))))).Perm
      (p u ++ p v ++ [a, a] ++ (p s ++ kinks (K c))) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_middle.symm
  have h1 := classOf_cons_block (R := R) (shrink J w.word) c (p u) (p v)
    (a :: (p s ++ kinks (K c))) a (Fintype.card_fin n) hpv
    (fun h' => hout.2.1 (List.mem_filter.1 h').1) hcount
  have h2' := classOf_block_to_end (R := R) (shrink J w.word) c (p u ++ p v) [a, a]
    (p s ++ kinks (K c)) (Fintype.card_fin n) (fun b hb => by
      obtain rfl : b = a := by simpa using hb
      simp) (fun b hb h' => by
      obtain rfl : b = a := by simpa using h'
      exact ha' hb) (count_update_perm hperm hcount)
  set U : X.Component → List (Fin n) :=
    Function.update (fun d => p (w.word d)) c (p u ++ p v ++ p s)
  set L : X.Component → List (Fin n) := Function.update K c (K c ++ [a])
  have hleft : shrink J w.word =
      Function.update (shrink J w.word) c (p u ++ a :: (p v ++ (a :: (p s ++ kinks (K c))))) := by
    rw [eq_comm, Function.update_eq_self_iff, shrink, hc]
    simp [p, K, List.filter_append, ha, hc]
  have hmid : Function.update (shrink J w.word) c
      (p u ++ p v ++ (p s ++ kinks (K c)) ++ [a, a]) = fun d => U d ++ kinks (L d) := by
    funext d
    by_cases hd : d = c
    · subst hd
      simp [U, L, kinks, List.append_assoc]
    · simp [U, L, hd, shrink, p, K]
  have hK : ∀ d, (L d).Perm ((insert a J).filter (· ∈ w.word d)).toList := fun d => by
    by_cases hd : d = c
    · subst hd
      have : (insert a J).filter (· ∈ w.word d) = insert a (J.filter (· ∈ w.word d)) := by
        rw [Finset.filter_insert, if_pos (by simp [hc])]
      rw [this]
      rw [show L d = K d ++ [a] from Function.update_self ..]
      exact List.perm_append_comm.trans (Finset.toList_insert (by simp [ha])).symm
    · rw [Finset.filter_insert, if_neg (hoff d hd)]
      simp [L, K, hd]
  have hU : ∀ d, U d = (w.word d).filter (· ∉ insert a J) := fun d => by
    by_cases hd : d = c
    · subst hd
      rw [show U d = p u ++ p v ++ p s from Function.update_self .., hc, List.filter_append,
        List.filter_append, List.filter_append, List.filter_append, hp _ hout.1, hp _ hout.2.1,
        hp _ hout.2.2]
      simp
    · rw [hp _ (hoff d hd)]
      simp [U, hd]
  refine (classOf_kinks_congr (Fintype.card_fin n) (fun d => Skeleton.SameOrder.of_eq (hU d).symm)
    (fun d => (hK d).symm) fun b => ?_).trans ?_
  · exact (count_shrink (Finset.insert_subset hself h) (fun b _ => w.count_eq_two b) b).trans
      (w.count_eq_two b)
  rw [← hmid]
  conv_rhs => rw [hleft, h1]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h2' ⊢
  exact h2'.symm

/-- The deframing kills diagrams with an isolated chord. -/
theorem satisfiesOneTerm_deframeOnComponents :
    SatisfiesOneTerm (deframeOnComponents R : ChordDiagram X n → _) := by
  intro D hD
  obtain ⟨w, rfl⟩ := mk_surjective D
  obtain ⟨a, c, u, v, s, hc, hv⟩ := hD
  let w' : ChordWord X (Fin n) :=
    { word := Function.update w.word c (u ++ [a] ++ v ++ [a] ++ s)
      count_eq_two := fun x => (Finset.sum_congr rfl fun d _ => by
        by_cases hd : d = c
        · subst hd; rw [Function.update_self, hc.perm.count_eq]
        · rw [Function.update_of_ne hd]).trans (w.count_eq_two x) }
  have hw : w.Equivalent w' := ⟨Equiv.refl _, fun d => by
    by_cases hd : d = c
    · subst hd; simpa [w'] using hc
    · exact .of_eq (by simp [w', hd])⟩
  rw [mk_eq_mk.2 hw]
  have hc' : w'.word c = u ++ [a] ++ v ++ [a] ++ s := Function.update_self ..
  refine Finset.sum_involution (fun (J : Finset (Fin n)) _ => if a ∈ J then J.erase a else insert a J)
    (fun J _ => ?_) (fun J _ _ => ?_) (fun J _ => Finset.mem_univ _) (fun J _ => ?_)
  · by_cases ha : a ∈ J
    · have := shrinkTerm_insert (R := R) hc' hv (Finset.notMem_erase a J)
      rw [Finset.insert_erase ha] at this
      simp [ha, this]
    · simp [ha, shrinkTerm_insert hc' hv ha]
  · by_cases ha : a ∈ J
    · simp [ha]
    · simp [ha]
  · by_cases ha : a ∈ J <;> simp [ha]

end ChordDiagram

namespace ChordSpace

open ChordDiagram

/-- The embedding of unframed into framed chord diagrams on any skeleton that splits the quotient
by the one-term relation: a diagram goes to the sum, over the sets of its chords with both ends
on one component, of `(-1) ^ |J|` times the diagram with the chords of `J` shrunk to kinks on
their components. On one circle it is the deframing `deframe`.


-/
def deframeOnComponents : ChordSpace R X n →ₗ[R] FramedChordSpace R X n :=
  lift (fun D => D.deframeOnComponents R) ChordDiagram.satisfiesFourTerm_deframeOnComponents
    ChordDiagram.satisfiesOneTerm_deframeOnComponents

/-- The deframing, on a diagram. -/
@[simp] theorem deframeOnComponents_ofDiagram (D : ChordDiagram X n) :
    deframeOnComponents (ofDiagram R D) = D.deframeOnComponents R :=
  lift_ofDiagram _ ChordDiagram.satisfiesFourTerm_deframeOnComponents
    ChordDiagram.satisfiesOneTerm_deframeOnComponents D

end ChordSpace

end Canon.FiniteType
