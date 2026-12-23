import Canon.Other.Proofs.FiniteType.ChordOperations
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Deletion
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Basic

/-!
# Doubling the circle

The circle is cut, its strand replaced by two, and these are joined one after the other into one
circle: a diagram goes to the sum, over all splittings of its word into two, of the first part
followed by the second. Deleting one chord commutes with this up to the factor four.

## Main definitions

* `Canon.FiniteType.twoSplits`: the splittings of a word.
* `Canon.FiniteType.CircleChordSum.doubling`: the doubling, in all orders at once.
-/

noncomputable section

namespace Canon.FiniteType

open FramedChordSpace Gluing

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {R : Type*} [CommRing R] {n : ℕ}

/-- The ways to split a word into two, each keeping the order. -/
def twoSplits : List α → Multiset (List α × List α)
  | [] => {([], [])}
  | a :: l => (twoSplits l).bind fun p => {(a :: p.1, p.2), (p.1, a :: p.2)}

omit [DecidableEq α] [DecidableEq β] in
/-- Splittings commute with renaming. -/
theorem twoSplits_map (f : α → β) (l : List α) :
    twoSplits (l.map f) = (twoSplits l).map (Prod.map (List.map f) (List.map f)) := by
  induction l with
  | nil => simp [twoSplits]
  | cons a l ih =>
    simp only [List.map_cons, twoSplits, ih, Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun p _ => by simp

omit [DecidableEq β] in
/-- The two parts of a splitting have together the letters of the word. -/
theorem count_of_mem_twoSplits {l : List α} {p : List α × List α} (h : p ∈ twoSplits l) (a : α) :
    (p.1 ++ p.2).count a = l.count a := by
  induction l generalizing p with
  | nil => simp_all [twoSplits]
  | cons b l ih =>
    simp only [twoSplits, Multiset.mem_bind] at h
    obtain ⟨q, hq, hp⟩ := h
    have := ih hq
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp only [List.count_append, List.count_cons] at this ⊢ <;> omega

omit [DecidableEq β] in
/-- Splitting and deleting some letters: each deleted letter gives a factor two. -/
theorem map_subList_twoSplits (J : Finset α) (l : List α) :
    (twoSplits l).map (Prod.map (subList J) (subList J)) =
      (2 ^ (l.filter (· ∉ J)).length) • twoSplits (subList J l) := by
  induction l with
  | nil => simp [twoSplits]
  | cons a l ih =>
    simp only [twoSplits, Multiset.map_bind]
    have hb : ∀ (k : ℕ) (s : Multiset (List J × List J)) f,
        (k • s).bind f = k • (s.bind f : Multiset (List J × List J)) := fun k s f => by
      induction k with
      | zero => simp
      | succ k hk => simp [succ_nsmul, hk]
    by_cases h : a ∈ J
    · rw [subList_cons_of_mem h, List.filter_cons_of_neg (by simpa using h), twoSplits,
        ← hb, ← ih, Multiset.bind_map]
      exact Multiset.bind_congr fun p _ => by simp [subList_cons_of_mem h]
    · rw [subList_cons_of_notMem h, List.filter_cons_of_pos (by simpa using h), List.length_cons,
        pow_succ', mul_smul, ← ih, two_nsmul, ← Multiset.bind_singleton]
      refine (Multiset.bind_congr fun p _ => ?_).trans (Multiset.bind_add _ _ _)
      simp [subList_cons_of_notMem h, Prod.map]

/-- The gluing that runs through the first strand and then through the second. -/
theorem isGluing_concat : IsGluing fun _ : Fin 1 => [((0 : Fin 2), true), (1, true)] := by
  intro s
  fin_cases s <;> rfl

omit [DecidableEq α] in
/-- The lifts of a word to two strands over one are its splittings. -/
theorem liftEnds_const_eq_twoSplits (l : List α) :
    (liftEnds (fun _ : Fin 2 => (0 : Fin 1)) (l.map fun a => ((0 : Fin 1), a))).map
        (fun v => (v 0, v 1)) = twoSplits l := by
  induction l with
  | nil => simp [liftEnds, twoSplits]
  | cons a l ih =>
    simp only [List.map_cons, liftEnds, twoSplits, ← ih, Multiset.map_bind, Multiset.bind_map,
      Multiset.map_map]
    refine Multiset.bind_congr fun v _ => ?_
    rw [Finset.filter_true_of_mem fun _ _ => trivial,
      show (Finset.univ : Finset (Fin 2)).val = {0, 1} from rfl]
    simp

namespace FramedChordSpace

/-- Cut, double the strand, and join the two: the doubling in one order. -/
def doubling (R : Type*) [CommRing R] (n : ℕ) :
    FramedChordSpace R Skeleton.circle n →ₗ[R] FramedChordSpace R Skeleton.circle n :=
  glue isGluing_concat ∘ₗ pullStrands (fun _ : Fin 2 => (0 : Fin 1)) ∘ₗ
    closeUpEquiv.symm.toLinearMap

/-- A doubled and joined diagram is the sum over the splittings of its word. -/
theorem glue_pullStrands_ofDiagram (w : ChordWord Skeleton.interval (Fin n)) :
    glue isGluing_concat (pullStrands (fun _ : Fin 2 => (0 : Fin 1))
        (ofDiagram R (ChordDiagram.mk w))) =
      ((twoSplits (w.word (.inr 0))).map fun p =>
        ChordWord.classOf R n fun _ : Skeleton.circle.Component => p.1 ++ p.2).sum := by
  rw [pullStrands_ofDiagram, ChordDiagram.pullSum_mk, ← liftEnds_const_eq_twoSplits,
    ChordWord.lifts, map_multiset_sum, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  have hends : ChordWord.ends w.word = (w.word (.inr 0)).map fun a => ((0 : Fin 1), a) := by
    simp [ChordWord.ends, List.finRange_succ]
  rw [hends]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun v hv => ?_)
  have hc : ∀ a, ∑ c, ((Sum.elim (fun c : Fin 0 => c.elim0) v :
      (Skeleton.strands 2).Component → List (Fin n)) c).count a = 2 := fun a => by
    rw [Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Sum.elim_inr]
    rw [count_liftEnds hv a]
    simpa [List.map_map, Function.comp_def] using w.count_eq_two a
  show glue isGluing_concat (ChordWord.classOf R n _) = _
  rw [ChordWord.classOf_word (⟨_, hc⟩ : ChordWord (Skeleton.strands 2) (Fin n))
    (Fintype.card_fin n), ChordWord.diagram_eq_mk _ _ (Equiv.refl _), glue_ofDiagram_mk]
  have hs : ∀ u : (Skeleton.strands 2).Component → List (Fin n),
      glueSign (fun _ : Fin 1 => [((0 : Fin 2), true), (1, true)]) u = 1 := fun u => by
    simp [glueSign]
  rw [glueClass, hs, one_smul]
  refine congrArg (ChordWord.classOf R n) (funext fun c => ?_)
  rcases c with c | c
  · simp [glueWord, piece]
  · exact c.elim0

/-- The doubling of the class of a word. -/
theorem doubling_classOf [Fintype α] (hn : Fintype.card α = n) {l : List α}
    (hl : ∀ a, l.count a = 2) :
    doubling R n (ChordWord.classOf R n fun _ : Skeleton.circle.Component => l) =
      ((twoSplits l).map fun p =>
        ChordWord.classOf R n fun _ : Skeleton.circle.Component => p.1 ++ p.2).sum := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  let w : ChordWord Skeleton.interval (Fin n) := ⟨fun _ => l.map e, fun b => by
    obtain ⟨a, rfl⟩ := e.surjective b
    simp [List.count_map_of_injective _ _ e.injective, hl a]⟩
  have hclose : closeUpEquiv (ofDiagram R (ChordDiagram.mk w)) =
      ChordWord.classOf R n fun _ : Skeleton.circle.Component => l := by
    rw [closeUpEquiv_ofDiagram, ChordDiagram.closeUp_mk, ← ChordWord.classOf_word_fin]
    refine (ChordWord.classOf_congr e fun c => ?_).symm
    rcases c with c | c
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      exact .of_eq rfl
    · exact c.elim0
  rw [doubling, ← hclose, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, glue_pullStrands_ofDiagram]
  show ((twoSplits (l.map e)).map _).sum = _
  rw [twoSplits_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ =>
    (ChordWord.classOf_congr e fun c => ?_).symm)
  rcases c with c | c
  · exact .of_eq (List.map_append ..)
  · exact c.elim0

end FramedChordSpace

namespace CircleChordSum

/-- The doubling in all orders at once. -/
def doubling (R : Type*) [CommRing R] : CircleChordSum R →ₗ[R] CircleChordSum R :=
  DirectSum.toModule R ℕ _ fun n =>
    DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n ∘ₗ FramedChordSpace.doubling R n

/-- The doubling on one homogeneous part. -/
theorem doubling_lof (a : FramedChordSpace R Skeleton.circle n) :
    doubling R (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n a) =
      DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
        (FramedChordSpace.doubling R n a) := by
  rw [doubling, DirectSum.toModule_lof]
  rfl

/-- The doubling of a subdiagram is the sum over the splittings of its word. -/
theorem doubling_subElem {l : List α} (hl : ∀ a, l.count a = 2) (J : Finset α) :
    doubling R (subElem R l J) = ((twoSplits (subList J l)).map fun p =>
      DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) J.card
        (ChordWord.classOf R J.card fun _ : Skeleton.circle.Component => p.1 ++ p.2)).sum := by
  rw [subElem, doubling_lof, FramedChordSpace.doubling_classOf (Fintype.card_coe J) fun a =>
    (count_subList J l a).trans (hl a), map_multiset_sum, Multiset.map_map]
  rfl

/-- Doubling and deleting one chord: each end of that chord went to either half. -/
theorem chordDeletion_doubling (x : CircleChordSum R) :
    chordDeletion (doubling R x) = (4 : ℕ) • doubling R (chordDeletion x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | of n a =>
    simp only [← DirectSum.lof_eq_of R]
    induction a using FramedChordSpace.induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [map_add, ha, ha', smul_add]
    | smul r a ha =>
      simp only [map_smul, ha]
      rw [smul_comm]
    | diagram D =>
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      set l := w.word (.inl 0)
      have hl : ∀ a, l.count a = 2 := fun a => by simpa [l] using w.count_eq_two a
      have hw : ofDiagram R (ChordDiagram.mk w) =
          ChordWord.classOf R n fun _ : Skeleton.circle.Component => l := by
        rw [← ChordWord.classOf_word_fin]
        refine congrArg _ (funext fun c => ?_)
        rcases c with c | c
        · rw [Subsingleton.elim c 0]
        · exact c.elim0
      rw [chordDeletion_diagram, doubling_lof, hw,
        FramedChordSpace.doubling_classOf (Fintype.card_fin n) hl, map_multiset_sum,
        Multiset.map_map, map_multiset_sum, Multiset.map_map]
      have hp : ∀ p ∈ twoSplits l, chordDeletion
          (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
            (ChordWord.classOf R n fun _ : Skeleton.circle.Component => p.1 ++ p.2)) =
          ∑ a, subElem R (p.1 ++ p.2) (Finset.univ.erase a) := fun p hp => by
        rw [← subElem_univ (Fintype.card_fin n), chordDeletion_subElem_univ _ fun a =>
          (count_of_mem_twoSplits hp a).trans (hl a)]
        rfl
      show (Multiset.map (fun p => chordDeletion (DirectSum.lof R ℕ _ n
        (ChordWord.classOf R n fun _ : Skeleton.circle.Component => p.1 ++ p.2)))
        (twoSplits l)).sum = 4 • doubling R (deletionSum R l)
      rw [Multiset.map_congr rfl hp, Multiset.sum_map_sum, deletionSum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [doubling_subElem hl]
      have h4 : (l.filter (· ∉ Finset.univ.erase a)).length = 2 := by
        rw [← List.countP_eq_length_filter, ← hl a, List.count]
        exact List.countP_congr fun b _ => by
          rw [decide_eq_true_iff, beq_iff_eq, Finset.mem_erase]
          simp
      have h := map_subList_twoSplits (Finset.univ.erase a) l
      rw [h4] at h
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← Multiset.sum_nsmul, ← Multiset.map_nsmul, ← h,
        Multiset.map_map]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
      rw [subElem]
      exact congrArg _ (congrArg _ (funext fun _ => subList_append _ _ _))

end CircleChordSum

end Canon.FiniteType
