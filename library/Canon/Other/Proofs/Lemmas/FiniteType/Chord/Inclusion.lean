import Canon.Other.Proofs.FiniteType.ChordSpace
import Canon.Other.Proofs.FiniteType.Jacobi.ChordWord
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Class
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Attach

/-!
# Chord diagrams among Jacobi diagrams

The class of the Jacobi diagram of a chord word depends on the chord diagram alone, and as a
function of the chord diagram it satisfies the four-term relations: each of the two differences in
such a relation is, by STU, a diagram with one internal vertex, and the two differ in the cyclic
order at that vertex.
-/

namespace Canon.FiniteType

open JacobiDiagram

variable {X : Skeleton} {C : Type*}

namespace JacobiDiagram

/-- The labels of the ends tell the edges apart: two different ends have the same label exactly
when they are the ends of one edge. -/
def IsEdgeLabelling {L : Type*} (D : JacobiDiagram X C) (lab : D.Ends → L) : Prop :=
  (∀ a, lab (D.mate a) = lab a) ∧ ∀ a b, b ≠ a → lab b = lab a → D.mate a = b

theorem relabelEnd_injective {v v' l l' : ℕ} {ι : Type} {k k' : ι → ℕ} (σ : Fin v ≃ Fin v')
    (r : Fin v → Fin 3) (hk : k = k') (π : ∀ x, Equiv.Perm (Fin (k x))) (τ : Fin l ≃ Fin l') :
    Function.Injective (relabelEnd σ r hk (fun x => π x) τ : End v k l → End v' k' l') := by
  refine Function.Injective.sumMap ?_ (Function.Injective.sumMap ?_ τ.injective)
  · rintro ⟨w, i⟩ ⟨w', i'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain rfl := σ.injective h.1
    simp [add_right_cancel h.2]
  · rintro ⟨x, p⟩ ⟨x', p'⟩ h
    have hx : x = x' := congrArg Sigma.fst h
    subst hx
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact congrArg (Sigma.mk x) ((π x).injective (Fin.cast_injective _ h))

/-- Diagrams are isomorphic by given bijections as soon as these carry the ends of each edge to
ends of one label, for a labelling that tells the edges of the target apart. -/
theorem exists_iso_of_labelling {L : Type*} {D D' : JacobiDiagram X C} {lab : D'.Ends → L}
    (hlab : D'.IsEdgeLabelling lab) (σ : Fin D.numVertices ≃ Fin D'.numVertices)
    (r : Fin D.numVertices → Fin 3) (hk : D.numPoints = D'.numPoints)
    (π : ∀ x, Equiv.Perm (Fin (D.numPoints x))) (hπ : X.IsRenumbering π)
    (τ : Fin D.numLegs ≃ Fin D'.numLegs) (hτ : ∀ j, D'.colour (τ j) = D.colour j)
    (h : ∀ a, lab (relabelEnd σ r hk (fun x => π x) τ (D.mate a)) =
      lab (relabelEnd σ r hk (fun x => π x) τ a)) :
    ∃ e : D.Iso D', e.pointPerm = π :=
  ⟨{ vertexEquiv := σ, rotation := r, numPoints_eq := hk, pointPerm := π, isRenumbering := hπ
     legEquiv := τ, colour_comp := hτ
     mate_comm := fun a => (hlab.2 _ _ ((relabelEnd_injective σ r hk π τ).ne (D.mate_ne a))
       (h a)).symm }, rfl⟩

/-- Forgetting the renumbering of the points in `exists_iso_of_labelling`. -/
theorem nonempty_iso_of_labelling {L : Type*} {D D' : JacobiDiagram X C} {lab : D'.Ends → L}
    (hlab : D'.IsEdgeLabelling lab) (σ : Fin D.numVertices ≃ Fin D'.numVertices)
    (r : Fin D.numVertices → Fin 3) (hk : D.numPoints = D'.numPoints)
    (π : ∀ x, Equiv.Perm (Fin (D.numPoints x))) (hπ : X.IsRenumbering π)
    (τ : Fin D.numLegs ≃ Fin D'.numLegs) (hτ : ∀ j, D'.colour (τ j) = D.colour j)
    (h : ∀ a, lab (relabelEnd σ r hk (fun x => π x) τ (D.mate a)) =
      lab (relabelEnd σ r hk (fun x => π x) τ a)) :
    Nonempty (D.Iso D') :=
  let ⟨e, _⟩ := exists_iso_of_labelling hlab σ r hk π hπ τ hτ h
  ⟨e⟩

end JacobiDiagram

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

namespace ChordWord

/-- The name of the chord at an end, read off a family of words. -/
def wordLabel (w : X.Component → List α) {v : ℕ} {k : X.Component → ℕ} : End v k 0 → Option α :=
  Sum.elim (fun _ => none) (Sum.elim (fun q => (w q.1)[(q.2 : ℕ)]?) Fin.elim0)

theorem wordLabel_point (w : ChordWord X α) (q : Σ c, Fin (w.word c).length) :
    wordLabel w.word (.inr (.inl q) : End 0 _ 0) = some (w.pointName q) :=
  List.getElem?_eq_getElem q.2.isLt

theorem isEdgeLabelling_toJacobiDiagram (w : ChordWord X α) :
    w.toJacobiDiagram.IsEdgeLabelling (wordLabel w.word) := by
  constructor
  · rintro (⟨v, _⟩ | q | j)
    · exact v.elim0
    · exact (w.wordLabel_point _).trans
        ((congrArg some (w.otherPoint_spec q).2).trans (w.wordLabel_point q).symm)
    · exact j.elim0
  · rintro (⟨v, _⟩ | q | j) b hb h
    · exact v.elim0
    · rcases b with ⟨v, _⟩ | q' | j
      · exact v.elim0
      · have h' := Option.some.inj ((w.wordLabel_point q').symm.trans
          (h.trans (w.wordLabel_point q)))
        exact congrArg (Sum.inr ∘ Sum.inl) ((w.existsUnique_pointName_eq q).unique
          (w.otherPoint_spec q) ⟨fun e => hb (by rw [e]), h'⟩)
      · exact j.elim0
    · exact j.elim0

omit [DecidableEq α] in
theorem exists_renumbering {c : X.Component} {u v : List α} (h : X.SameOrder c u v) :
    ∃ r : ℕ, (∀ i, c = .inr i → r = 0) ∧
      ∀ p : Fin u.length, v[((finRotate u.length ^ r) p : ℕ)]? = u[(p : ℕ)]? := by
  cases c with
  | inr i =>
    obtain rfl : u = v := h
    exact ⟨0, fun _ _ => rfl, fun p => by simp⟩
  | inl i =>
    obtain ⟨r, rfl⟩ := h
    refine ⟨u.length - r % u.length, fun _ h => (Sum.inl_ne_inr h).elim, fun p => ?_⟩
    have hlen : 0 < u.length := by have := p.isLt; omega
    have hr := Nat.mod_lt r hlen
    rw [val_finRotate_pow, List.getElem?_rotate (Nat.mod_lt _ hlen), Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod, Nat.add_assoc]
    congr 1
    have e : u.length - r % u.length + r = u.length + u.length * (r / u.length) := by
      have := Nat.mod_add_div r u.length; omega
    rw [e, show (p : ℕ) + (u.length + u.length * (r / u.length)) =
      (p : ℕ) + u.length * (1 + r / u.length) by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt p.isLt]

/-- Chord words that draw the same chord diagram give isomorphic Jacobi diagrams. -/
theorem Equivalent.nonempty_iso {w : ChordWord X α} {w' : ChordWord X β} (h : w.Equivalent w') :
    Nonempty (w.toJacobiDiagram.Iso w'.toJacobiDiagram) := by
  obtain ⟨e, h⟩ := h
  choose r hr hget using fun c => exists_renumbering (h c)
  have hlen : ∀ c, (w.word c).length = (w'.word c).length := fun c => by
    simpa using (h c).perm.length_eq
  refine JacobiDiagram.nonempty_iso_of_labelling w'.isEdgeLabelling_toJacobiDiagram
    (Equiv.refl _) (fun _ => 0) (funext hlen)
    (fun c => finRotate (w.word c).length ^ r c)
    ⟨fun c => ⟨r _, rfl⟩, fun c => by show _ ^ r _ = _; rw [hr _ c rfl]; rfl⟩ (Equiv.refl _)
        (fun j => j.elim0) ?_
  have key : ∀ a : w.toJacobiDiagram.Ends,
      wordLabel w'.word (relabelEnd (Equiv.refl _) (fun _ => (0 : Fin 3)) (funext hlen)
        (fun c => ⇑(finRotate (w.word c).length ^ r c)) (Equiv.refl _) a :
          w'.toJacobiDiagram.Ends) =
      (wordLabel w.word a).map e := by
    rintro (⟨v, _⟩ | ⟨c, p⟩ | j)
    · exact v.elim0
    · have hp : (p : ℕ) < ((w.word c).map e).length := by
        rw [List.length_map]; exact p.isLt
      have := hget c ⟨p, hp⟩
      simp only [val_finRotate_pow, List.length_map, List.getElem?_map] at this
      show (w'.word c)[((finRotate (w.word c).length ^ r c) (p : Fin (w.word c).length) : ℕ)]? =
        ((w.word c)[(p : ℕ)]?).map e
      exact (congrArg (fun i : ℕ => (w'.word c)[i]?) (val_finRotate_pow _ _)).trans this
    · exact j.elim0
  intro a
  exact (key _).trans ((congrArg _ (w.isEdgeLabelling_toJacobiDiagram.1 a)).trans (key a).symm)

end ChordWord

namespace FourTermData

variable {n : ℕ} (T : FourTermData X n) (p : Σ c, Fin (T.word c).length)

theorem insertWord_word_self (c : X.Component) (i : ℕ) (hi : i ≤ (T.word c).length) :
    (T.insertWord c i hi).word c = (T.word c).insertIdx i T.movingChord :=
  Function.update_self ..

theorem insertWord_word_of_ne {c d : X.Component} (h : d ≠ c) (i : ℕ)
    (hi : i ≤ (T.word c).length) : (T.insertWord c i hi).word d = T.word d :=
  Function.update_of_ne h ..

theorem length_insertWord (c d : X.Component) (i : ℕ) (hi : i ≤ (T.word c).length) :
    ((T.insertWord c i hi).word d).length = (T.word d).length + if d = c then 1 else 0 := by
  by_cases h : d = c
  · subst h
    simp [insertWord_word_self, List.length_insertIdx, hi]
  · simp [T.insertWord_word_of_ne h, h]

/-- The Jacobi diagram with the travelling end just after the end `p` of the fixed chord. -/
def afterDiagram : JacobiDiagram X Empty :=
  (T.insertWord p.1 (p.2 + 1) p.2.isLt).toJacobiDiagram

/-- The Jacobi diagram with the travelling end just before the end `p` of the fixed chord. -/
def beforeDiagram : JacobiDiagram X Empty :=
  (T.insertWord p.1 p.2 p.2.isLt.le).toJacobiDiagram

theorem lt_numPoints_afterDiagram : (p.2 : ℕ) + 1 < (T.afterDiagram p).numPoints p.1 := by
  show _ < ((T.insertWord p.1 (p.2 + 1) p.2.isLt).word p.1).length
  rw [length_insertWord, if_pos rfl]
  have := p.2.isLt
  omega

/-- The diagram with one internal vertex got by merging the travelling end with the end `p`. -/
def mergedDiagram : JacobiDiagram X Empty :=
  (T.afterDiagram p).mergePoints p.1 p.2 (T.lt_numPoints_afterDiagram p)

theorem numPoints_mergedDiagram :
    (T.mergedDiagram p).numPoints = fun c => (T.word c).length := by
  funext c
  show (if c = p.1 then (T.afterDiagram p).numPoints c - 1 else
    (T.afterDiagram p).numPoints c) = _
  simp only [afterDiagram, ChordWord.toJacobiDiagram, length_insertWord]
  split <;> simp

/-- The labels of the merged diagram: at the vertex the new edge, the moving chord and the fixed
chord in this order, at the merged place the new edge and elsewhere the name of the chord. -/
def tripodLabel {v : ℕ} {k : X.Component → ℕ} : End v k 0 → Option (Fin n) :=
  Sum.elim (fun a => ![none, some T.movingChord, some T.fixedChord] a.2)
    (Sum.elim (fun q => if q.1 = p.1 ∧ (q.2 : ℕ) = p.2 then none else (T.word q.1)[(q.2 : ℕ)]?)
      Fin.elim0)

variable {p}

theorem getElem?_of_mem_fixedEnds (hp : p ∈ T.fixedEnds) :
    (T.word p.1)[(p.2 : ℕ)]? = some T.fixedChord := by
  rw [List.getElem?_eq_getElem p.2.isLt]
  exact congrArg some (Finset.mem_filter.1 hp).2

theorem tripodLabel_mergeEnd (hp : p ∈ T.fixedEnds) (e : (T.afterDiagram p).Ends ⊕ Fin 2) :
    T.tripodLabel p ((T.afterDiagram p).mergeEnd p.1 p.2 (T.lt_numPoints_afterDiagram p) e) =
      e.elim (ChordWord.wordLabel (T.insertWord p.1 (p.2 + 1) p.2.isLt).word) fun _ => none := by
  rcases e with (⟨v, _⟩ | ⟨y, j⟩ | l) | i
  · exact v.elim0
  · have hfix := T.getElem?_of_mem_fixedEnds hp
    unfold mergeEnd
    dsimp only
    by_cases h : y = p.1 ∧ (j : ℕ) = p.2
    · rw [dif_pos h]
      obtain ⟨rfl, hj⟩ := h
      show some T.fixedChord = ((T.insertWord p.1 (p.2 + 1) p.2.isLt).word p.1)[(j : ℕ)]?
      rw [insertWord_word_self, hj, List.getElem?_insertIdx_of_lt (by omega), hfix]
    rw [dif_neg h]
    by_cases h' : y = p.1 ∧ (j : ℕ) = p.2 + 1
    · rw [dif_pos h']
      obtain ⟨rfl, hj⟩ := h'
      show some T.movingChord = ((T.insertWord p.1 (p.2 + 1) p.2.isLt).word p.1)[(j : ℕ)]?
      rw [insertWord_word_self, hj, List.getElem?_insertIdx_self,
        if_pos (Nat.succ_le_of_lt p.2.isLt)]
    · rw [dif_neg h']
      show (if y = p.1 ∧ (if y = p.1 ∧ (p.2 : ℕ) + 1 < j then (j : ℕ) - 1 else j) = p.2 then none
          else (T.word y)[if y = p.1 ∧ (p.2 : ℕ) + 1 < j then (j : ℕ) - 1 else (j : ℕ)]?) =
        ((T.insertWord p.1 (p.2 + 1) p.2.isLt).word y)[(j : ℕ)]?
      by_cases hy : y = p.1
      · subst hy
        simp only [true_and] at h h' ⊢
        rw [insertWord_word_self]
        split_ifs with h₁ h₂
        all_goals first
          | omega
          | rw [List.getElem?_insertIdx_of_gt h₁]
          | rw [List.getElem?_insertIdx_of_lt (by omega)]
      · simp [hy, T.insertWord_word_of_ne hy]
  · exact l.elim0
  · fin_cases i
    · rfl
    · exact if_pos ⟨rfl, rfl⟩

theorem isEdgeLabelling_mergedDiagram (hp : p ∈ T.fixedEnds) :
    (T.mergedDiagram p).IsEdgeLabelling (T.tripodLabel p) := by
  have hA := (T.insertWord p.1 (p.2 + 1) p.2.isLt).isEdgeLabelling_toJacobiDiagram
  have hf := (T.afterDiagram p).mergeEnd_bijective p.1 p.2 (T.lt_numPoints_afterDiagram p)
  have hm := (T.afterDiagram p).mate_mergePoints p.1 p.2 (T.lt_numPoints_afterDiagram p)
  constructor
  · intro a
    obtain ⟨e, rfl⟩ := hf.2 a
    refine (congrArg (T.tripodLabel p) (hm e)).trans ((T.tripodLabel_mergeEnd hp _).trans
      (Eq.trans ?_ (T.tripodLabel_mergeEnd hp e).symm))
    rcases e with e | i
    · exact hA.1 e
    · rfl
  · intro a b hb h
    obtain ⟨e, rfl⟩ := hf.2 a
    obtain ⟨e', rfl⟩ := hf.2 b
    replace h := (T.tripodLabel_mergeEnd hp e').symm.trans (h.trans (T.tripodLabel_mergeEnd hp e))
    refine (hm e).trans (congrArg _ ?_)
    have hne : e' ≠ e := fun he => hb (by rw [he])
    have hsome : ∀ x : (T.afterDiagram p).Ends,
        ChordWord.wordLabel (T.insertWord p.1 (p.2 + 1) p.2.isLt).word x ≠ none := by
      rintro (⟨v, _⟩ | q | l)
      · exact v.elim0
      · exact (ChordWord.wordLabel_point _ q).trans_ne (Option.some_ne_none _)
      · exact l.elim0
    rcases e with e | i <;> rcases e' with e' | i'
    · exact congrArg Sum.inl (hA.2 e e' (fun he => hne (by rw [he])) h)
    · exact absurd h.symm (hsome e)
    · exact absurd h (hsome e')
    · exact congrArg Sum.inr ((by decide : ∀ i i' : Fin 2, i' ≠ i → i.rev = i') i i'
        fun he => hne (by rw [he]))

theorem exists_iso_swapPoints :
    ∃ e : ((T.afterDiagram p).swapPoints p.1 p.2 (T.lt_numPoints_afterDiagram p)).Iso
      (T.beforeDiagram p), e.pointPerm = fun _ => 1 := by
  have hk : (T.afterDiagram p).numPoints = (T.beforeDiagram p).numPoints := funext fun c => by
    simp [afterDiagram, beforeDiagram, ChordWord.toJacobiDiagram, length_insertWord]
  refine JacobiDiagram.exists_iso_of_labelling
    (D := (T.afterDiagram p).swapPoints p.1 p.2 (T.lt_numPoints_afterDiagram p))
    (D' := T.beforeDiagram p) (T.insertWord p.1 p.2 p.2.isLt.le).isEdgeLabelling_toJacobiDiagram
    (Equiv.refl _) (fun _ => 0) hk (fun _ => 1) (Skeleton.isRenumbering_one _) (Equiv.refl _)
    (fun j => j.elim0) ?_
  set s : Equiv.Perm (T.afterDiagram p).Ends :=
    Equiv.swap (pointEnd p.1 ⟨p.2, by have := T.lt_numPoints_afterDiagram p; omega⟩)
      (pointEnd p.1 ⟨p.2 + 1, T.lt_numPoints_afterDiagram p⟩)
  have key : ∀ a : (T.afterDiagram p).Ends,
      ChordWord.wordLabel (T.insertWord p.1 p.2 p.2.isLt.le).word
        (relabelEnd (Equiv.refl _) (fun _ => (0 : Fin 3)) hk
          (fun c => ⇑(1 : Equiv.Perm (Fin ((T.afterDiagram p).numPoints c))))
          (Equiv.refl _) (s a) : (T.beforeDiagram p).Ends) =
      ChordWord.wordLabel (T.insertWord p.1 (p.2 + 1) p.2.isLt).word a := by
    rintro (⟨v, _⟩ | ⟨y, j⟩ | l)
    · exact v.elim0
    · simp only [s, Equiv.swap_apply_def]
      split_ifs with h h'
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj (Sum.inr.inj h))
        obtain rfl := eq_of_heq h
        show ((T.insertWord p.1 p.2 p.2.isLt.le).word p.1)[(p.2 : ℕ) + 1]? =
          ((T.insertWord p.1 (p.2 + 1) p.2.isLt).word p.1)[(p.2 : ℕ)]?
        rw [insertWord_word_self, insertWord_word_self,
          List.getElem?_insertIdx_of_gt (by omega), List.getElem?_insertIdx_of_lt (by omega),
          Nat.add_sub_cancel]
      · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj (Sum.inr.inj h'))
        obtain rfl := eq_of_heq h'
        show ((T.insertWord p.1 p.2 p.2.isLt.le).word p.1)[(p.2 : ℕ)]? =
          ((T.insertWord p.1 (p.2 + 1) p.2.isLt).word p.1)[(p.2 : ℕ) + 1]?
        rw [insertWord_word_self, insertWord_word_self, List.getElem?_insertIdx_self,
          List.getElem?_insertIdx_self, if_pos p.2.isLt.le, if_pos (Nat.succ_le_of_lt p.2.isLt)]
      · show ((T.insertWord p.1 p.2 p.2.isLt.le).word y)[(j : ℕ)]? =
          ((T.insertWord p.1 (p.2 + 1) p.2.isLt).word y)[(j : ℕ)]?
        by_cases hy : y = p.1
        · subst hy
          have h₁ : (j : ℕ) ≠ p.2 := fun e => h (by congr; exact Fin.ext e)
          have h₂ : (j : ℕ) ≠ p.2 + 1 := fun e => h' (by congr; exact Fin.ext e)
          rw [insertWord_word_self, insertWord_word_self]
          rcases Nat.lt_or_gt_of_ne h₁ with hj | hj
          · rw [List.getElem?_insertIdx_of_lt hj, List.getElem?_insertIdx_of_lt (by omega)]
          · rw [List.getElem?_insertIdx_of_gt hj, List.getElem?_insertIdx_of_gt (by omega)]
        · rw [T.insertWord_word_of_ne hy, T.insertWord_word_of_ne hy]
    · exact l.elim0
  intro a
  obtain ⟨b, rfl⟩ := s.surjective a
  exact (congrArg (fun x => ChordWord.wordLabel _ (relabelEnd _ _ hk _ _ x :
      (T.beforeDiagram p).Ends))
    (rewire_mate (T.afterDiagram p) s b)).trans ((key _).trans
      (((T.insertWord p.1 (p.2 + 1) p.2.isLt).isEdgeLabelling_toJacobiDiagram.1 b).trans
        (key b).symm))

theorem exists_iso_flipVertex {q : Σ c, Fin (T.word c).length} (hpq : p ≠ q)
    (hends : T.fixedEnds = {p, q}) :
    ∃ e : ((T.mergedDiagram p).flipVertex (Fin.last 0)).Iso (T.mergedDiagram q),
      e.pointPerm = fun _ => 1 := by
  have hp : p ∈ T.fixedEnds := by simp [hends]
  have hq : q ∈ T.fixedEnds := by simp [hends]
  have hk : (T.mergedDiagram p).numPoints = (T.mergedDiagram q).numPoints :=
    (T.numPoints_mergedDiagram p).trans (T.numPoints_mergedDiagram q).symm
  refine JacobiDiagram.exists_iso_of_labelling (D := (T.mergedDiagram p).flipVertex (Fin.last 0))
    (T.isEdgeLabelling_mergedDiagram hq)
    (Equiv.refl (Fin (0 + 1))) (fun _ => 2) hk (fun _ => 1) (Skeleton.isRenumbering_one _)
    (Equiv.refl _) (fun j => j.elim0) ?_
  set s : Equiv.Perm (T.mergedDiagram p).Ends :=
    Equiv.swap (vertexEnd (Fin.last 0) 1) (vertexEnd (Fin.last 0) 2)
  have key : ∀ a : (T.mergedDiagram p).Ends,
      T.tripodLabel q (relabelEnd (Equiv.refl (Fin (0 + 1))) (fun _ => (2 : Fin 3)) hk
          (fun c => ⇑(1 : Equiv.Perm (Fin ((T.mergedDiagram p).numPoints c))))
          (Equiv.refl _) (s a) : (T.mergedDiagram q).Ends) =
      Equiv.swap none (some T.fixedChord) (T.tripodLabel p a) := by
    rintro (⟨v, i⟩ | ⟨y, j⟩ | l)
    · obtain rfl : v = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
      have hne := T.fixedChord_ne_movingChord
      have hinj : Function.Injective fun i : Fin 3 =>
          (vertexEnd (Fin.last 0) i : (T.mergedDiagram p).Ends) :=
        fun i j h => (Prod.mk.inj (Sum.inl.inj h)).2
      have hs : s (vertexEnd (Fin.last 0) i) = vertexEnd (Fin.last 0) (Equiv.swap 1 2 i) :=
        hinj.swap_apply 1 2 i
      erw [hs]
      show ![none, some T.movingChord, some T.fixedChord] (Equiv.swap 1 2 i + 2) =
        Equiv.swap none (some T.fixedChord) (![none, some T.movingChord, some T.fixedChord] i)
      fin_cases i <;> simp [Equiv.swap_apply_def, hne.symm]
    · have hs : s (pointEnd y j) = pointEnd y j :=
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
      erw [hs]
      show (if y = q.1 ∧ (j : ℕ) = q.2 then none else (T.word y)[(j : ℕ)]?) = Equiv.swap none
        (some T.fixedChord) (if y = p.1 ∧ (j : ℕ) = p.2 then none else (T.word y)[(j : ℕ)]?)
      have hlen : (j : ℕ) < (T.word y).length := by
        have := j.isLt
        exact this.trans_eq (congrFun (T.numPoints_mergedDiagram p) y)
      have hpne : ∀ r : Σ c, Fin (T.word c).length, y = r.1 ∧ (j : ℕ) = r.2 ↔
          (⟨y, j, hlen⟩ : Σ c, Fin (T.word c).length) = r := fun r => by
        obtain ⟨c, i⟩ := r
        constructor
        · rintro ⟨rfl, h⟩; exact congrArg (Sigma.mk y) (Fin.ext h)
        · intro h; cases h; exact ⟨rfl, rfl⟩
      rw [List.getElem?_eq_getElem hlen]
      simp only [hpne]
      by_cases h₁ : (⟨y, j, hlen⟩ : Σ c, Fin (T.word c).length) = p
      · rw [if_pos h₁, if_neg (fun h₂ => hpq (h₁.symm.trans h₂))]
        have h := (Finset.mem_filter.1 hp).2
        rw [← h₁] at h
        simpa using h
      · rw [if_neg h₁]
        by_cases h₂ : (⟨y, j, hlen⟩ : Σ c, Fin (T.word c).length) = q
        · rw [if_pos h₂]
          have := (Finset.mem_filter.1 hq).2
          rw [← h₂] at this
          simp only [List.get_eq_getElem] at this
          simp [this]
        · rw [if_neg h₂, Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _)]
          intro h
          have : (⟨y, j, hlen⟩ : Σ c, Fin (T.word c).length) ∈ T.fixedEnds :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.some.inj h⟩
          simp [hends, h₁, h₂] at this
    · exact l.elim0
  intro a
  obtain ⟨b, rfl⟩ := s.surjective a
  exact (congrArg (fun x => T.tripodLabel q (relabelEnd _ _ hk _ _ x : (T.mergedDiagram q).Ends))
    (rewire_mate (T.mergedDiagram p) s b)).trans ((key _).trans
      ((congrArg _ ((T.isEdgeLabelling_mergedDiagram hp).1 b)).trans (key b).symm))

theorem card_fixedEnds : T.fixedEnds.card = 2 :=
  (card_filter_get_eq T.word T.fixedChord).trans
    (by rw [T.count_eq, if_neg T.fixedChord_ne_movingChord])

end FourTermData

namespace JacobiSpace

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The four-term sums of classes of chord diagrams vanish among Jacobi diagrams. -/
theorem sum_fixedEnds_cls_eq_zero (T : FourTermData X n) :
    ∑ p ∈ T.fixedEnds, (cls R (T.afterDiagram p) - cls R (T.beforeDiagram p)) = 0 := by
  obtain ⟨p, q, hpq, hends⟩ := Finset.card_eq_two.1 T.card_fixedEnds
  have hstu : ∀ r ∈ T.fixedEnds,
      cls R (T.afterDiagram r) - cls R (T.beforeDiagram r) = cls R (T.mergedDiagram r) :=
    fun r hr => by
      rw [FourTermData.mergedDiagram, cls_stu,
        (T.exists_iso_swapPoints (p := r)).elim fun e _ => cls_eq_of_iso e]
  rw [Finset.sum_congr rfl hstu, hends, Finset.sum_pair hpq,
    ← (T.exists_iso_flipVertex hpq hends).elim fun e _ => cls_eq_of_iso e]
  exact (congrArg _ (cls_flipVertex (T.mergedDiagram p) _)).trans (add_neg_cancel _)

end JacobiSpace

end Canon.FiniteType
