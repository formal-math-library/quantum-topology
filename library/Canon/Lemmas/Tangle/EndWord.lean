/-
End points of tangles and the words of signs on the boundary lines: the word of a face is the
list of signs of the end points on that face in any listing by increasing `x`-coordinate, and it
depends only on the faces, the directions and the left-to-right order of the end points.
-/
import Canon.Tangle.EndWord

open Set

namespace TangleB

variable {a c : ℕ}

/-! ### End points -/

/-- The initial end point of an arc. -/
theorem endPoint_false (T : TangleB a c) (i : Fin a) : T.endPoint (i, false) = T.arc i 0 :=
  rfl

/-- The final end point of an arc. -/
theorem endPoint_true (T : TangleB a c) (i : Fin a) : T.endPoint (i, true) = T.arc i 1 :=
  rfl

/-- Every end point lies on one of the two boundary lines. -/
theorem endPoint_mem_endLines (T : TangleB a c) (e : Fin a × Bool) :
    T.endPoint e ∈ endLines T.width T.height := by
  obtain ⟨i, b⟩ := e
  cases b
  · exact T.arc_zero_mem i
  · exact T.arc_one_mem i

/-- Distinct end points of a tangle are distinct points of the box. -/
theorem endPoint_injective (T : TangleB a c) : Function.Injective T.endPoint := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ h
  have hm : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    intro b
    cases b <;> simp
  obtain ⟨hi, ht⟩ := T.arc_injective i i' _ (hm b) _ (hm b') h
  subst hi
  cases b <;> cases b' <;> simp_all

/-- An end point that is not on the top face lies on the bottom face `z = 0`. -/
theorem not_isTopEnd_iff (T : TangleB a c) (e : Fin a × Bool) :
    ¬ T.IsTopEnd e ↔ (T.endPoint e).2.2 = 0 := by
  obtain ⟨-, -, -, h⟩ := T.endPoint_mem_endLines e
  constructor
  · intro hn
    exact h.resolve_right hn
  · intro h0 ht
    have hp := T.height_pos
    rw [IsTopEnd, h0] at ht
    exact hp.ne ht

/-- Two distinct end points on the same face have distinct `x`-coordinates. -/
theorem fst_endPoint_ne (T : TangleB a c) {e e' : Fin a × Bool} (hne : e ≠ e')
    (hface : T.IsTopEnd e ↔ T.IsTopEnd e') : (T.endPoint e).1 ≠ (T.endPoint e').1 := by
  intro hx
  apply hne
  apply T.endPoint_injective
  obtain ⟨-, -, hy, -⟩ := T.endPoint_mem_endLines e
  obtain ⟨-, -, hy', -⟩ := T.endPoint_mem_endLines e'
  refine Prod.ext hx (Prod.ext (hy.trans hy'.symm) ?_)
  by_cases ht : T.IsTopEnd e
  · exact ht.trans (hface.1 ht).symm
  · have ht' : ¬ T.IsTopEnd e' := fun h => ht (hface.2 h)
    exact ((T.not_isTopEnd_iff e).1 ht).trans ((T.not_isTopEnd_iff e').1 ht').symm

/-! ### The word of a face from a listing of its end points -/

open Classical in
/-- The word of a face is the list of signs of its end points, for any listing of these end
points by increasing `x`-coordinate. -/
theorem faceWord_eq_map (T : TangleB a c) (top : Bool) {L : List (Fin a × Bool)}
    (hmem : ∀ e, e ∈ L ↔ (T.IsTopEnd e ↔ top = true))
    (hsorted : L.Pairwise fun e e' => (T.endPoint e).1 < (T.endPoint e').1) :
    T.faceWord top = L.map T.endSign := by
  obtain ⟨M, hM⟩ : ∃ M : List (Lex (ℝ × Bool)),
      M = L.map fun e => toLex ((T.endPoint e).1, T.endSign e) := ⟨_, rfl⟩
  have hlt : M.Pairwise (· < ·) := by
    rw [hM, List.pairwise_map]
    exact hsorted.imp fun {e e'} h =>
      (Prod.Lex.toLex_lt_toLex (x := ((T.endPoint e).1, T.endSign e))
        (y := ((T.endPoint e').1, T.endSign e'))).2 (Or.inl h)
  have hnodup : M.Nodup := List.nodup_iff_pairwise_ne.2 (hlt.imp fun h => ne_of_lt h)
  have hle : M.Pairwise (· ≤ ·) := hlt.imp fun h => le_of_lt h
  have hfin : ((Finset.univ.filter fun e : Fin a × Bool => T.IsTopEnd e ↔ top = true).image
      fun e => toLex ((T.endPoint e).1, T.endSign e)) = M.toFinset := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      hM, List.mem_map, hmem]
  have hsort : M.toFinset.sort (· ≤ ·) = M := (List.toFinset_sort (· ≤ ·) hnodup).2 hle
  unfold faceWord
  rw [hfin, hsort, hM, List.map_map]
  rfl

open Classical in
/-- The end points on a face can be listed by increasing `x`-coordinate. -/
theorem exists_list_faceWord (T : TangleB a c) (top : Bool) :
    ∃ L : List (Fin a × Bool), (∀ e, e ∈ L ↔ (T.IsTopEnd e ↔ top = true)) ∧
      L.Pairwise fun e e' => (T.endPoint e).1 < (T.endPoint e').1 := by
  obtain ⟨L, hL⟩ : ∃ L : List (Fin a × Bool),
      L = ((Finset.univ.filter fun e : Fin a × Bool => T.IsTopEnd e ↔ top = true).toList).mergeSort
        fun e e' => decide ((T.endPoint e).1 ≤ (T.endPoint e').1) := ⟨_, rfl⟩
  have hmem : ∀ e, e ∈ L ↔ (T.IsTopEnd e ↔ top = true) := by
    intro e
    rw [hL, List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter]
    simp
  have hperm := List.mergeSort_perm
    ((Finset.univ.filter fun e : Fin a × Bool => T.IsTopEnd e ↔ top = true).toList)
    fun e e' => decide ((T.endPoint e).1 ≤ (T.endPoint e').1)
  have hnodup : L.Nodup := by
    rw [hL]
    exact hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hle : L.Pairwise fun e e' => (T.endPoint e).1 ≤ (T.endPoint e').1 := by
    have h := List.pairwise_mergeSort
      (le := fun e e' : Fin a × Bool => decide ((T.endPoint e).1 ≤ (T.endPoint e').1))
      (fun x y z hxy hyz => by
        simp only [decide_eq_true_eq] at hxy hyz ⊢
        exact le_trans hxy hyz)
      (fun x y => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _)
      ((Finset.univ.filter fun e : Fin a × Bool => T.IsTopEnd e ↔ top = true).toList)
    rw [← hL] at h
    exact h.imp fun h => by simpa using h
  refine ⟨L, hmem, ?_⟩
  have h2 := hle.and (List.nodup_iff_pairwise_ne.1 hnodup)
  refine h2.imp_of_mem ?_
  intro e e' he he' h
  refine lt_of_le_of_ne h.1 (T.fst_endPoint_ne h.2 ?_)
  rw [(hmem e).1 he, (hmem e').1 he']

/-! ### Matching the end points of two tangles -/

/-- `T.EndsMatch T' σ` says that the bijection `σ` between the arcs of `T` and those of `T'`
matches the faces on which the end points lie and the left-to-right order of the end points on
each face: the end point `(σ i, b)` of `T'` is on the top face exactly when the end point `(i, b)`
of `T` is, and of two end points of `T` on the same face the one further left is sent to the one
further left. -/
def EndsMatch (T T' : TangleB a c) (σ : Equiv.Perm (Fin a)) : Prop :=
  (∀ e : Fin a × Bool, T'.IsTopEnd (σ e.1, e.2) ↔ T.IsTopEnd e) ∧
  ∀ e e' : Fin a × Bool, (T.IsTopEnd e ↔ T.IsTopEnd e') →
    (T.endPoint e).1 < (T.endPoint e').1 →
      (T'.endPoint (σ e.1, e.2)).1 < (T'.endPoint (σ e'.1, e'.2)).1

/-- Matched end points lie on the same face. -/
theorem EndsMatch.isTopEnd_iff {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    (h : T.EndsMatch T' σ) (e : Fin a × Bool) : T'.IsTopEnd (σ e.1, e.2) ↔ T.IsTopEnd e :=
  h.1 e

/-- Matched end points have the same sign. -/
theorem EndsMatch.endSign_eq {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    (h : T.EndsMatch T' σ) (e : Fin a × Bool) : T'.endSign (σ e.1, e.2) = T.endSign e := by
  classical
  simp only [endSign]
  congr 1
  exact decide_eq_decide.2 (h.isTopEnd_iff e)

/-- A matching of end points preserves and reflects the left-to-right order on each face. -/
theorem EndsMatch.lt_iff {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)} (h : T.EndsMatch T' σ)
    {e e' : Fin a × Bool} (hface : T.IsTopEnd e ↔ T.IsTopEnd e') :
    (T'.endPoint (σ e.1, e.2)).1 < (T'.endPoint (σ e'.1, e'.2)).1 ↔
      (T.endPoint e).1 < (T.endPoint e').1 := by
  refine ⟨fun hlt => ?_, h.2 e e' hface⟩
  by_contra hn
  have hne : e ≠ e' := by
    rintro rfl
    exact lt_irrefl _ hlt
  have hgt : (T.endPoint e').1 < (T.endPoint e).1 :=
    lt_of_le_of_ne (not_lt.1 hn) (T.fst_endPoint_ne hne hface).symm
  exact lt_asymm hlt (h.2 e' e hface.symm hgt)

/-- Two tangles of the same height with the same end points, up to a bijection between their
arcs, have matching end points. -/
theorem endsMatch_of_endPoint_eq {T T' : TangleB a c} (hh : T.height = T'.height)
    {σ : Equiv.Perm (Fin a)} (h : ∀ e : Fin a × Bool, T'.endPoint (σ e.1, e.2) = T.endPoint e) :
    T.EndsMatch T' σ := by
  refine ⟨fun e => ?_, fun e e' _ hlt => ?_⟩
  · rw [IsTopEnd, IsTopEnd, h e, hh]
  · rw [h e, h e']
    exact hlt

/-- Every tangle matches itself. -/
theorem EndsMatch.refl (T : TangleB a c) : T.EndsMatch T (Equiv.refl _) :=
  endsMatch_of_endPoint_eq rfl fun _ => rfl

/-- Matchings of end points compose. -/
theorem EndsMatch.trans {T T' T'' : TangleB a c} {σ σ' : Equiv.Perm (Fin a)}
    (h : T.EndsMatch T' σ) (h' : T'.EndsMatch T'' σ') : T.EndsMatch T'' (σ.trans σ') := by
  refine ⟨fun e => ?_, fun e e' hface hlt => ?_⟩
  · exact (h'.1 (σ e.1, e.2)).trans (h.1 e)
  · exact h'.2 (σ e.1, e.2) (σ e'.1, e'.2) (((h.1 e).trans hface).trans (h.1 e').symm)
      (h.2 e e' hface hlt)

/-- The inverse of a matching of end points is a matching. -/
theorem EndsMatch.symm {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)} (h : T.EndsMatch T' σ) :
    T'.EndsMatch T σ.symm := by
  have key : ∀ e : Fin a × Bool, (σ (σ.symm e.1), e.2) = e := fun e => by simp
  refine ⟨fun e => ?_, fun e e' hface hlt => ?_⟩
  · have h1 := h.1 (σ.symm e.1, e.2)
    rw [key e] at h1
    exact h1.symm
  · have h1 := h.1 (σ.symm e.1, e.2)
    have h2 := h.1 (σ.symm e'.1, e'.2)
    rw [key e] at h1
    rw [key e'] at h2
    have h3 := h.lt_iff (e := (σ.symm e.1, e.2)) (e' := (σ.symm e'.1, e'.2))
      ((h1.symm.trans hface).trans h2)
    rw [key e, key e'] at h3
    exact h3.1 hlt

/-- Tangles with matching end points have the same word of signs on each face. -/
theorem EndsMatch.faceWord_eq {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    (h : T.EndsMatch T' σ) (top : Bool) : T'.faceWord top = T.faceWord top := by
  obtain ⟨L, hmem, hs⟩ := T.exists_list_faceWord top
  have hinj : Function.Injective fun e : Fin a × Bool => (σ e.1, e.2) := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  have hmem' : ∀ e', e' ∈ L.map (fun e : Fin a × Bool => (σ e.1, e.2)) ↔
      (T'.IsTopEnd e' ↔ top = true) := by
    intro e'
    have he : e' = (fun e : Fin a × Bool => (σ e.1, e.2)) (σ.symm e'.1, e'.2) := by
      simp
    rw [he, List.mem_map_of_injective hinj, hmem]
    exact iff_congr (h.1 _).symm Iff.rfl
  have hs' : (L.map fun e : Fin a × Bool => (σ e.1, e.2)).Pairwise
      fun e e' => (T'.endPoint e).1 < (T'.endPoint e').1 := by
    rw [List.pairwise_map]
    refine hs.imp_of_mem ?_
    intro e e' he he' hlt
    refine h.2 e e' ?_ hlt
    rw [(hmem e).1 he, (hmem e').1 he']
  rw [T.faceWord_eq_map top hmem hs, T'.faceWord_eq_map top hmem' hs', List.map_map]
  exact List.map_congr_left fun e _ => h.endSign_eq e

/-- Tangles with matching end points have the same word of signs on the top line. -/
theorem EndsMatch.topWord_eq {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    (h : T.EndsMatch T' σ) : T.topWord = T'.topWord :=
  (h.faceWord_eq true).symm

/-- Tangles with matching end points have the same word of signs on the bottom line. -/
theorem EndsMatch.botWord_eq {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    (h : T.EndsMatch T' σ) : T.botWord = T'.botWord :=
  (h.faceWord_eq false).symm

end TangleB
